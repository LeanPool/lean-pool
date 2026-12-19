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
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P061

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0256 -/
section
/- ENReplay.Batches.Degree.B0256 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16384


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14177 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-660139) 33554432, degreeTerms% "14177 1;14182 -\
    1;23139 -1;24072 -1;29606 -2;34327 -2;36113 -1;40300 -1;31595 -1;34535 -1;39726 -2;40781 -2;44\
    540 -1;44737 -1;38664 -1;45022 -1;41758 -2;45590 -2;43031 -1;46345 -1;45687 -1;45981 -1;46533 \
    -2;46807 -2;46998 -1;47137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14182 B16320.0;23139 B16320.61;24072 B16320.62;29606 B16320.2;34327 B16320.4;29606 B16320\
      .34;34327 B16320.36;36113 B16320.6;40300 B16320.8;31595 B16320.67;34535 B16320.52;39726 \
      B16320.10;40781 B16320.12;39726 B16320.38;40781 B16320.40;44540 B16320.14;44737 B16320.1\
      6;38664 B16320.58;45022 B16320.60;41758 B16320.18;45590 B16320.83;41758 B16320.42;45590 \
      B16320.84;43031 B16320.22;46345 B16320.24;45687 B16320.68;45981 B16320.56;46533 B16320.2\
      6;46807 B16320.28;46533 B16320.69;46807 B16320.70;46998 B16320.30;47137 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14177 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-348119) 16777216, degreeTerms% "14177 1;14181 -\
    1;23411 -1;24072 -1;31890 -2;34327 -2;39875 -1;40300 -1;31968 -1;34535 -1;40166 -2;40781 -2;44\
    657 -1;44737 -1;44012 -1;45022 -1;45381 -2;45590 -2;46282 -1;46345 -1;45825 -1;45981 -1;46691 \
    -2;46807 -2;47075 -1;47137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14181 B16320.0;23411 B16320.65;24072 B16320.62;31890 B16320.3;34327 B16320.4;31890 B16320\
      .35;34327 B16320.36;39875 B16320.7;40300 B16320.8;31968 B16320.51;34535 B16320.52;40166 \
      B16320.11;40781 B16320.12;40166 B16320.39;40781 B16320.40;44657 B16320.15;44737 B16320.1\
      6;44012 B16320.59;45022 B16320.60;45381 B16320.19;45590 B16320.83;45381 B16320.43;45590 \
      B16320.84;46282 B16320.23;46345 B16320.24;45825 B16320.55;45981 B16320.56;46691 B16320.2\
      7;46807 B16320.28;46691 B16320.47;46807 B16320.70;47075 B16320.31;47137 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14177 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-581077) 67108864, degreeTerms% "14177 1;14180 -\
    1;26969 -1;29606 -1;31890 -1;34327 -1;33927 -1;36113 -1;39875 -1;40300 -1;38768 -1;39726 -1;40\
    166 -1;40781 -1;44253 -1;44540 -1;44657 -1;44737 -1;39665 -1;41758 -1;45381 -1;45590 -1;42441 \
    -1;43031 -1;46282 -1;46345 -1;46474 -1;46533 -1;46691 -1;46807 -1;46910 -1;46998 -1;47075 -1;4\
    7137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14180 B16320.66;26969 B16320.1;29606 B16320.2;31890 B16320.3;34327 B16320.4;33927 B16320.5;361\
    13 B16320.6;39875 B16320.7;40300 B16320.8;38768 B16320.9;39726 B16320.10;40166 B16320.11;4078\
    1 B16320.12;44253 B16320.13;44540 B16320.14;44657 B16320.15;44737 B16320.16;39665 B16320.17;41\
    758 B16320.18;45381 B16320.19;45590 B16320.83;42441 B16320.21;43031 B16320.22;46282 B16320.23;\
    46345 B16320.24;46474 B16320.25;46533 B16320.26;46691 B16320.27;46807 B16320.28;46910 B16320.2\
    9;46998 B16320.30;47075 B16320.31;47137 B16320.32"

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
noncomputable def row3 : WeightedRow := ⟨mkRat (-581077) 67108864, degreeTerms% "14177 1;14180 -\
    1;26969 -1;29606 -1;31890 -1;34327 -1;33927 -1;36113 -1;39875 -1;40300 -1;38768 -1;39726 -1;40\
    166 -1;40781 -1;44253 -1;44540 -1;44657 -1;44737 -1;39665 -1;41758 -1;45381 -1;45590 -1;42441 \
    -1;43031 -1;46282 -1;46345 -1;46474 -1;46533 -1;46691 -1;46807 -1;46910 -1;46998 -1;47075 -1;4\
    7137 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14177 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-567253) 67108864, degreeTerms% "14177 1;14179 -\
    1;30781 -1;31595 -1;31968 -1;34535 -1;38768 -2;39726 -2;40166 -2;40781 -2;44253 -1;44540 -1;44\
    657 -1;44737 -1;44342 -1;45687 -1;45825 -1;45981 -1;46474 -2;46533 -2;46691 -2;46807 -2;46910 \
    -1;46998 -1;47075 -1;47137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14179 B16320.0;30781 B16320.49;31595 B16320.67;31968 B16320.51;34535 B16320.52;38768 B16320.9;\
    39726 B16320.10;40166 B16320.11;40781 B16320.12;38768 B16320.37;39726 B16320.38;40166 B16320.3\
    9;40781 B16320.40;44253 B16320.13;44540 B16320.14;44657 B16320.15;44737 B16320.16;44342 B16320\
    .53;45687 B16320.68;45825 B16320.55;45981 B16320.56;46474 B16320.25;46533 B16320.26;46691 B163\
    20.27;46807 B16320.28;46474 B16320.45;46533 B16320.69;46691 B16320.47;46807 B16320.70;46910 B1\
    6320.29;46998 B16320.30;47075 B16320.31;47137 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14177 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-139375) 16777216, degreeTerms% "14177 1;14178 -\
    1;37878 -1;38664 -1;44012 -1;45022 -1;39665 -2;41758 -2;45381 -2;45590 -2;42441 -1;43031 -1;46\
    282 -1;46345 -1;44342 -1;45687 -1;45825 -1;45981 -1;46474 -2;46533 -2;46691 -2;46807 -2;46910 \
    -1;46998 -1;47075 -1;47137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14178 B16320.0;37878 B16320.57;38664 B16320.58;44012 B16320.59;45022 B16320.60;39665 B163\
      20.17;41758 B16320.18;45381 B16320.19;45590 B16320.83;39665 B16320.41;41758 B16320.42;45\
      381 B16320.43;45590 B16320.84;42441 B16320.21;43031 B16320.22;46282 B16320.23;46345 B163\
      20.24;44342 B16320.53;45687 B16320.68;45825 B16320.55;45981 B16320.56;46474 B16320.25;46\
      533 B16320.26;46691 B16320.27;46807 B16320.28;46474 B16320.45;46533 B16320.69;46691 B163\
      20.47;46807 B16320.70;46910 B16320.29;46998 B16320.30;47075 B16320.31;47137 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14183 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-453735) 33554432, degreeTerms% "14183 1;14189 -\
    1;23141 -1;24073 -1;29608 -1;34328 -1;29612 -1;34329 -1;36121 -1;40301 -1;31599 -1;34536 -1;39\
    727 -1;40782 -1;39728 -1;40783 -1;44541 -1;44738 -1;38696 -1;45042 -1;41790 -1;45592 -1;41793 \
    -1;45593 -1;43047 -1;46347 -1;45695 -1;45983 -1;46534 -1;46809 -1;46535 -1;46810 -1;47002 -1;4\
    7140 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14189 B16320.0;23141 B16320.61;24073 B16320.62;29608 B16320.2;34328 B16320.4;29612 B16320\
      .34;34329 B16320.36;36121 B16320.6;40301 B16320.8;31599 B16320.67;34536 B16320.52;39727 \
      B16320.10;40782 B16320.12;39728 B16320.38;40783 B16320.40;44541 B16320.14;44738 B16320.1\
      6;38696 B16320.58;45042 B16320.60;41790 B16320.18;45592 B16320.83;41793 B16320.42;45593 \
      B16320.84;43047 B16320.22;46347 B16320.85;45695 B16320.68;45983 B16320.56;46534 B16320.2\
      6;46809 B16320.28;46535 B16320.69;46810 B16320.70;47002 B16320.30;47140 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14183 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-574931) 67108864, degreeTerms% "14183 1;14188 -\
    1;23385 -1;24073 -1;31857 -1;34328 -1;31864 -1;34329 -1;39867 -1;40301 -1;31943 -1;34536 -1;40\
    114 -1;40782 -1;40126 -1;40783 -1;44648 -1;44738 -1;43998 -1;45042 -1;45374 -1;45592 -1;45391 \
    -1;45593 -1;46292 -1;46347 -1;45827 -1;45983 -1;46693 -1;46809 -1;46694 -1;46810 -1;47078 -1;4\
    7140 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14188 B16320.0;23385 B16320.65;24073 B16320.62;31857 B16320.71;34328 B16320.4;31864 B1632\
      0.35;34329 B16320.36;39867 B16320.86;40301 B16320.8;31943 B16320.51;34536 B16320.52;4011\
      4 B16320.11;40782 B16320.12;40126 B16320.39;40783 B16320.40;44648 B16320.87;44738 B16320\
      .16;43998 B16320.59;45042 B16320.60;45374 B16320.72;45592 B16320.83;45391 B16320.43;4559\
      3 B16320.84;46292 B16320.23;46347 B16320.85;45827 B16320.55;45983 B16320.56;46693 B16320\
      .27;46809 B16320.28;46694 B16320.47;46810 B16320.70;47078 B16320.31;47140 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14183 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-314169) 16777216, degreeTerms% "14183 1;14187 -\
    1;26923 -1;29608 -1;31857 -1;34328 -1;33906 -1;36121 -1;39867 -1;40301 -1;38769 -1;39727 -1;40\
    114 -1;40782 -1;44254 -1;44541 -1;44648 -1;44738 -1;39638 -1;41790 -1;45374 -1;45592 -1;42420 \
    -1;43047 -1;46292 -1;46347 -1;46475 -1;46534 -1;46693 -1;46809 -1;46914 -1;47002 -1;47078 -1;4\
    7140 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14187 B16320.0;26923 B16320.1;29608 B16320.2;31857 B16320.71;34328 B16320.4;33906 B16320.5;361\
    21 B16320.6;39867 B16320.86;40301 B16320.8;38769 B16320.9;39727 B16320.10;40114 B16320.11;4078\
    2 B16320.12;44254 B16320.13;44541 B16320.14;44648 B16320.87;44738 B16320.16;39638 B16320.17;41\
    790 B16320.18;45374 B16320.72;45592 B16320.83;42420 B16320.21;43047 B16320.22;46292 B16320.23;\
    46347 B16320.85;46475 B16320.25;46534 B16320.26;46693 B16320.27;46809 B16320.28;46914 B16320.2\
    9;47002 B16320.30;47078 B16320.31;47140 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14183 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1717837) 67108864, degreeTerms% "14183 1;14\
    186 -1;26970 -1;29612 -1;31864 -1;34329 -1;33906 -1;36121 -1;39867 -1;40301 -1;38770 -1;39\
    728 -1;40126 -1;40783 -1;44254 -1;44541 -1;44648 -1;44738 -1;39691 -1;41793 -1;45391 -1;45\
    593 -1;42420 -1;43047 -1;46292 -1;46347 -1;46476 -1;46535 -1;46694 -1;46810 -1;46914 -1;47\
    002 -1;47078 -1;47140 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14186 B16320.0;26970 B16320.33;29612 B16320.34;31864 B16320.35;34329 B16320.36;33906 B16320.5;\
    36121 B16320.6;39867 B16320.86;40301 B16320.8;38770 B16320.37;39728 B16320.38;40126 B16320.39;\
    40783 B16320.40;44254 B16320.13;44541 B16320.14;44648 B16320.87;44738 B16320.16;39691 B16320.4\
    1;41793 B16320.42;45391 B16320.43;45593 B16320.84;42420 B16320.21;43047 B16320.22;46292 B16320\
    .23;46347 B16320.85;46476 B16320.45;46535 B16320.69;46694 B16320.47;46810 B16320.70;46914 B163\
    20.29;47002 B16320.30;47078 B16320.31;47140 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14183 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-294473) 33554432, degreeTerms% "14183 1;14\
    185 -1;30782 -1;31599 -1;31943 -1;34536 -1;38769 -1;39727 -1;40114 -1;40782 -1;38770 -1;39\
    728 -1;40126 -1;40783 -1;44254 -1;44541 -1;44648 -1;44738 -1;44347 -1;45695 -1;45827 -1;45\
    983 -1;46475 -1;46534 -1;46693 -1;46809 -1;46476 -1;46535 -1;46694 -1;46810 -1;46914 -1;47\
    002 -1;47078 -1;47140 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14185 B16320.0;30782 B16320.49;31599 B16320.67;31943 B16320.51;34536 B16320.52;38769 B16320.9;\
    39727 B16320.10;40114 B16320.11;40782 B16320.12;38770 B16320.37;39728 B16320.38;40126 B16320.3\
    9;40783 B16320.40;44254 B16320.13;44541 B16320.14;44648 B16320.87;44738 B16320.16;44347 B16320\
    .53;45695 B16320.68;45827 B16320.55;45983 B16320.56;46475 B16320.25;46534 B16320.26;46693 B163\
    20.27;46809 B16320.28;46476 B16320.45;46535 B16320.69;46694 B16320.47;46810 B16320.70;46914 B1\
    6320.29;47002 B16320.30;47078 B16320.31;47140 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14183 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1545135) 67108864, degreeTerms% "14183 1;1\
    4184 -1;37913 -1;38696 -1;43998 -1;45042 -1;39638 -1;41790 -1;45374 -1;45592 -1;39691 -1;4\
    1793 -1;45391 -1;45593 -1;42420 -1;43047 -1;46292 -1;46347 -1;44347 -1;45695 -1;45827 -1;4\
    5983 -1;46475 -1;46534 -1;46693 -1;46809 -1;46476 -1;46535 -1;46694 -1;46810 -1;46914 -1;4\
    7002 -1;47078 -1;47140 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14184 B16320.0;37913 B16320.57;38696 B16320.58;43998 B16320.59;45042 B16320.60;39638 B163\
      20.17;41790 B16320.18;45374 B16320.72;45592 B16320.83;39691 B16320.41;41793 B16320.42;45\
      391 B16320.43;45593 B16320.84;42420 B16320.21;43047 B16320.22;46292 B16320.23;46347 B163\
      20.85;44347 B16320.53;45695 B16320.68;45827 B16320.55;45983 B16320.56;46475 B16320.25;46\
      534 B16320.26;46693 B16320.27;46809 B16320.28;46476 B16320.45;46535 B16320.69;46694 B163\
      20.47;46810 B16320.70;46914 B16320.29;47002 B16320.30;47078 B16320.31;47140 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14190 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-610025) 67108864, degreeTerms% "14190 1;14195 \
    -1;23142 -1;24074 -1;29613 -2;34331 -2;36124 -1;40303 -1;31600 -1;34538 -1;39729 -2;40784 -2;4\
    4542 -1;44739 -1;38693 -1;45041 -1;41795 -2;45594 -2;43049 -1;46348 -1;45693 -1;45984 -1;4653\
    6 -2;46811 -2;47003 -1;47141 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14195 B16320.0;23142 B16320.61;24074 B16320.62;29613 B16320.2;34331 B16320.4;29613 B16320\
      .34;34331 B16320.36;36124 B16320.6;40303 B16320.8;31600 B16320.67;34538 B16320.52;39729 \
      B16320.10;40784 B16320.12;39729 B16320.38;40784 B16320.40;44542 B16320.14;44739 B16320.1\
      6;38693 B16320.58;45041 B16320.60;41795 B16320.18;45594 B16320.83;41795 B16320.42;45594 \
      B16320.84;43049 B16320.22;46348 B16320.85;45693 B16320.68;45984 B16320.56;46536 B16320.2\
      6;46811 B16320.28;46536 B16320.69;46811 B16320.70;47003 B16320.30;47141 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14190 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-423975) 67108864, degreeTerms% "14190 1;14194 \
    -1;23393 -1;24074 -1;31874 -2;34331 -2;39877 -1;40303 -1;31960 -1;34538 -1;40147 -2;40784 -2;4\
    4659 -1;44739 -1;43979 -1;45041 -1;45394 -2;45594 -2;46296 -1;46348 -1;45828 -1;45984 -1;4669\
    5 -2;46811 -2;47079 -1;47141 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14194 B16320.0;23393 B16320.65;24074 B16320.62;31874 B16320.71;34331 B16320.4;31874 B16320.76;\
    34331 B16320.36;39877 B16320.7;40303 B16320.8;31960 B16320.51;34538 B16320.52;40147 B16320.11;\
    40784 B16320.12;40147 B16320.39;40784 B16320.40;44659 B16320.15;44739 B16320.16;43979 B16320.5\
    9;45041 B16320.60;45394 B16320.19;45594 B16320.83;45394 B16320.43;45594 B16320.84;46296 B16320\
    .23;46348 B16320.85;45828 B16320.55;45984 B16320.56;46695 B16320.27;46811 B16320.28;46695 B163\
    20.47;46811 B16320.70;47079 B16320.31;47141 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14190 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-647415) 33554432, degreeTerms% "14190 1;14\
    193 -1;26971 -1;29613 -1;31874 -1;34331 -1;33930 -1;36124 -1;39877 -1;40303 -1;38771 -1;39\
    729 -1;40147 -1;40784 -1;44255 -1;44542 -1;44659 -1;44739 -1;39672 -1;41795 -1;45394 -1;45\
    594 -1;42449 -1;43049 -1;46296 -1;46348 -1;46477 -1;46536 -1;46695 -1;46811 -1;46915 -1;47\
    003 -1;47079 -1;47141 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14193 B16320.66;26971 B16320.1;29613 B16320.2;31874 B16320.71;34331 B16320.4;33930 B16320.5;36\
    124 B16320.6;39877 B16320.7;40303 B16320.8;38771 B16320.9;39729 B16320.10;40147 B16320.11;4078\
    4 B16320.12;44255 B16320.13;44542 B16320.14;44659 B16320.15;44739 B16320.16;39672 B16320.17;41\
    795 B16320.18;45394 B16320.19;45594 B16320.83;42449 B16320.21;43049 B16320.22;46296 B16320.23;\
    46348 B16320.85;46477 B16320.25;46536 B16320.26;46695 B16320.27;46811 B16320.28;46915 B16320.2\
    9;47003 B16320.30;47079 B16320.31;47141 B16320.32"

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
noncomputable def row15 : WeightedRow := ⟨mkRat (-647415) 33554432, degreeTerms% "14190 1;14\
    193 -1;26971 -1;29613 -1;31874 -1;34331 -1;33930 -1;36124 -1;39877 -1;40303 -1;38771 -1;39\
    729 -1;40147 -1;40784 -1;44255 -1;44542 -1;44659 -1;44739 -1;39672 -1;41795 -1;45394 -1;45\
    594 -1;42449 -1;43049 -1;46296 -1;46348 -1;46477 -1;46536 -1;46695 -1;46811 -1;46915 -1;47\
    003 -1;47079 -1;47141 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows16384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16400


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14190 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-232453) 33554432, degreeTerms% "14190 1;14192 -\
    1;30783 -1;31600 -1;31960 -1;34538 -1;38771 -2;39729 -2;40147 -2;40784 -2;44255 -1;44542 -1;44\
    659 -1;44739 -1;44343 -1;45693 -1;45828 -1;45984 -1;46477 -2;46536 -2;46695 -2;46811 -2;46915 \
    -1;47003 -1;47079 -1;47141 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14192 B16320.0;30783 B16320.49;31600 B16320.67;31960 B16320.51;34538 B16320.52;38771 B16320.9;\
    39729 B16320.10;40147 B16320.11;40784 B16320.12;38771 B16320.37;39729 B16320.38;40147 B16320.3\
    9;40784 B16320.40;44255 B16320.13;44542 B16320.14;44659 B16320.15;44739 B16320.16;44343 B16320\
    .53;45693 B16320.68;45828 B16320.55;45984 B16320.56;46477 B16320.25;46536 B16320.26;46695 B163\
    20.27;46811 B16320.28;46477 B16320.45;46536 B16320.69;46695 B16320.47;46811 B16320.70;46915 B1\
    6320.29;47003 B16320.30;47079 B16320.31;47141 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14190 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-163335) 67108864, degreeTerms% "14190 1;14191 -\
    1;37886 -1;38693 -1;43979 -1;45041 -1;39672 -2;41795 -2;45394 -2;45594 -2;42449 -1;43049 -1;46\
    296 -1;46348 -1;44343 -1;45693 -1;45828 -1;45984 -1;46477 -2;46536 -2;46695 -2;46811 -2;46915 \
    -1;47003 -1;47079 -1;47141 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14191 B16320.0;37886 B16320.57;38693 B16320.58;43979 B16320.59;45041 B16320.60;39672 B163\
      20.17;41795 B16320.18;45394 B16320.19;45594 B16320.83;39672 B16320.41;41795 B16320.42;45\
      394 B16320.43;45594 B16320.84;42449 B16320.21;43049 B16320.22;46296 B16320.23;46348 B163\
      20.85;44343 B16320.53;45693 B16320.68;45828 B16320.55;45984 B16320.56;46477 B16320.25;46\
      536 B16320.26;46695 B16320.27;46811 B16320.28;46477 B16320.45;46536 B16320.69;46695 B163\
      20.47;46811 B16320.70;46915 B16320.29;47003 B16320.30;47079 B16320.31;47141 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14196 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1337745) 67108864, degreeTerms% "14196 1;14201 \
    -1;23143 -1;24075 -1;29609 -2;34332 -2;36120 -1;40304 -1;31601 -1;34541 -1;39731 -2;40786 -2;4\
    4543 -1;44740 -1;38695 -1;45044 -1;41789 -2;45597 -2;43046 -1;46349 -1;45696 -1;45988 -1;4654\
    1 -2;46816 -2;47004 -1;47142 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14201 B16320.0;23143 B16320.61;24075 B16320.62;29609 B16320.2;34332 B16320.4;29609 B16320\
      .34;34332 B16320.36;36120 B16320.6;40304 B16320.8;31601 B16320.67;34541 B16320.52;39731 \
      B16320.10;40786 B16320.12;39731 B16320.38;40786 B16320.40;44543 B16320.14;44740 B16320.1\
      6;38695 B16320.58;45044 B16320.60;41789 B16320.18;45597 B16320.83;41789 B16320.42;45597 \
      B16320.84;43046 B16320.22;46349 B16320.85;45696 B16320.68;45988 B16320.56;46541 B16320.2\
      6;46816 B16320.28;46541 B16320.69;46816 B16320.70;47004 B16320.30;47142 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14196 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-512663) 33554432, degreeTerms% "14196 1;14200 -\
    1;23412 -1;24075 -1;31886 -2;34332 -2;39878 -1;40304 -1;31971 -1;34541 -1;40168 -2;40786 -2;44\
    660 -1;44740 -1;44027 -1;45044 -1;45363 -2;45597 -2;46291 -1;46349 -1;45832 -1;45988 -1;46700 \
    -2;46816 -2;47080 -1;47142 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14200 B16320.0;23412 B16320.65;24075 B16320.62;31886 B16320.71;34332 B16320.4;31886 B16320.76;\
    34332 B16320.36;39878 B16320.7;40304 B16320.8;31971 B16320.51;34541 B16320.52;40168 B16320.11;\
    40786 B16320.12;40168 B16320.39;40786 B16320.40;44660 B16320.15;44740 B16320.16;44027 B16320.5\
    9;45044 B16320.60;45363 B16320.72;45597 B16320.83;45363 B16320.88;45597 B16320.84;46291 B16320\
    .23;46349 B16320.85;45832 B16320.55;45988 B16320.56;46700 B16320.27;46816 B16320.28;46700 B163\
    20.47;46816 B16320.70;47080 B16320.31;47142 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14196 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-253165) 33554432, degreeTerms% "14196 1;14199 -\
    1;26933 -1;29609 -1;31886 -1;34332 -1;33884 -1;36120 -1;39878 -1;40304 -1;38772 -1;39731 -1;40\
    168 -1;40786 -1;44256 -1;44543 -1;44660 -1;44740 -1;39627 -1;41789 -1;45363 -1;45597 -1;42396 \
    -1;43046 -1;46291 -1;46349 -1;46481 -1;46541 -1;46700 -1;46816 -1;46916 -1;47004 -1;47080 -1;4\
    7142 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14199 B16320.66;26933 B16320.1;29609 B16320.2;31886 B16320.71;34332 B16320.4;33884 B16320.5;36\
    120 B16320.6;39878 B16320.7;40304 B16320.8;38772 B16320.9;39731 B16320.10;40168 B16320.11;4078\
    6 B16320.12;44256 B16320.13;44543 B16320.14;44660 B16320.15;44740 B16320.16;39627 B16320.17;41\
    789 B16320.18;45363 B16320.72;45597 B16320.83;42396 B16320.21;43046 B16320.22;46291 B16320.23;\
    46349 B16320.85;46481 B16320.25;46541 B16320.26;46700 B16320.27;46816 B16320.28;46916 B16320.2\
    9;47004 B16320.30;47080 B16320.31;47142 B16320.32"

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
noncomputable def row5 : WeightedRow := ⟨mkRat (-253165) 33554432, degreeTerms% "14196 1;14199 -\
    1;26933 -1;29609 -1;31886 -1;34332 -1;33884 -1;36120 -1;39878 -1;40304 -1;38772 -1;39731 -1;40\
    168 -1;40786 -1;44256 -1;44543 -1;44660 -1;44740 -1;39627 -1;41789 -1;45363 -1;45597 -1;42396 \
    -1;43046 -1;46291 -1;46349 -1;46481 -1;46541 -1;46700 -1;46816 -1;46916 -1;47004 -1;47080 -1;4\
    7142 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14196 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-216669) 16777216, degreeTerms% "14196 1;14198 -\
    1;30784 -1;31601 -1;31971 -1;34541 -1;38772 -2;39731 -2;40168 -2;40786 -2;44256 -1;44543 -1;44\
    660 -1;44740 -1;44348 -1;45696 -1;45832 -1;45988 -1;46481 -2;46541 -2;46700 -2;46816 -2;46916 \
    -1;47004 -1;47080 -1;47142 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14198 B16320.0;30784 B16320.49;31601 B16320.67;31971 B16320.51;34541 B16320.52;38772 B16320.9;\
    39731 B16320.10;40168 B16320.11;40786 B16320.12;38772 B16320.37;39731 B16320.38;40168 B16320.3\
    9;40786 B16320.40;44256 B16320.13;44543 B16320.14;44660 B16320.15;44740 B16320.16;44348 B16320\
    .53;45696 B16320.68;45832 B16320.55;45988 B16320.56;46481 B16320.25;46541 B16320.26;46700 B163\
    20.27;46816 B16320.28;46481 B16320.45;46541 B16320.69;46700 B16320.47;46816 B16320.70;46916 B1\
    6320.29;47004 B16320.30;47080 B16320.31;47142 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14196 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-479447) 67108864, degreeTerms% "14196 1;14197 -\
    1;37912 -1;38695 -1;44027 -1;45044 -1;39627 -2;41789 -2;45363 -2;45597 -2;42396 -1;43046 -1;46\
    291 -1;46349 -1;44348 -1;45696 -1;45832 -1;45988 -1;46481 -2;46541 -2;46700 -2;46816 -2;46916 \
    -1;47004 -1;47080 -1;47142 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14197 B16320.0;37912 B16320.57;38695 B16320.58;44027 B16320.59;45044 B16320.60;39627 B163\
      20.17;41789 B16320.18;45363 B16320.72;45597 B16320.83;39627 B16320.41;41789 B16320.42;45\
      363 B16320.88;45597 B16320.84;42396 B16320.21;43046 B16320.22;46291 B16320.23;46349 B163\
      20.85;44348 B16320.53;45696 B16320.68;45832 B16320.55;45988 B16320.56;46481 B16320.25;46\
      541 B16320.26;46700 B16320.27;46816 B16320.28;46481 B16320.45;46541 B16320.69;46700 B163\
      20.47;46816 B16320.70;46916 B16320.29;47004 B16320.30;47080 B16320.31;47142 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14202 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1488633) 67108864, degreeTerms% "14202 1;14\
    208 -1;23144 -1;24076 -1;29610 -1;34333 -1;29614 -1;34335 -1;36122 -1;40306 -1;31597 -1;34\
    539 -1;39730 -1;40785 -1;39733 -1;40787 -1;44544 -1;44741 -1;38697 -1;45045 -1;41792 -1;45\
    598 -1;41794 -1;45599 -1;43048 -1;46350 -1;45691 -1;45987 -1;46540 -1;46815 -1;46542 -1;46\
    817 -1;47005 -1;47143 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14208 B16320.0;23144 B16320.61;24076 B16320.62;29610 B16320.2;34333 B16320.4;29614 B16320\
      .34;34335 B16320.36;36122 B16320.6;40306 B16320.8;31597 B16320.67;34539 B16320.52;39730 \
      B16320.10;40785 B16320.12;39733 B16320.38;40787 B16320.40;44544 B16320.14;44741 B16320.1\
      6;38697 B16320.58;45045 B16320.60;41792 B16320.18;45598 B16320.83;41794 B16320.42;45599 \
      B16320.84;43048 B16320.22;46350 B16320.85;45691 B16320.68;45987 B16320.56;46540 B16320.2\
      6;46815 B16320.28;46542 B16320.69;46817 B16320.70;47005 B16320.30;47143 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14202 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1168021) 67108864, degreeTerms% "14202 1;14\
    207 -1;23413 -1;24076 -1;31891 -1;34333 -1;31893 -1;34335 -1;39880 -1;40306 -1;31969 -1;34\
    539 -1;40167 -1;40785 -1;40170 -1;40787 -1;44662 -1;44741 -1;44028 -1;45045 -1;45390 -1;45\
    598 -1;45392 -1;45599 -1;46294 -1;46350 -1;45831 -1;45987 -1;46699 -1;46815 -1;46701 -1;46\
    817 -1;47081 -1;47143 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14207 B16320.0;23413 B16320.65;24076 B16320.62;31891 B16320.3;34333 B16320.4;31893 B16320\
      .35;34335 B16320.36;39880 B16320.7;40306 B16320.8;31969 B16320.51;34539 B16320.52;40167 \
      B16320.11;40785 B16320.12;40170 B16320.39;40787 B16320.40;44662 B16320.15;44741 B16320.1\
      6;44028 B16320.59;45045 B16320.60;45390 B16320.19;45598 B16320.83;45392 B16320.43;45599 \
      B16320.84;46294 B16320.23;46350 B16320.85;45831 B16320.55;45987 B16320.56;46699 B16320.2\
      7;46815 B16320.28;46701 B16320.47;46817 B16320.70;47081 B16320.31;47143 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14202 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1635861) 67108864, degreeTerms% "14202 1;1\
    4206 -1;26942 -1;29610 -1;31891 -1;34333 -1;33914 -1;36122 -1;39880 -1;40306 -1;38752 -1;3\
    9730 -1;40167 -1;40785 -1;44257 -1;44544 -1;44662 -1;44741 -1;39648 -1;41792 -1;45390 -1;4\
    5598 -1;42436 -1;43048 -1;46294 -1;46350 -1;46456 -1;46540 -1;46699 -1;46815 -1;46917 -1;4\
    7005 -1;47081 -1;47143 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14206 B16320.0;26942 B16320.1;29610 B16320.2;31891 B16320.3;34333 B16320.4;33914 B16320.5;3612\
    2 B16320.6;39880 B16320.7;40306 B16320.8;38752 B16320.73;39730 B16320.10;40167 B16320.11;4078\
    5 B16320.12;44257 B16320.13;44544 B16320.14;44662 B16320.15;44741 B16320.16;39648 B16320.17;41\
    792 B16320.18;45390 B16320.19;45598 B16320.83;42436 B16320.21;43048 B16320.22;46294 B16320.23;\
    46350 B16320.85;46456 B16320.74;46540 B16320.26;46699 B16320.27;46815 B16320.28;46917 B16320.2\
    9;47005 B16320.30;47081 B16320.31;47143 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14202 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1215) 65536, degreeTerms% "14202 1;14205 -1;26\
    972 -1;29614 -1;31893 -1;34335 -1;33914 -1;36122 -1;39880 -1;40306 -1;38774 -1;39733 -1;40170 \
    -1;40787 -1;44257 -1;44544 -1;44662 -1;44741 -1;39692 -1;41794 -1;45392 -1;45599 -1;42436 -1;4\
    3048 -1;46294 -1;46350 -1;46482 -1;46542 -1;46701 -1;46817 -1;46917 -1;47005 -1;47081 -1;4714\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14205 B16320.0;26972 B16320.33;29614 B16320.34;31893 B16320.35;34335 B16320.36;33914 B163\
      20.5;36122 B16320.6;39880 B16320.7;40306 B16320.8;38774 B16320.37;39733 B16320.38;40170 \
      B16320.39;40787 B16320.40;44257 B16320.13;44544 B16320.14;44662 B16320.15;44741 B16320.1\
      6;39692 B16320.41;41794 B16320.42;45392 B16320.43;45599 B16320.84;42436 B16320.21;43048 \
      B16320.22;46294 B16320.23;46350 B16320.85;46482 B16320.45;46542 B16320.69;46701 B16320.4\
      7;46817 B16320.70;46917 B16320.29;47005 B16320.30;47081 B16320.31;47143 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14202 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-923065) 33554432, degreeTerms% "14202 1;14\
    204 -1;30777 -1;31597 -1;31969 -1;34539 -1;38752 -1;39730 -1;40167 -1;40785 -1;38774 -1;39\
    733 -1;40170 -1;40787 -1;44257 -1;44544 -1;44662 -1;44741 -1;44340 -1;45691 -1;45831 -1;45\
    987 -1;46456 -1;46540 -1;46699 -1;46815 -1;46482 -1;46542 -1;46701 -1;46817 -1;46917 -1;47\
    005 -1;47081 -1;47143 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14204 B16320.0;30777 B16320.49;31597 B16320.67;31969 B16320.51;34539 B16320.52;38752 B163\
      20.73;39730 B16320.10;40167 B16320.11;40785 B16320.12;38774 B16320.37;39733 B16320.38;40\
      170 B16320.39;40787 B16320.40;44257 B16320.13;44544 B16320.14;44662 B16320.15;44741 B163\
      20.16;44340 B16320.53;45691 B16320.68;45831 B16320.55;45987 B16320.56;46456 B16320.74;46\
      540 B16320.26;46699 B16320.27;46815 B16320.28;46482 B16320.45;46542 B16320.69;46701 B163\
      20.47;46817 B16320.70;46917 B16320.29;47005 B16320.30;47081 B16320.31;47143 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14202 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1395277) 67108864, degreeTerms% "14202 1;1\
    4203 -1;37914 -1;38697 -1;44028 -1;45045 -1;39648 -1;41792 -1;45390 -1;45598 -1;39692 -1;4\
    1794 -1;45392 -1;45599 -1;42436 -1;43048 -1;46294 -1;46350 -1;44340 -1;45691 -1;45831 -1;4\
    5987 -1;46456 -1;46540 -1;46699 -1;46815 -1;46482 -1;46542 -1;46701 -1;46817 -1;46917 -1;4\
    7005 -1;47081 -1;47143 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14203 B16320.0;37914 B16320.57;38697 B16320.58;44028 B16320.59;45045 B16320.60;39648 B163\
      20.17;41792 B16320.18;45390 B16320.19;45598 B16320.83;39692 B16320.41;41794 B16320.42;45\
      392 B16320.43;45599 B16320.84;42436 B16320.21;43048 B16320.22;46294 B16320.23;46350 B163\
      20.85;44340 B16320.53;45691 B16320.68;45831 B16320.55;45987 B16320.56;46456 B16320.74;46\
      540 B16320.26;46699 B16320.27;46815 B16320.28;46482 B16320.45;46542 B16320.69;46701 B163\
      20.47;46817 B16320.70;46917 B16320.29;47005 B16320.30;47081 B16320.31;47143 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14209 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1807397) 67108864, degreeTerms% "14209 1;1\
    4214 -1;23145 -1;24077 -1;29615 -2;34346 -2;36112 -1;40307 -1;31609 -1;34562 -1;39756 -2;4\
    0800 -2;44547 -1;44742 -1;38661 -1;45020 -1;41755 -2;45589 -2;43029 -1;46344 -1;45697 -1;4\
    6001 -1;46543 -2;46818 -2;47006 -1;47144 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14214 B16320.0;23145 B16320.61;24077 B16320.62;29615 B16320.2;34346 B16320.4;29615 B16320\
      .34;34346 B16320.36;36112 B16320.6;40307 B16320.8;31609 B16320.67;34562 B16320.52;39756 \
      B16320.10;40800 B16320.12;39756 B16320.38;40800 B16320.40;44547 B16320.14;44742 B16320.1\
      6;38661 B16320.58;45020 B16320.60;41755 B16320.18;45589 B16320.20;41755 B16320.42;45589 \
      B16320.44;43029 B16320.22;46344 B16320.24;45697 B16320.68;46001 B16320.56;46543 B16320.2\
      6;46818 B16320.28;46543 B16320.69;46818 B16320.70;47006 B16320.30;47144 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14209 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-837871) 33554432, degreeTerms% "14209 1;14213 \
    -1;23414 -1;24077 -1;31894 -2;34346 -2;39881 -1;40307 -1;31979 -1;34562 -1;40179 -2;40800 -2;4\
    4664 -1;44742 -1;44009 -1;45020 -1;45380 -2;45589 -2;46281 -1;46344 -1;45845 -1;46001 -1;4671\
    4 -2;46818 -2;47082 -1;47144 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14213 B16320.0;23414 B16320.65;24077 B16320.62;31894 B16320.3;34346 B16320.4;31894 B16320\
      .35;34346 B16320.36;39881 B16320.7;40307 B16320.8;31979 B16320.51;34562 B16320.52;40179 \
      B16320.11;40800 B16320.12;40179 B16320.39;40800 B16320.40;44664 B16320.15;44742 B16320.1\
      6;44009 B16320.59;45020 B16320.60;45380 B16320.19;45589 B16320.20;45380 B16320.43;45589 \
      B16320.44;46281 B16320.23;46344 B16320.24;45845 B16320.55;46001 B16320.56;46714 B16320.2\
      7;46818 B16320.28;46714 B16320.47;46818 B16320.70;47082 B16320.31;47144 B16320.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16416


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14209 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-772781) 33554432, degreeTerms% "14209 1;14212 -\
    1;26973 -1;29615 -1;31894 -1;34346 -1;33926 -1;36112 -1;39881 -1;40307 -1;38784 -1;39756 -1;40\
    179 -1;40800 -1;44260 -1;44547 -1;44664 -1;44742 -1;39660 -1;41755 -1;45380 -1;45589 -1;42439 \
    -1;43029 -1;46281 -1;46344 -1;46492 -1;46543 -1;46714 -1;46818 -1;46918 -1;47006 -1;47082 -1;4\
    7144 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14212 B16320.66;26973 B16320.1;29615 B16320.2;31894 B16320.3;34346 B16320.4;33926 B16320.5;361\
    12 B16320.6;39881 B16320.7;40307 B16320.8;38784 B16320.9;39756 B16320.10;40179 B16320.11;4080\
    0 B16320.12;44260 B16320.13;44547 B16320.14;44664 B16320.15;44742 B16320.16;39660 B16320.17;41\
    755 B16320.18;45380 B16320.19;45589 B16320.20;42439 B16320.21;43029 B16320.22;46281 B16320.23;\
    46344 B16320.24;46492 B16320.25;46543 B16320.26;46714 B16320.27;46818 B16320.28;46918 B16320.2\
    9;47006 B16320.30;47082 B16320.31;47144 B16320.32"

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
noncomputable def row1 : WeightedRow := ⟨mkRat (-772781) 33554432, degreeTerms% "14209 1;14212 -\
    1;26973 -1;29615 -1;31894 -1;34346 -1;33926 -1;36112 -1;39881 -1;40307 -1;38784 -1;39756 -1;40\
    179 -1;40800 -1;44260 -1;44547 -1;44664 -1;44742 -1;39660 -1;41755 -1;45380 -1;45589 -1;42439 \
    -1;43029 -1;46281 -1;46344 -1;46492 -1;46543 -1;46714 -1;46818 -1;46918 -1;47006 -1;47082 -1;4\
    7144 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14209 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2105705) 67108864, degreeTerms% "14209 1;14211 \
    -1;30816 -1;31609 -1;31979 -1;34562 -1;38784 -2;39756 -2;40179 -2;40800 -2;44260 -1;44547 -1;4\
    4664 -1;44742 -1;44369 -1;45697 -1;45845 -1;46001 -1;46492 -2;46543 -2;46714 -2;46818 -2;4691\
    8 -1;47006 -1;47082 -1;47144 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14211 B16320.0;30816 B16320.49;31609 B16320.67;31979 B16320.51;34562 B16320.52;38784 B16320.9;\
    39756 B16320.10;40179 B16320.11;40800 B16320.12;38784 B16320.37;39756 B16320.38;40179 B16320.3\
    9;40800 B16320.40;44260 B16320.13;44547 B16320.14;44664 B16320.15;44742 B16320.16;44369 B16320\
    .53;45697 B16320.68;45845 B16320.55;46001 B16320.56;46492 B16320.25;46543 B16320.26;46714 B163\
    20.27;46818 B16320.28;46492 B16320.45;46543 B16320.69;46714 B16320.47;46818 B16320.70;46918 B1\
    6320.29;47006 B16320.30;47082 B16320.31;47144 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14209 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-404389) 16777216, degreeTerms% "14209 1;14210 -\
    1;37873 -1;38661 -1;44009 -1;45020 -1;39660 -2;41755 -2;45380 -2;45589 -2;42439 -1;43029 -1;46\
    281 -1;46344 -1;44369 -1;45697 -1;45845 -1;46001 -1;46492 -2;46543 -2;46714 -2;46818 -2;46918 \
    -1;47006 -1;47082 -1;47144 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14210 B16320.0;37873 B16320.57;38661 B16320.58;44009 B16320.59;45020 B16320.60;39660 B163\
      20.17;41755 B16320.18;45380 B16320.19;45589 B16320.20;39660 B16320.41;41755 B16320.42;45\
      380 B16320.43;45589 B16320.44;42439 B16320.21;43029 B16320.22;46281 B16320.23;46344 B163\
      20.24;44369 B16320.53;45697 B16320.68;45845 B16320.55;46001 B16320.56;46492 B16320.25;46\
      543 B16320.26;46714 B16320.27;46818 B16320.28;46492 B16320.45;46543 B16320.69;46714 B163\
      20.47;46818 B16320.70;46918 B16320.29;47006 B16320.30;47082 B16320.31;47144 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14215 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-876845) 67108864, degreeTerms% "14215 1;14221 -\
    1;23147 -1;24079 -1;29617 -1;34347 -1;29621 -1;34348 -1;36115 -1;40308 -1;31613 -1;34563 -1;39\
    757 -1;40801 -1;39758 -1;40802 -1;44548 -1;44743 -1;38669 -1;45025 -1;41760 -1;45592 -1;41763 \
    -1;45595 -1;43033 -1;46347 -1;45704 -1;46003 -1;46544 -1;46820 -1;46545 -1;46821 -1;47010 -1;4\
    7146 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14221 B16320.0;23147 B16320.61;24079 B16320.62;29617 B16320.2;34347 B16320.4;29621 B16320\
      .34;34348 B16320.36;36115 B16320.6;40308 B16320.8;31613 B16320.67;34563 B16320.52;39757 \
      B16320.10;40801 B16320.12;39758 B16320.38;40802 B16320.40;44548 B16320.14;44743 B16320.1\
      6;38669 B16320.58;45025 B16320.60;41760 B16320.18;45592 B16320.20;41763 B16320.42;45595 \
      B16320.44;43033 B16320.22;46347 B16320.24;45704 B16320.68;46003 B16320.56;46544 B16320.2\
      6;46820 B16320.28;46545 B16320.69;46821 B16320.70;47010 B16320.30;47146 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14215 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-901293) 67108864, degreeTerms% "14215 1;14220 -\
    1;23386 -1;24079 -1;31858 -1;34347 -1;31865 -1;34348 -1;39868 -1;40308 -1;31946 -1;34563 -1;40\
    116 -1;40801 -1;40128 -1;40802 -1;44649 -1;44743 -1;43994 -1;45025 -1;45373 -1;45592 -1;45384 \
    -1;45595 -1;46284 -1;46347 -1;45847 -1;46003 -1;46716 -1;46820 -1;46717 -1;46821 -1;47084 -1;4\
    7146 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14220 B16320.0;23386 B16320.65;24079 B16320.62;31858 B16320.71;34347 B16320.4;31865 B1632\
      0.35;34348 B16320.36;39868 B16320.86;40308 B16320.8;31946 B16320.51;34563 B16320.52;4011\
      6 B16320.11;40801 B16320.12;40128 B16320.39;40802 B16320.40;44649 B16320.87;44743 B16320\
      .16;43994 B16320.59;45025 B16320.60;45373 B16320.72;45592 B16320.20;45384 B16320.43;4559\
      5 B16320.44;46284 B16320.23;46347 B16320.24;45847 B16320.55;46003 B16320.56;46716 B16320\
      .27;46820 B16320.28;46717 B16320.47;46821 B16320.70;47084 B16320.31;47146 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14215 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-637999) 33554432, degreeTerms% "14215 1;14219 -\
    1;26924 -1;29617 -1;31858 -1;34347 -1;33905 -1;36115 -1;39868 -1;40308 -1;38773 -1;39757 -1;40\
    116 -1;40801 -1;44261 -1;44548 -1;44649 -1;44743 -1;39633 -1;41760 -1;45373 -1;45592 -1;42418 \
    -1;43033 -1;46284 -1;46347 -1;46478 -1;46544 -1;46716 -1;46820 -1;46922 -1;47010 -1;47084 -1;4\
    7146 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14219 B16320.0;26924 B16320.1;29617 B16320.2;31858 B16320.71;34347 B16320.4;33905 B16320.\
      5;36115 B16320.6;39868 B16320.86;40308 B16320.8;38773 B16320.73;39757 B16320.10;40116 B1\
      6320.11;40801 B16320.12;44261 B16320.13;44548 B16320.14;44649 B16320.87;44743 B16320.16;\
      39633 B16320.17;41760 B16320.18;45373 B16320.72;45592 B16320.20;42418 B16320.21;43033 B1\
      6320.22;46284 B16320.23;46347 B16320.24;46478 B16320.74;46544 B16320.26;46716 B16320.27;\
      46820 B16320.28;46922 B16320.29;47010 B16320.30;47084 B16320.31;47146 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14215 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-627979) 33554432, degreeTerms% "14215 1;14218 -\
    1;26974 -1;29621 -1;31865 -1;34348 -1;33905 -1;36115 -1;39868 -1;40308 -1;38785 -1;39758 -1;40\
    128 -1;40802 -1;44261 -1;44548 -1;44649 -1;44743 -1;39666 -1;41763 -1;45384 -1;45595 -1;42418 \
    -1;43033 -1;46284 -1;46347 -1;46493 -1;46545 -1;46717 -1;46821 -1;46922 -1;47010 -1;47084 -1;4\
    7146 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14218 B16320.0;26974 B16320.33;29621 B16320.34;31865 B16320.35;34348 B16320.36;33905 B16320.5;\
    36115 B16320.6;39868 B16320.86;40308 B16320.8;38785 B16320.37;39758 B16320.38;40128 B16320.39;\
    40802 B16320.40;44261 B16320.13;44548 B16320.14;44649 B16320.87;44743 B16320.16;39666 B16320.4\
    1;41763 B16320.42;45384 B16320.43;45595 B16320.44;42418 B16320.21;43033 B16320.22;46284 B16320\
    .23;46347 B16320.24;46493 B16320.45;46545 B16320.69;46717 B16320.47;46821 B16320.70;46922 B163\
    20.29;47010 B16320.30;47084 B16320.31;47146 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14215 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-413531) 33554432, degreeTerms% "14215 1;14217 -\
    1;30817 -1;31613 -1;31946 -1;34563 -1;38773 -1;39757 -1;40116 -1;40801 -1;38785 -1;39758 -1;40\
    128 -1;40802 -1;44261 -1;44548 -1;44649 -1;44743 -1;44374 -1;45704 -1;45847 -1;46003 -1;46478 \
    -1;46544 -1;46716 -1;46820 -1;46493 -1;46545 -1;46717 -1;46821 -1;46922 -1;47010 -1;47084 -1;4\
    7146 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14217 B16320.0;30817 B16320.49;31613 B16320.67;31946 B16320.51;34563 B16320.52;38773 B163\
      20.73;39757 B16320.10;40116 B16320.11;40801 B16320.12;38785 B16320.37;39758 B16320.38;40\
      128 B16320.39;40802 B16320.40;44261 B16320.13;44548 B16320.14;44649 B16320.87;44743 B163\
      20.16;44374 B16320.53;45704 B16320.68;45847 B16320.55;46003 B16320.56;46478 B16320.74;46\
      544 B16320.26;46716 B16320.27;46820 B16320.28;46493 B16320.45;46545 B16320.69;46717 B163\
      20.47;46821 B16320.70;46922 B16320.29;47010 B16320.30;47084 B16320.31;47146 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14215 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1524613) 67108864, degreeTerms% "14215 1;14\
    216 -1;37880 -1;38669 -1;43994 -1;45025 -1;39633 -1;41760 -1;45373 -1;45592 -1;39666 -1;41\
    763 -1;45384 -1;45595 -1;42418 -1;43033 -1;46284 -1;46347 -1;44374 -1;45704 -1;45847 -1;46\
    003 -1;46478 -1;46544 -1;46716 -1;46820 -1;46493 -1;46545 -1;46717 -1;46821 -1;46922 -1;47\
    010 -1;47084 -1;47146 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14216 B16320.0;37880 B16320.57;38669 B16320.58;43994 B16320.59;45025 B16320.60;39633 B163\
      20.17;41760 B16320.18;45373 B16320.72;45592 B16320.20;39666 B16320.41;41763 B16320.42;45\
      384 B16320.43;45595 B16320.44;42418 B16320.21;43033 B16320.22;46284 B16320.23;46347 B163\
      20.24;44374 B16320.53;45704 B16320.68;45847 B16320.55;46003 B16320.56;46478 B16320.74;46\
      544 B16320.26;46716 B16320.27;46820 B16320.28;46493 B16320.45;46545 B16320.69;46717 B163\
      20.47;46821 B16320.70;46922 B16320.29;47010 B16320.30;47084 B16320.31;47146 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14222 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-187443) 33554432, degreeTerms% "14222 1;14227 \
    -1;23148 -1;24080 -1;29622 -2;34350 -2;36117 -1;40310 -1;31614 -1;34565 -1;39759 -2;40803 -2;4\
    4549 -1;44744 -1;38666 -1;45024 -1;41765 -2;45598 -2;43035 -1;46350 -1;45702 -1;46004 -1;4654\
    6 -2;46822 -2;47011 -1;47147 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14227 B16320.0;23148 B16320.61;24080 B16320.62;29622 B16320.2;34350 B16320.4;29622 B16320\
      .34;34350 B16320.36;36117 B16320.6;40310 B16320.8;31614 B16320.67;34565 B16320.52;39759 \
      B16320.10;40803 B16320.12;39759 B16320.38;40803 B16320.40;44549 B16320.14;44744 B16320.1\
      6;38666 B16320.58;45024 B16320.60;41765 B16320.18;45598 B16320.20;41765 B16320.42;45598 \
      B16320.44;43035 B16320.22;46350 B16320.24;45702 B16320.68;46004 B16320.56;46546 B16320.2\
      6;46822 B16320.28;46546 B16320.69;46822 B16320.70;47011 B16320.30;47147 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14222 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-675921) 67108864, degreeTerms% "14222 1;14226 \
    -1;23394 -1;24080 -1;31875 -2;34350 -2;39882 -1;40310 -1;31962 -1;34565 -1;40149 -2;40803 -2;4\
    4665 -1;44744 -1;43976 -1;45024 -1;45387 -2;45598 -2;46288 -1;46350 -1;45848 -1;46004 -1;4671\
    8 -2;46822 -2;47085 -1;47147 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14226 B16320.0;23394 B16320.65;24080 B16320.62;31875 B16320.71;34350 B16320.4;31875 B16320.76;\
    34350 B16320.36;39882 B16320.7;40310 B16320.8;31962 B16320.51;34565 B16320.52;40149 B16320.11;\
    40803 B16320.12;40149 B16320.39;40803 B16320.40;44665 B16320.15;44744 B16320.16;43976 B16320.5\
    9;45024 B16320.60;45387 B16320.19;45598 B16320.20;45387 B16320.43;45598 B16320.44;46288 B16320\
    .23;46350 B16320.24;45848 B16320.55;46004 B16320.56;46718 B16320.27;46822 B16320.28;46718 B163\
    20.47;46822 B16320.70;47085 B16320.31;47147 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14222 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-280849) 16777216, degreeTerms% "14222 1;14\
    225 -1;26975 -1;29622 -1;31875 -1;34350 -1;33928 -1;36117 -1;39882 -1;40310 -1;38786 -1;39\
    759 -1;40149 -1;40803 -1;44262 -1;44549 -1;44665 -1;44744 -1;39661 -1;41765 -1;45387 -1;45\
    598 -1;42442 -1;43035 -1;46288 -1;46350 -1;46494 -1;46546 -1;46718 -1;46822 -1;46923 -1;47\
    011 -1;47085 -1;47147 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14225 B16320.66;26975 B16320.1;29622 B16320.2;31875 B16320.71;34350 B16320.4;33928 B16320.5;36\
    117 B16320.6;39882 B16320.7;40310 B16320.8;38786 B16320.9;39759 B16320.10;40149 B16320.11;4080\
    3 B16320.12;44262 B16320.13;44549 B16320.14;44665 B16320.15;44744 B16320.16;39661 B16320.17;41\
    765 B16320.18;45387 B16320.19;45598 B16320.20;42442 B16320.21;43035 B16320.22;46288 B16320.23;\
    46350 B16320.24;46494 B16320.25;46546 B16320.26;46718 B16320.27;46822 B16320.28;46923 B16320.2\
    9;47011 B16320.30;47085 B16320.31;47147 B16320.32"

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
noncomputable def row13 : WeightedRow := ⟨mkRat (-280849) 16777216, degreeTerms% "14222 1;14\
    225 -1;26975 -1;29622 -1;31875 -1;34350 -1;33928 -1;36117 -1;39882 -1;40310 -1;38786 -1;39\
    759 -1;40149 -1;40803 -1;44262 -1;44549 -1;44665 -1;44744 -1;39661 -1;41765 -1;45387 -1;45\
    598 -1;42442 -1;43035 -1;46288 -1;46350 -1;46494 -1;46546 -1;46718 -1;46822 -1;46923 -1;47\
    011 -1;47085 -1;47147 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14222 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-997611) 67108864, degreeTerms% "14222 1;14224 \
    -1;30818 -1;31614 -1;31962 -1;34565 -1;38786 -2;39759 -2;40149 -2;40803 -2;44262 -1;44549 -1;4\
    4665 -1;44744 -1;44370 -1;45702 -1;45848 -1;46004 -1;46494 -2;46546 -2;46718 -2;46822 -2;4692\
    3 -1;47011 -1;47085 -1;47147 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14224 B16320.0;30818 B16320.49;31614 B16320.67;31962 B16320.51;34565 B16320.52;38786 B16320.9;\
    39759 B16320.10;40149 B16320.11;40803 B16320.12;38786 B16320.37;39759 B16320.38;40149 B16320.3\
    9;40803 B16320.40;44262 B16320.13;44549 B16320.14;44665 B16320.15;44744 B16320.16;44370 B16320\
    .53;45702 B16320.68;45848 B16320.55;46004 B16320.56;46494 B16320.25;46546 B16320.26;46718 B163\
    20.27;46822 B16320.28;46494 B16320.45;46546 B16320.69;46718 B16320.47;46822 B16320.70;46923 B1\
    6320.29;47011 B16320.30;47085 B16320.31;47147 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14222 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1308457) 67108864, degreeTerms% "14222 1;1\
    4223 -1;37874 -1;38666 -1;43976 -1;45024 -1;39661 -2;41765 -2;45387 -2;45598 -2;42442 -1;4\
    3035 -1;46288 -1;46350 -1;44370 -1;45702 -1;45848 -1;46004 -1;46494 -2;46546 -2;46718 -2;4\
    6822 -2;46923 -1;47011 -1;47085 -1;47147 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14223 B16320.0;37874 B16320.57;38666 B16320.58;43976 B16320.59;45024 B16320.60;39661 B163\
      20.17;41765 B16320.18;45387 B16320.19;45598 B16320.20;39661 B16320.41;41765 B16320.42;45\
      387 B16320.43;45598 B16320.44;42442 B16320.21;43035 B16320.22;46288 B16320.23;46350 B163\
      20.24;44370 B16320.53;45702 B16320.68;45848 B16320.55;46004 B16320.56;46494 B16320.25;46\
      546 B16320.26;46718 B16320.27;46822 B16320.28;46494 B16320.45;46546 B16320.69;46718 B163\
      20.47;46822 B16320.70;46923 B16320.29;47011 B16320.30;47085 B16320.31;47147 B16320.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16432


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14228 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-505187) 67108864, degreeTerms% "14228 1;14233 -\
    1;23149 -1;24082 -1;29618 -2;34351 -2;36114 -1;40311 -1;31615 -1;34568 -1;39761 -2;40805 -2;44\
    550 -1;44745 -1;38668 -1;45028 -1;41759 -2;45591 -2;43032 -1;46346 -1;45705 -1;46008 -1;46547 \
    -2;46823 -2;47012 -1;47148 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14233 B16320.0;23149 B16320.61;24082 B16320.62;29618 B16320.2;34351 B16320.4;29618 B16320\
      .34;34351 B16320.36;36114 B16320.6;40311 B16320.8;31615 B16320.67;34568 B16320.52;39761 \
      B16320.10;40805 B16320.12;39761 B16320.38;40805 B16320.40;44550 B16320.14;44745 B16320.1\
      6;38668 B16320.58;45028 B16320.60;41759 B16320.18;45591 B16320.20;41759 B16320.42;45591 \
      B16320.44;43032 B16320.22;46346 B16320.24;45705 B16320.68;46008 B16320.56;46547 B16320.6\
      3;46823 B16320.64;46547 B16320.46;46823 B16320.48;47012 B16320.30;47148 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14228 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-354777) 67108864, degreeTerms% "14228 1;14232 -\
    1;23415 -1;24082 -1;31887 -2;34351 -2;39883 -1;40311 -1;31982 -1;34568 -1;40181 -2;40805 -2;44\
    666 -1;44745 -1;44013 -1;45028 -1;45362 -2;45591 -2;46283 -1;46346 -1;45852 -1;46008 -1;46723 \
    -2;46823 -2;47086 -1;47148 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14232 B16320.0;23415 B16320.65;24082 B16320.62;31887 B16320.71;34351 B16320.4;31887 B16320.76;\
    34351 B16320.36;39883 B16320.7;40311 B16320.8;31982 B16320.51;34568 B16320.52;40181 B16320.11;\
    40805 B16320.12;40181 B16320.39;40805 B16320.40;44666 B16320.15;44745 B16320.16;44013 B16320.5\
    9;45028 B16320.60;45362 B16320.72;45591 B16320.20;45362 B16320.88;45591 B16320.44;46283 B16320\
    .23;46346 B16320.24;45852 B16320.55;46008 B16320.56;46723 B16320.27;46823 B16320.64;46723 B163\
    20.47;46823 B16320.48;47086 B16320.31;47148 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14228 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-352577) 67108864, degreeTerms% "14228 1;14231 -\
    1;26934 -1;29618 -1;31887 -1;34351 -1;33883 -1;36114 -1;39883 -1;40311 -1;38781 -1;39761 -1;40\
    181 -1;40805 -1;44263 -1;44550 -1;44666 -1;44745 -1;39622 -1;41759 -1;45362 -1;45591 -1;42394 \
    -1;43032 -1;46283 -1;46346 -1;46487 -1;46547 -1;46723 -1;46823 -1;46924 -1;47012 -1;47086 -1;4\
    7148 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14231 B16320.66;26934 B16320.1;29618 B16320.2;31887 B16320.71;34351 B16320.4;33883 B16320\
      .5;36114 B16320.6;39883 B16320.7;40311 B16320.8;38781 B16320.73;39761 B16320.10;40181 B1\
      6320.11;40805 B16320.12;44263 B16320.13;44550 B16320.14;44666 B16320.15;44745 B16320.16;\
      39622 B16320.17;41759 B16320.18;45362 B16320.72;45591 B16320.20;42394 B16320.21;43032 B1\
      6320.22;46283 B16320.23;46346 B16320.24;46487 B16320.74;46547 B16320.63;46723 B16320.27;\
      46823 B16320.64;46924 B16320.29;47012 B16320.30;47086 B16320.31;47148 B16320.32"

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
noncomputable def row3 : WeightedRow := ⟨mkRat (-352577) 67108864, degreeTerms% "14228 1;14231 -\
    1;26934 -1;29618 -1;31887 -1;34351 -1;33883 -1;36114 -1;39883 -1;40311 -1;38781 -1;39761 -1;40\
    181 -1;40805 -1;44263 -1;44550 -1;44666 -1;44745 -1;39622 -1;41759 -1;45362 -1;45591 -1;42394 \
    -1;43032 -1;46283 -1;46346 -1;46487 -1;46547 -1;46723 -1;46823 -1;46924 -1;47012 -1;47086 -1;4\
    7148 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14228 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-562011) 67108864, degreeTerms% "14228 1;14230 -\
    1;30819 -1;31615 -1;31982 -1;34568 -1;38781 -2;39761 -2;40181 -2;40805 -2;44263 -1;44550 -1;44\
    666 -1;44745 -1;44375 -1;45705 -1;45852 -1;46008 -1;46487 -2;46547 -2;46723 -2;46823 -2;46924 \
    -1;47012 -1;47086 -1;47148 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14230 B16320.0;30819 B16320.49;31615 B16320.67;31982 B16320.51;34568 B16320.52;38781 B163\
      20.73;39761 B16320.10;40181 B16320.11;40805 B16320.12;38781 B16320.79;39761 B16320.38;40\
      181 B16320.39;40805 B16320.40;44263 B16320.13;44550 B16320.14;44666 B16320.15;44745 B163\
      20.16;44375 B16320.53;45705 B16320.68;45852 B16320.55;46008 B16320.56;46487 B16320.74;46\
      547 B16320.63;46723 B16320.27;46823 B16320.64;46487 B16320.80;46547 B16320.46;46723 B163\
      20.47;46823 B16320.48;46924 B16320.29;47012 B16320.30;47086 B16320.31;47148 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14228 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-31273) 8388608, degreeTerms% "14228 1;1422\
    9 -1;37879 -1;38668 -1;44013 -1;45028 -1;39622 -2;41759 -2;45362 -2;45591 -2;42394 -1;4303\
    2 -1;46283 -1;46346 -1;44375 -1;45705 -1;45852 -1;46008 -1;46487 -2;46547 -2;46723 -2;4682\
    3 -2;46924 -1;47012 -1;47086 -1;47148 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14229 B16320.0;37879 B16320.57;38668 B16320.58;44013 B16320.59;45028 B16320.60;39622 B163\
      20.17;41759 B16320.18;45362 B16320.72;45591 B16320.20;39622 B16320.41;41759 B16320.42;45\
      362 B16320.88;45591 B16320.44;42394 B16320.21;43032 B16320.22;46283 B16320.23;46346 B163\
      20.24;44375 B16320.53;45705 B16320.68;45852 B16320.55;46008 B16320.56;46487 B16320.74;46\
      547 B16320.63;46723 B16320.27;46823 B16320.64;46487 B16320.80;46547 B16320.46;46723 B163\
      20.47;46823 B16320.48;46924 B16320.29;47012 B16320.30;47086 B16320.31;47148 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14234 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1113681) 67108864, degreeTerms% "14234 1;14\
    240 -1;23150 -1;24083 -1;29619 -1;34352 -1;29623 -1;34354 -1;36116 -1;40313 -1;31611 -1;34\
    566 -1;39760 -1;40804 -1;39763 -1;40806 -1;44551 -1;44746 -1;38670 -1;45029 -1;41762 -1;45\
    594 -1;41764 -1;45596 -1;43034 -1;46348 -1;45700 -1;46007 -1;46547 -1;46823 -1;46548 -1;46\
    824 -1;47013 -1;47149 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14240 B16320.0;23150 B16320.61;24083 B16320.62;29619 B16320.2;34352 B16320.4;29623 B16320\
      .34;34354 B16320.36;36116 B16320.6;40313 B16320.8;31611 B16320.67;34566 B16320.52;39760 \
      B16320.10;40804 B16320.12;39763 B16320.38;40806 B16320.40;44551 B16320.14;44746 B16320.1\
      6;38670 B16320.58;45029 B16320.60;41762 B16320.18;45594 B16320.20;41764 B16320.42;45596 \
      B16320.44;43034 B16320.22;46348 B16320.24;45700 B16320.68;46007 B16320.56;46547 B16320.2\
      6;46823 B16320.28;46548 B16320.69;46824 B16320.70;47013 B16320.30;47149 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14234 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1096343) 67108864, degreeTerms% "14234 1;14\
    239 -1;23416 -1;24083 -1;31892 -1;34352 -1;31896 -1;34354 -1;39885 -1;40313 -1;31980 -1;34\
    566 -1;40180 -1;40804 -1;40183 -1;40806 -1;44668 -1;44746 -1;44014 -1;45029 -1;45383 -1;45\
    594 -1;45385 -1;45596 -1;46286 -1;46348 -1;45851 -1;46007 -1;46722 -1;46823 -1;46724 -1;46\
    824 -1;47087 -1;47149 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14239 B16320.0;23416 B16320.65;24083 B16320.62;31892 B16320.71;34352 B16320.4;31896 B16320.35;\
    34354 B16320.36;39885 B16320.7;40313 B16320.8;31980 B16320.51;34566 B16320.52;40180 B16320.11;\
    40804 B16320.12;40183 B16320.39;40806 B16320.40;44668 B16320.15;44746 B16320.16;44014 B16320.5\
    9;45029 B16320.60;45383 B16320.19;45594 B16320.20;45385 B16320.43;45596 B16320.44;46286 B16320\
    .23;46348 B16320.24;45851 B16320.55;46007 B16320.56;46722 B16320.27;46823 B16320.28;46724 B163\
    20.47;46824 B16320.70;47087 B16320.31;47149 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14234 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-979497) 67108864, degreeTerms% "14234 1;14238 -\
    1;26943 -1;29619 -1;31892 -1;34352 -1;33913 -1;36116 -1;39885 -1;40313 -1;38757 -1;39760 -1;40\
    180 -1;40804 -1;44264 -1;44551 -1;44668 -1;44746 -1;39643 -1;41762 -1;45383 -1;45594 -1;42434 \
    -1;43034 -1;46286 -1;46348 -1;46459 -1;46547 -1;46722 -1;46823 -1;46925 -1;47013 -1;47087 -1;4\
    7149 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14238 B16320.0;26943 B16320.1;29619 B16320.2;31892 B16320.71;34352 B16320.4;33913 B16320.5;361\
    16 B16320.6;39885 B16320.7;40313 B16320.8;38757 B16320.73;39760 B16320.10;40180 B16320.11;4080\
    4 B16320.12;44264 B16320.13;44551 B16320.14;44668 B16320.15;44746 B16320.16;39643 B16320.17;41\
    762 B16320.18;45383 B16320.19;45594 B16320.20;42434 B16320.21;43034 B16320.22;46286 B16320.23;\
    46348 B16320.24;46459 B16320.74;46547 B16320.26;46722 B16320.27;46823 B16320.28;46925 B16320.2\
    9;47013 B16320.30;47087 B16320.31;47149 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14234 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-689149) 67108864, degreeTerms% "14234 1;14237 -\
    1;26976 -1;29623 -1;31896 -1;34354 -1;33913 -1;36116 -1;39885 -1;40313 -1;38788 -1;39763 -1;40\
    183 -1;40806 -1;44264 -1;44551 -1;44668 -1;44746 -1;39667 -1;41764 -1;45385 -1;45596 -1;42434 \
    -1;43034 -1;46286 -1;46348 -1;46498 -1;46548 -1;46724 -1;46824 -1;46925 -1;47013 -1;47087 -1;4\
    7149 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14237 B16320.0;26976 B16320.33;29623 B16320.34;31896 B16320.35;34354 B16320.36;33913 B163\
      20.5;36116 B16320.6;39885 B16320.7;40313 B16320.8;38788 B16320.37;39763 B16320.38;40183 \
      B16320.39;40806 B16320.40;44264 B16320.13;44551 B16320.14;44668 B16320.15;44746 B16320.1\
      6;39667 B16320.41;41764 B16320.42;45385 B16320.43;45596 B16320.44;42434 B16320.21;43034 \
      B16320.22;46286 B16320.23;46348 B16320.24;46498 B16320.45;46548 B16320.69;46724 B16320.4\
      7;46824 B16320.70;46925 B16320.29;47013 B16320.30;47087 B16320.31;47149 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14234 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-378691) 67108864, degreeTerms% "14234 1;14\
    236 -1;30791 -1;31611 -1;31980 -1;34566 -1;38757 -1;39760 -1;40180 -1;40804 -1;38788 -1;39\
    763 -1;40183 -1;40806 -1;44264 -1;44551 -1;44668 -1;44746 -1;44352 -1;45700 -1;45851 -1;46\
    007 -1;46459 -1;46547 -1;46722 -1;46823 -1;46498 -1;46548 -1;46724 -1;46824 -1;46925 -1;47\
    013 -1;47087 -1;47149 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14236 B16320.0;30791 B16320.49;31611 B16320.67;31980 B16320.51;34566 B16320.52;38757 B163\
      20.73;39760 B16320.10;40180 B16320.11;40804 B16320.12;38788 B16320.37;39763 B16320.38;40\
      183 B16320.39;40806 B16320.40;44264 B16320.13;44551 B16320.14;44668 B16320.15;44746 B163\
      20.16;44352 B16320.53;45700 B16320.68;45851 B16320.55;46007 B16320.56;46459 B16320.74;46\
      547 B16320.26;46722 B16320.27;46823 B16320.28;46498 B16320.45;46548 B16320.69;46724 B163\
      20.47;46824 B16320.70;46925 B16320.29;47013 B16320.30;47087 B16320.31;47149 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14234 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-853339) 67108864, degreeTerms% "14234 1;14\
    235 -1;37881 -1;38670 -1;44014 -1;45029 -1;39643 -1;41762 -1;45383 -1;45594 -1;39667 -1;41\
    764 -1;45385 -1;45596 -1;42434 -1;43034 -1;46286 -1;46348 -1;44352 -1;45700 -1;45851 -1;46\
    007 -1;46459 -1;46547 -1;46722 -1;46823 -1;46498 -1;46548 -1;46724 -1;46824 -1;46925 -1;47\
    013 -1;47087 -1;47149 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14235 B16320.0;37881 B16320.57;38670 B16320.58;44014 B16320.59;45029 B16320.60;39643 B163\
      20.17;41762 B16320.18;45383 B16320.19;45594 B16320.20;39667 B16320.41;41764 B16320.42;45\
      385 B16320.43;45596 B16320.44;42434 B16320.21;43034 B16320.22;46286 B16320.23;46348 B163\
      20.24;44352 B16320.53;45700 B16320.68;45851 B16320.55;46007 B16320.56;46459 B16320.74;46\
      547 B16320.26;46722 B16320.27;46823 B16320.28;46498 B16320.45;46548 B16320.69;46724 B163\
      20.47;46824 B16320.70;46925 B16320.29;47013 B16320.30;47087 B16320.31;47149 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-432595) 16777216, degreeTerms% "14241 1;14\
    247 -1;23156 -1;24084 -1;29632 -1;34355 -1;29654 -1;34363 -1;36129 -1;40314 -1;31616 -1;34\
    569 -1;39765 -1;40807 -1;39773 -1;40813 -1;44553 -1;44747 -1;38716 -1;45052 -1;41805 -1;45\
    609 -1;41823 -1;45613 -1;43054 -1;46356 -1;45713 -1;46016 -1;46549 -1;46831 -1;46558 -1;46\
    840 -1;47035 -1;47150 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14247 B16320.0;23156 B16320.61;24084 B16320.62;29632 B16320.2;34355 B16320.4;29654 B16320\
      .34;34363 B16320.36;36129 B16320.6;40314 B16320.8;31616 B16320.50;34569 B16320.52;39765 \
      B16320.10;40807 B16320.12;39773 B16320.38;40813 B16320.40;44553 B16320.14;44747 B16320.1\
      6;38716 B16320.58;45052 B16320.60;41805 B16320.18;45609 B16320.83;41823 B16320.42;45613 \
      B16320.84;43054 B16320.22;46356 B16320.24;45713 B16320.54;46016 B16320.56;46549 B16320.2\
      6;46831 B16320.28;46558 B16320.69;46840 B16320.70;47035 B16320.30;47150 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-343339) 16777216, degreeTerms% "14241 1;14\
    246 -1;23379 -1;24084 -1;31847 -1;34355 -1;31860 -1;34363 -1;39861 -1;40314 -1;31939 -1;34\
    569 -1;40109 -1;40807 -1;40122 -1;40813 -1;44642 -1;44747 -1;43991 -1;45052 -1;45369 -1;45\
    609 -1;45396 -1;45613 -1;46305 -1;46356 -1;45860 -1;46016 -1;46735 -1;46831 -1;46744 -1;46\
    840 -1;47088 -1;47150 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14246 B16320.0;23379 B16320.65;24084 B16320.62;31847 B16320.71;34355 B16320.4;31860 B1632\
      0.35;34363 B16320.36;39861 B16320.86;40314 B16320.8;31939 B16320.51;34569 B16320.52;4010\
      9 B16320.11;40807 B16320.12;40122 B16320.39;40813 B16320.40;44642 B16320.87;44747 B16320\
      .16;43991 B16320.59;45052 B16320.60;45369 B16320.72;45609 B16320.83;45396 B16320.43;4561\
      3 B16320.84;46305 B16320.23;46356 B16320.24;45860 B16320.55;46016 B16320.56;46735 B16320\
      .27;46831 B16320.28;46744 B16320.47;46840 B16320.70;47088 B16320.31;47150 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1382227) 67108864, degreeTerms% "14241 1;1\
    4245 -1;26917 -1;29632 -1;31847 -1;34355 -1;33898 -1;36129 -1;39861 -1;40314 -1;38766 -1;3\
    9765 -1;40109 -1;40807 -1;44267 -1;44553 -1;44642 -1;44747 -1;39630 -1;41805 -1;45369 -1;4\
    5609 -1;42412 -1;43054 -1;46305 -1;46356 -1;46472 -1;46549 -1;46735 -1;46831 -1;46947 -1;4\
    7035 -1;47088 -1;47150 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14245 B16320.0;26917 B16320.1;29632 B16320.2;31847 B16320.71;34355 B16320.4;33898 B16320.\
      5;36129 B16320.6;39861 B16320.86;40314 B16320.8;38766 B16320.73;39765 B16320.10;40109 B1\
      6320.11;40807 B16320.12;44267 B16320.13;44553 B16320.14;44642 B16320.87;44747 B16320.16;\
      39630 B16320.17;41805 B16320.18;45369 B16320.72;45609 B16320.83;42412 B16320.21;43054 B1\
      6320.22;46305 B16320.23;46356 B16320.24;46472 B16320.74;46549 B16320.26;46735 B16320.27;\
      46831 B16320.28;46947 B16320.29;47035 B16320.30;47088 B16320.31;47150 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1133239) 67108864, degreeTerms% "14241 1;1\
    4244 -1;26977 -1;29654 -1;31860 -1;34363 -1;33898 -1;36129 -1;39861 -1;40314 -1;38790 -1;3\
    9773 -1;40122 -1;40813 -1;44267 -1;44553 -1;44642 -1;44747 -1;39693 -1;41823 -1;45396 -1;4\
    5613 -1;42412 -1;43054 -1;46305 -1;46356 -1;46499 -1;46558 -1;46744 -1;46840 -1;46947 -1;4\
    7035 -1;47088 -1;47150 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14244 B16320.0;26977 B16320.33;29654 B16320.34;31860 B16320.35;34363 B16320.36;33898 B16320.5;\
    36129 B16320.6;39861 B16320.86;40314 B16320.8;38790 B16320.37;39773 B16320.38;40122 B16320.39;\
    40813 B16320.40;44267 B16320.13;44553 B16320.14;44642 B16320.87;44747 B16320.16;39693 B16320.4\
    1;41823 B16320.42;45396 B16320.43;45613 B16320.84;42412 B16320.21;43054 B16320.22;46305 B16320\
    .23;46356 B16320.24;46499 B16320.45;46558 B16320.69;46744 B16320.47;46840 B16320.70;46947 B163\
    20.29;47035 B16320.30;47088 B16320.31;47150 B16320.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16432
end
end

/- ENReplay.Batches.Degree.B0257 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16448


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1072445) 67108864, degreeTerms% "14241 1;14\
    243 -1;30820 -1;31616 -1;31939 -1;34569 -1;38766 -1;39765 -1;40109 -1;40807 -1;38790 -1;39\
    773 -1;40122 -1;40813 -1;44267 -1;44553 -1;44642 -1;44747 -1;44396 -1;45713 -1;45860 -1;46\
    016 -1;46472 -1;46549 -1;46735 -1;46831 -1;46499 -1;46558 -1;46744 -1;46840 -1;46947 -1;47\
    035 -1;47088 -1;47150 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14243 B16320.0;30820 B16320.49;31616 B16320.50;31939 B16320.51;34569 B16320.52;38766 B163\
      20.73;39765 B16320.10;40109 B16320.11;40807 B16320.12;38790 B16320.37;39773 B16320.38;40\
      122 B16320.39;40813 B16320.40;44267 B16320.13;44553 B16320.14;44642 B16320.87;44747 B163\
      20.16;44396 B16320.53;45713 B16320.54;45860 B16320.55;46016 B16320.56;46472 B16320.74;46\
      549 B16320.26;46735 B16320.27;46831 B16320.28;46499 B16320.45;46558 B16320.69;46744 B163\
      20.47;46840 B16320.70;46947 B16320.29;47035 B16320.30;47088 B16320.31;47150 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1330645) 67108864, degreeTerms% "14241 1;14\
    242 -1;37918 -1;38716 -1;43991 -1;45052 -1;39630 -1;41805 -1;45369 -1;45609 -1;39693 -1;41\
    823 -1;45396 -1;45613 -1;42412 -1;43054 -1;46305 -1;46356 -1;44396 -1;45713 -1;45860 -1;46\
    016 -1;46472 -1;46549 -1;46735 -1;46831 -1;46499 -1;46558 -1;46744 -1;46840 -1;46947 -1;47\
    035 -1;47088 -1;47150 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14242 B16320.0;37918 B16320.57;38716 B16320.58;43991 B16320.59;45052 B16320.60;39630 B163\
      20.17;41805 B16320.18;45369 B16320.72;45609 B16320.83;39693 B16320.41;41823 B16320.42;45\
      396 B16320.43;45613 B16320.84;42412 B16320.21;43054 B16320.22;46305 B16320.23;46356 B163\
      20.24;44396 B16320.53;45713 B16320.54;45860 B16320.55;46016 B16320.56;46472 B16320.74;46\
      549 B16320.26;46735 B16320.27;46831 B16320.28;46499 B16320.45;46558 B16320.69;46744 B163\
      20.47;46840 B16320.70;46947 B16320.29;47035 B16320.30;47088 B16320.31;47150 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1947467) 67108864, degreeTerms% "14248 1;14253 \
    -1;23157 -1;24085 -1;29636 -2;34356 -2;36131 -1;40315 -1;31617 -1;34570 -1;39766 -2;40808 -2;4\
    4554 -1;44748 -1;38718 -1;45053 -1;41808 -2;45610 -2;43057 -1;46357 -1;45714 -1;46017 -1;4655\
    0 -2;46832 -2;47036 -1;47151 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14253 B16320.0;23157 B16320.61;24085 B16320.62;29636 B16320.2;34356 B16320.4;29636 B16320\
      .34;34356 B16320.36;36131 B16320.6;40315 B16320.8;31617 B16320.50;34570 B16320.52;39766 \
      B16320.10;40808 B16320.12;39766 B16320.38;40808 B16320.40;44554 B16320.14;44748 B16320.1\
      6;38718 B16320.58;45053 B16320.60;41808 B16320.18;45610 B16320.83;41808 B16320.42;45610 \
      B16320.84;43057 B16320.22;46357 B16320.85;45714 B16320.54;46017 B16320.56;46550 B16320.2\
      6;46832 B16320.28;46550 B16320.69;46832 B16320.70;47036 B16320.30;47151 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-678289) 33554432, degreeTerms% "14248 1;14252 -\
    1;23380 -1;24085 -1;31849 -2;34356 -2;39862 -1;40315 -1;31940 -1;34570 -1;40110 -2;40808 -2;44\
    643 -1;44748 -1;43992 -1;45053 -1;45375 -2;45610 -2;46308 -1;46357 -1;45861 -1;46017 -1;46736 \
    -2;46832 -2;47089 -1;47151 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14252 B16320.0;23380 B16320.65;24085 B16320.62;31849 B16320.71;34356 B16320.4;31849 B1632\
      0.76;34356 B16320.36;39862 B16320.86;40315 B16320.8;31940 B16320.51;34570 B16320.52;4011\
      0 B16320.11;40808 B16320.12;40110 B16320.39;40808 B16320.40;44643 B16320.87;44748 B16320\
      .16;43992 B16320.59;45053 B16320.60;45375 B16320.72;45610 B16320.83;45375 B16320.88;4561\
      0 B16320.84;46308 B16320.23;46357 B16320.85;45861 B16320.55;46017 B16320.56;46736 B16320\
      .27;46832 B16320.28;46736 B16320.47;46832 B16320.70;47089 B16320.31;47151 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-873807) 33554432, degreeTerms% "14248 1;14251 -\
    1;26925 -1;29636 -1;31849 -1;34356 -1;33901 -1;36131 -1;39862 -1;40315 -1;38774 -1;39766 -1;40\
    110 -1;40808 -1;44268 -1;44554 -1;44643 -1;44748 -1;39639 -1;41808 -1;45375 -1;45610 -1;42415 \
    -1;43057 -1;46308 -1;46357 -1;46482 -1;46550 -1;46736 -1;46832 -1;46948 -1;47036 -1;47089 -1;4\
    7151 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14251 B16320.66;26925 B16320.1;29636 B16320.2;31849 B16320.71;34356 B16320.4;33901 B16320.5;36\
    131 B16320.6;39862 B16320.86;40315 B16320.8;38774 B16320.73;39766 B16320.10;40110 B16320.11;40\
    808 B16320.12;44268 B16320.13;44554 B16320.14;44643 B16320.87;44748 B16320.16;39639 B16320.17;\
    41808 B16320.18;45375 B16320.72;45610 B16320.83;42415 B16320.21;43057 B16320.22;46308 B16320.2\
    3;46357 B16320.85;46482 B16320.74;46550 B16320.26;46736 B16320.27;46832 B16320.28;46948 B16320\
    .29;47036 B16320.30;47089 B16320.31;47151 B16320.32"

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
noncomputable def row5 : WeightedRow := ⟨mkRat (-873807) 33554432, degreeTerms% "14248 1;14251 -\
    1;26925 -1;29636 -1;31849 -1;34356 -1;33901 -1;36131 -1;39862 -1;40315 -1;38774 -1;39766 -1;40\
    110 -1;40808 -1;44268 -1;44554 -1;44643 -1;44748 -1;39639 -1;41808 -1;45375 -1;45610 -1;42415 \
    -1;43057 -1;46308 -1;46357 -1;46482 -1;46550 -1;46736 -1;46832 -1;46948 -1;47036 -1;47089 -1;4\
    7151 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-6375) 262144, degreeTerms% "14248 1;14250 -1;30\
    821 -1;31617 -1;31940 -1;34570 -1;38774 -2;39766 -2;40110 -2;40808 -2;44268 -1;44554 -1;44643 \
    -1;44748 -1;44397 -1;45714 -1;45861 -1;46017 -1;46482 -2;46550 -2;46736 -2;46832 -2;46948 -1;4\
    7036 -1;47089 -1;47151 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14250 B16320.0;30821 B16320.49;31617 B16320.50;31940 B16320.51;34570 B16320.52;38774 B163\
      20.73;39766 B16320.10;40110 B16320.11;40808 B16320.12;38774 B16320.79;39766 B16320.38;40\
      110 B16320.39;40808 B16320.40;44268 B16320.13;44554 B16320.14;44643 B16320.87;44748 B163\
      20.16;44397 B16320.53;45714 B16320.54;45861 B16320.55;46017 B16320.56;46482 B16320.74;46\
      550 B16320.26;46736 B16320.27;46832 B16320.28;46482 B16320.80;46550 B16320.69;46736 B163\
      20.47;46832 B16320.70;46948 B16320.29;47036 B16320.30;47089 B16320.31;47151 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1494107) 67108864, degreeTerms% "14248 1;14249 \
    -1;37920 -1;38718 -1;43992 -1;45053 -1;39639 -2;41808 -2;45375 -2;45610 -2;42415 -1;43057 -1;4\
    6308 -1;46357 -1;44397 -1;45714 -1;45861 -1;46017 -1;46482 -2;46550 -2;46736 -2;46832 -2;4694\
    8 -1;47036 -1;47089 -1;47151 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14249 B16320.0;37920 B16320.57;38718 B16320.58;43992 B16320.59;45053 B16320.60;39639 B163\
      20.17;41808 B16320.18;45375 B16320.72;45610 B16320.83;39639 B16320.41;41808 B16320.42;45\
      375 B16320.88;45610 B16320.84;42415 B16320.21;43057 B16320.22;46308 B16320.23;46357 B163\
      20.85;44397 B16320.53;45714 B16320.54;45861 B16320.55;46017 B16320.56;46482 B16320.74;46\
      550 B16320.26;46736 B16320.27;46832 B16320.28;46482 B16320.80;46550 B16320.69;46736 B163\
      20.47;46832 B16320.70;46948 B16320.29;47036 B16320.30;47089 B16320.31;47151 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-511575) 33554432, degreeTerms% "14254 1;14260 -\
    1;23158 -1;24086 -1;29637 -1;34358 -1;29655 -1;34365 -1;36133 -1;40317 -1;31618 -1;34572 -1;39\
    767 -1;40809 -1;39774 -1;40815 -1;44555 -1;44749 -1;38707 -1;45047 -1;41810 -1;45611 -1;41825 \
    -1;45614 -1;43060 -1;46358 -1;45715 -1;46018 -1;46551 -1;46833 -1;46559 -1;46841 -1;47037 -1;4\
    7152 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14260 B16320.0;23158 B16320.61;24086 B16320.62;29637 B16320.2;34358 B16320.4;29655 B16320\
      .34;34365 B16320.36;36133 B16320.6;40317 B16320.8;31618 B16320.50;34572 B16320.52;39767 \
      B16320.10;40809 B16320.12;39774 B16320.38;40815 B16320.40;44555 B16320.14;44749 B16320.1\
      6;38707 B16320.58;45047 B16320.60;41810 B16320.18;45611 B16320.83;41825 B16320.42;45614 \
      B16320.84;43060 B16320.22;46358 B16320.85;45715 B16320.54;46018 B16320.56;46551 B16320.2\
      6;46833 B16320.28;46559 B16320.69;46841 B16320.70;47037 B16320.30;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-779041) 67108864, degreeTerms% "14254 1;14259 -\
    1;23381 -1;24086 -1;31850 -1;34358 -1;31861 -1;34365 -1;39864 -1;40317 -1;31942 -1;34572 -1;40\
    112 -1;40809 -1;40124 -1;40815 -1;44645 -1;44749 -1;43974 -1;45047 -1;45377 -1;45611 -1;45398 \
    -1;45614 -1;46312 -1;46358 -1;45862 -1;46018 -1;46737 -1;46833 -1;46745 -1;46841 -1;47090 -1;4\
    7152 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14259 B16320.0;23381 B16320.65;24086 B16320.62;31850 B16320.71;34358 B16320.4;31861 B1632\
      0.76;34365 B16320.36;39864 B16320.86;40317 B16320.8;31942 B16320.51;34572 B16320.52;4011\
      2 B16320.11;40809 B16320.12;40124 B16320.39;40815 B16320.40;44645 B16320.87;44749 B16320\
      .16;43974 B16320.59;45047 B16320.60;45377 B16320.72;45611 B16320.83;45398 B16320.88;4561\
      4 B16320.84;46312 B16320.23;46358 B16320.85;45862 B16320.55;46018 B16320.56;46737 B16320\
      .27;46833 B16320.28;46745 B16320.47;46841 B16320.70;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-367979) 33554432, degreeTerms% "14254 1;14\
    258 -1;26926 -1;29637 -1;31850 -1;34358 -1;33907 -1;36133 -1;39864 -1;40317 -1;38775 -1;39\
    767 -1;40112 -1;40809 -1;44269 -1;44555 -1;44645 -1;44749 -1;39634 -1;41810 -1;45377 -1;45\
    611 -1;42421 -1;43060 -1;46312 -1;46358 -1;46479 -1;46551 -1;46737 -1;46833 -1;46949 -1;47\
    037 -1;47090 -1;47152 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14258 B16320.0;26926 B16320.1;29637 B16320.2;31850 B16320.71;34358 B16320.4;33907 B16320.\
      5;36133 B16320.6;39864 B16320.86;40317 B16320.8;38775 B16320.73;39767 B16320.10;40112 B1\
      6320.11;40809 B16320.12;44269 B16320.13;44555 B16320.14;44645 B16320.87;44749 B16320.16;\
      39634 B16320.17;41810 B16320.18;45377 B16320.72;45611 B16320.83;42421 B16320.21;43060 B1\
      6320.22;46312 B16320.23;46358 B16320.85;46479 B16320.74;46551 B16320.26;46737 B16320.27;\
      46833 B16320.28;46949 B16320.29;47037 B16320.30;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-276045) 33554432, degreeTerms% "14254 1;14\
    257 -1;26978 -1;29655 -1;31861 -1;34365 -1;33907 -1;36133 -1;39864 -1;40317 -1;38791 -1;39\
    774 -1;40124 -1;40815 -1;44269 -1;44555 -1;44645 -1;44749 -1;39673 -1;41825 -1;45398 -1;45\
    614 -1;42421 -1;43060 -1;46312 -1;46358 -1;46500 -1;46559 -1;46745 -1;46841 -1;46949 -1;47\
    037 -1;47090 -1;47152 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14257 B16320.0;26978 B16320.33;29655 B16320.34;31861 B16320.76;34365 B16320.36;33907 B16320.5;\
    36133 B16320.6;39864 B16320.86;40317 B16320.8;38791 B16320.37;39774 B16320.38;40124 B16320.39;\
    40815 B16320.40;44269 B16320.13;44555 B16320.14;44645 B16320.87;44749 B16320.16;39673 B16320.4\
    1;41825 B16320.42;45398 B16320.88;45614 B16320.84;42421 B16320.21;43060 B16320.22;46312 B16320\
    .23;46358 B16320.85;46500 B16320.45;46559 B16320.69;46745 B16320.47;46841 B16320.70;46949 B163\
    20.29;47037 B16320.30;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1050655) 67108864, degreeTerms% "14254 1;1\
    4256 -1;30822 -1;31618 -1;31942 -1;34572 -1;38775 -1;39767 -1;40112 -1;40809 -1;38791 -1;3\
    9774 -1;40124 -1;40815 -1;44269 -1;44555 -1;44645 -1;44749 -1;44380 -1;45715 -1;45862 -1;4\
    6018 -1;46479 -1;46551 -1;46737 -1;46833 -1;46500 -1;46559 -1;46745 -1;46841 -1;46949 -1;4\
    7037 -1;47090 -1;47152 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14256 B16320.0;30822 B16320.49;31618 B16320.50;31942 B16320.51;34572 B16320.52;38775 B163\
      20.73;39767 B16320.10;40112 B16320.11;40809 B16320.12;38791 B16320.37;39774 B16320.38;40\
      124 B16320.39;40815 B16320.40;44269 B16320.13;44555 B16320.14;44645 B16320.87;44749 B163\
      20.16;44380 B16320.53;45715 B16320.54;45862 B16320.55;46018 B16320.56;46479 B16320.74;46\
      551 B16320.26;46737 B16320.27;46833 B16320.28;46500 B16320.45;46559 B16320.69;46745 B163\
      20.47;46841 B16320.70;46949 B16320.29;47037 B16320.30;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-115155) 8388608, degreeTerms% "14254 1;14255 -\
    1;37888 -1;38707 -1;43974 -1;45047 -1;39634 -1;41810 -1;45377 -1;45611 -1;39673 -1;41825 -1;45\
    398 -1;45614 -1;42421 -1;43060 -1;46312 -1;46358 -1;44380 -1;45715 -1;45862 -1;46018 -1;46479 \
    -1;46551 -1;46737 -1;46833 -1;46500 -1;46559 -1;46745 -1;46841 -1;46949 -1;47037 -1;47090 -1;4\
    7152 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14255 B16320.0;37888 B16320.57;38707 B16320.58;43974 B16320.59;45047 B16320.60;39634 B163\
      20.17;41810 B16320.18;45377 B16320.72;45611 B16320.83;39673 B16320.41;41825 B16320.42;45\
      398 B16320.88;45614 B16320.84;42421 B16320.21;43060 B16320.22;46312 B16320.23;46358 B163\
      20.85;44380 B16320.53;45715 B16320.54;45862 B16320.55;46018 B16320.56;46479 B16320.74;46\
      551 B16320.26;46737 B16320.27;46833 B16320.28;46500 B16320.45;46559 B16320.69;46745 B163\
      20.47;46841 B16320.70;46949 B16320.29;47037 B16320.30;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1418589) 67108864, degreeTerms% "14261 1;1\
    4267 -1;23159 -1;24087 -1;29633 -1;34359 -1;29642 -1;34366 -1;36126 -1;40318 -1;31622 -1;3\
    4576 -1;39769 -1;40811 -1;39776 -1;40817 -1;44556 -1;44750 -1;38714 -1;45055 -1;41798 -1;4\
    5601 -1;41801 -1;45604 -1;43051 -1;46352 -1;45720 -1;46023 -1;46556 -1;46838 -1;46563 -1;4\
    6845 -1;47038 -1;47153 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14267 B16320.0;23159 B16320.61;24087 B16320.62;29633 B16320.2;34359 B16320.4;29642 B16320\
      .34;34366 B16320.36;36126 B16320.6;40318 B16320.8;31622 B16320.50;34576 B16320.52;39769 \
      B16320.10;40811 B16320.12;39776 B16320.38;40817 B16320.40;44556 B16320.14;44750 B16320.1\
      6;38714 B16320.58;45055 B16320.60;41798 B16320.18;45601 B16320.20;41801 B16320.42;45604 \
      B16320.44;43051 B16320.22;46352 B16320.24;45720 B16320.54;46023 B16320.56;46556 B16320.2\
      6;46838 B16320.28;46563 B16320.69;46845 B16320.70;47038 B16320.30;47153 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1347563) 67108864, degreeTerms% "14261 1;1\
    4266 -1;23387 -1;24087 -1;31853 -1;34359 -1;31863 -1;34366 -1;39869 -1;40318 -1;31950 -1;3\
    4576 -1;40118 -1;40811 -1;40130 -1;40817 -1;44650 -1;44750 -1;43999 -1;45055 -1;45357 -1;4\
    5601 -1;45364 -1;45604 -1;46299 -1;46352 -1;45867 -1;46023 -1;46742 -1;46838 -1;46750 -1;4\
    6845 -1;47091 -1;47153 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14266 B16320.0;23387 B16320.65;24087 B16320.62;31853 B16320.71;34359 B16320.4;31863 B1632\
      0.76;34366 B16320.36;39869 B16320.86;40318 B16320.8;31950 B16320.51;34576 B16320.52;4011\
      8 B16320.11;40811 B16320.12;40130 B16320.39;40817 B16320.40;44650 B16320.87;44750 B16320\
      .16;43999 B16320.59;45055 B16320.60;45357 B16320.72;45601 B16320.20;45364 B16320.88;4560\
      4 B16320.44;46299 B16320.23;46352 B16320.24;45867 B16320.55;46023 B16320.56;46742 B16320\
      .27;46838 B16320.28;46750 B16320.47;46845 B16320.70;47091 B16320.31;47153 B16320.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16464


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-790491) 33554432, degreeTerms% "14261 1;14265 -\
    1;26918 -1;29633 -1;31853 -1;34359 -1;33879 -1;36126 -1;39869 -1;40318 -1;38767 -1;39769 -1;40\
    118 -1;40811 -1;44270 -1;44556 -1;44650 -1;44750 -1;39619 -1;41798 -1;45357 -1;45601 -1;42391 \
    -1;43051 -1;46299 -1;46352 -1;46473 -1;46556 -1;46742 -1;46838 -1;46950 -1;47038 -1;47091 -1;4\
    7153 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14265 B16320.0;26918 B16320.1;29633 B16320.2;31853 B16320.71;34359 B16320.4;33879 B16320.\
      5;36126 B16320.6;39869 B16320.86;40318 B16320.8;38767 B16320.73;39769 B16320.10;40118 B1\
      6320.11;40811 B16320.12;44270 B16320.13;44556 B16320.14;44650 B16320.87;44750 B16320.16;\
      39619 B16320.17;41798 B16320.18;45357 B16320.72;45601 B16320.20;42391 B16320.21;43051 B1\
      6320.22;46299 B16320.23;46352 B16320.24;46473 B16320.74;46556 B16320.26;46742 B16320.27;\
      46838 B16320.28;46950 B16320.29;47038 B16320.30;47091 B16320.31;47153 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1316161) 67108864, degreeTerms% "14261 1;14\
    264 -1;26935 -1;29642 -1;31863 -1;34366 -1;33879 -1;36126 -1;39869 -1;40318 -1;38782 -1;39\
    776 -1;40130 -1;40817 -1;44270 -1;44556 -1;44650 -1;44750 -1;39628 -1;41801 -1;45364 -1;45\
    604 -1;42391 -1;43051 -1;46299 -1;46352 -1;46491 -1;46563 -1;46750 -1;46845 -1;46950 -1;47\
    038 -1;47091 -1;47153 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14264 B16320.0;26935 B16320.33;29642 B16320.34;31863 B16320.76;34366 B16320.36;33879 B16320.5;\
    36126 B16320.6;39869 B16320.86;40318 B16320.8;38782 B16320.79;39776 B16320.38;40130 B16320.39;\
    40817 B16320.40;44270 B16320.13;44556 B16320.14;44650 B16320.87;44750 B16320.16;39628 B16320.4\
    1;41801 B16320.42;45364 B16320.88;45604 B16320.44;42391 B16320.21;43051 B16320.22;46299 B16320\
    .23;46352 B16320.24;46491 B16320.80;46563 B16320.69;46750 B16320.47;46845 B16320.70;46950 B163\
    20.29;47038 B16320.30;47091 B16320.31;47153 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1441305) 67108864, degreeTerms% "14261 1;14\
    263 -1;30823 -1;31622 -1;31950 -1;34576 -1;38767 -1;39769 -1;40118 -1;40811 -1;38782 -1;39\
    776 -1;40130 -1;40817 -1;44270 -1;44556 -1;44650 -1;44750 -1;44398 -1;45720 -1;45867 -1;46\
    023 -1;46473 -1;46556 -1;46742 -1;46838 -1;46491 -1;46563 -1;46750 -1;46845 -1;46950 -1;47\
    038 -1;47091 -1;47153 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14263 B16320.0;30823 B16320.49;31622 B16320.50;31950 B16320.51;34576 B16320.52;38767 B163\
      20.73;39769 B16320.10;40118 B16320.11;40811 B16320.12;38782 B16320.79;39776 B16320.38;40\
      130 B16320.39;40817 B16320.40;44270 B16320.13;44556 B16320.14;44650 B16320.87;44750 B163\
      20.16;44398 B16320.53;45720 B16320.54;45867 B16320.55;46023 B16320.56;46473 B16320.74;46\
      556 B16320.26;46742 B16320.27;46838 B16320.28;46491 B16320.80;46563 B16320.69;46750 B163\
      20.47;46845 B16320.70;46950 B16320.29;47038 B16320.30;47091 B16320.31;47153 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1123675) 67108864, degreeTerms% "14261 1;14\
    262 -1;37916 -1;38714 -1;43999 -1;45055 -1;39619 -1;41798 -1;45357 -1;45601 -1;39628 -1;41\
    801 -1;45364 -1;45604 -1;42391 -1;43051 -1;46299 -1;46352 -1;44398 -1;45720 -1;45867 -1;46\
    023 -1;46473 -1;46556 -1;46742 -1;46838 -1;46491 -1;46563 -1;46750 -1;46845 -1;46950 -1;47\
    038 -1;47091 -1;47153 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14262 B16320.0;37916 B16320.57;38714 B16320.58;43999 B16320.59;45055 B16320.60;39619 B163\
      20.17;41798 B16320.18;45357 B16320.72;45601 B16320.20;39628 B16320.41;41801 B16320.42;45\
      364 B16320.88;45604 B16320.44;42391 B16320.21;43051 B16320.22;46299 B16320.23;46352 B163\
      20.24;44398 B16320.53;45720 B16320.54;45867 B16320.55;46023 B16320.56;46473 B16320.74;46\
      556 B16320.26;46742 B16320.27;46838 B16320.28;46491 B16320.80;46563 B16320.69;46750 B163\
      20.47;46845 B16320.70;46950 B16320.29;47038 B16320.30;47091 B16320.31;47153 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-263117) 33554432, degreeTerms% "14268 1;14274 -\
    1;23160 -1;24088 -1;29634 -1;34360 -1;29656 -1;34369 -1;36130 -1;40320 -1;31619 -1;34573 -1;39\
    768 -1;40810 -1;39778 -1;40819 -1;44557 -1;44751 -1;38717 -1;45056 -1;41807 -1;45611 -1;41824 \
    -1;45618 -1;43056 -1;46358 -1;45718 -1;46021 -1;46555 -1;46837 -1;46564 -1;46846 -1;47039 -1;4\
    7154 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14274 B16320.0;23160 B16320.61;24088 B16320.62;29634 B16320.2;34360 B16320.4;29656 B16320\
      .34;34369 B16320.36;36130 B16320.6;40320 B16320.8;31619 B16320.50;34573 B16320.52;39768 \
      B16320.10;40810 B16320.12;39778 B16320.38;40819 B16320.40;44557 B16320.14;44751 B16320.1\
      6;38717 B16320.58;45056 B16320.60;41807 B16320.18;45611 B16320.20;41824 B16320.42;45618 \
      B16320.84;43056 B16320.22;46358 B16320.24;45718 B16320.54;46021 B16320.56;46555 B16320.2\
      6;46837 B16320.28;46564 B16320.69;46846 B16320.70;47039 B16320.30;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-559487) 67108864, degreeTerms% "14268 1;14273 -\
    1;23388 -1;24088 -1;31854 -1;34360 -1;31866 -1;34369 -1;39870 -1;40320 -1;31947 -1;34573 -1;40\
    117 -1;40810 -1;40132 -1;40819 -1;44651 -1;44751 -1;44000 -1;45056 -1;45371 -1;45611 -1;45397 \
    -1;45618 -1;46307 -1;46358 -1;45865 -1;46021 -1;46741 -1;46837 -1;46751 -1;46846 -1;47092 -1;4\
    7154 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14273 B16320.0;23388 B16320.65;24088 B16320.62;31854 B16320.71;34360 B16320.4;31866 B1632\
      0.35;34369 B16320.36;39870 B16320.86;40320 B16320.8;31947 B16320.51;34573 B16320.52;4011\
      7 B16320.11;40810 B16320.12;40132 B16320.39;40819 B16320.40;44651 B16320.87;44751 B16320\
      .16;44000 B16320.59;45056 B16320.60;45371 B16320.72;45611 B16320.20;45397 B16320.43;4561\
      8 B16320.84;46307 B16320.23;46358 B16320.24;45865 B16320.55;46021 B16320.56;46741 B16320\
      .27;46837 B16320.28;46751 B16320.47;46846 B16320.70;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-765343) 67108864, degreeTerms% "14268 1;14272 -\
    1;26919 -1;29634 -1;31854 -1;34360 -1;33899 -1;36130 -1;39870 -1;40320 -1;38749 -1;39768 -1;40\
    117 -1;40810 -1;44271 -1;44557 -1;44651 -1;44751 -1;39631 -1;41807 -1;45371 -1;45611 -1;42414 \
    -1;43056 -1;46307 -1;46358 -1;46453 -1;46555 -1;46741 -1;46837 -1;46951 -1;47039 -1;47092 -1;4\
    7154 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14272 B16320.0;26919 B16320.1;29634 B16320.2;31854 B16320.71;34360 B16320.4;33899 B16320.\
      5;36130 B16320.6;39870 B16320.86;40320 B16320.8;38749 B16320.73;39768 B16320.10;40117 B1\
      6320.11;40810 B16320.12;44271 B16320.13;44557 B16320.14;44651 B16320.87;44751 B16320.16;\
      39631 B16320.17;41807 B16320.18;45371 B16320.72;45611 B16320.20;42414 B16320.21;43056 B1\
      6320.22;46307 B16320.23;46358 B16320.24;46453 B16320.74;46555 B16320.26;46741 B16320.27;\
      46837 B16320.28;46951 B16320.29;47039 B16320.30;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-737503) 67108864, degreeTerms% "14268 1;14271 -\
    1;26979 -1;29656 -1;31866 -1;34369 -1;33899 -1;36130 -1;39870 -1;40320 -1;38792 -1;39778 -1;40\
    132 -1;40819 -1;44271 -1;44557 -1;44651 -1;44751 -1;39694 -1;41824 -1;45397 -1;45618 -1;42414 \
    -1;43056 -1;46307 -1;46358 -1;46503 -1;46564 -1;46751 -1;46846 -1;46951 -1;47039 -1;47092 -1;4\
    7154 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14271 B16320.0;26979 B16320.33;29656 B16320.34;31866 B16320.35;34369 B16320.36;33899 B16320.5;\
    36130 B16320.6;39870 B16320.86;40320 B16320.8;38792 B16320.37;39778 B16320.38;40132 B16320.39;\
    40819 B16320.40;44271 B16320.13;44557 B16320.14;44651 B16320.87;44751 B16320.16;39694 B16320.4\
    1;41824 B16320.42;45397 B16320.43;45618 B16320.84;42414 B16320.21;43056 B16320.22;46307 B16320\
    .23;46358 B16320.24;46503 B16320.45;46564 B16320.69;46751 B16320.47;46846 B16320.70;46951 B163\
    20.29;47039 B16320.30;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-683411) 67108864, degreeTerms% "14268 1;14270 -\
    1;30792 -1;31619 -1;31947 -1;34573 -1;38749 -1;39768 -1;40117 -1;40810 -1;38792 -1;39778 -1;40\
    132 -1;40819 -1;44271 -1;44557 -1;44651 -1;44751 -1;44358 -1;45718 -1;45865 -1;46021 -1;46453 \
    -1;46555 -1;46741 -1;46837 -1;46503 -1;46564 -1;46751 -1;46846 -1;46951 -1;47039 -1;47092 -1;4\
    7154 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14270 B16320.0;30792 B16320.49;31619 B16320.50;31947 B16320.51;34573 B16320.52;38749 B163\
      20.73;39768 B16320.10;40117 B16320.11;40810 B16320.12;38792 B16320.37;39778 B16320.38;40\
      132 B16320.39;40819 B16320.40;44271 B16320.13;44557 B16320.14;44651 B16320.87;44751 B163\
      20.16;44358 B16320.53;45718 B16320.54;45865 B16320.55;46021 B16320.56;46453 B16320.74;46\
      555 B16320.26;46741 B16320.27;46837 B16320.28;46503 B16320.45;46564 B16320.69;46751 B163\
      20.47;46846 B16320.70;46951 B16320.29;47039 B16320.30;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1139617) 67108864, degreeTerms% "14268 1;14\
    269 -1;37919 -1;38717 -1;44000 -1;45056 -1;39631 -1;41807 -1;45371 -1;45611 -1;39694 -1;41\
    824 -1;45397 -1;45618 -1;42414 -1;43056 -1;46307 -1;46358 -1;44358 -1;45718 -1;45865 -1;46\
    021 -1;46453 -1;46555 -1;46741 -1;46837 -1;46503 -1;46564 -1;46751 -1;46846 -1;46951 -1;47\
    039 -1;47092 -1;47154 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14269 B16320.0;37919 B16320.57;38717 B16320.58;44000 B16320.59;45056 B16320.60;39631 B163\
      20.17;41807 B16320.18;45371 B16320.72;45611 B16320.20;39694 B16320.41;41824 B16320.42;45\
      397 B16320.43;45618 B16320.84;42414 B16320.21;43056 B16320.22;46307 B16320.23;46358 B163\
      20.24;44358 B16320.53;45718 B16320.54;45865 B16320.55;46021 B16320.56;46453 B16320.74;46\
      555 B16320.26;46741 B16320.27;46837 B16320.28;46503 B16320.45;46564 B16320.69;46751 B163\
      20.47;46846 B16320.70;46951 B16320.29;47039 B16320.30;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1156313) 67108864, degreeTerms% "14275 1;1\
    4281 -1;23161 -1;24089 -1;29638 -1;34362 -1;29647 -1;34367 -1;36132 -1;40322 -1;31620 -1;3\
    4574 -1;39771 -1;40812 -1;39775 -1;40816 -1;44558 -1;44753 -1;38719 -1;45057 -1;41809 -1;4\
    5612 -1;41819 -1;45617 -1;43059 -1;46360 -1;45719 -1;46022 -1;46557 -1;46839 -1;46562 -1;4\
    6844 -1;47040 -1;47155 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14281 B16320.0;23161 B16320.61;24089 B16320.62;29638 B16320.2;34362 B16320.4;29647 B16320\
      .34;34367 B16320.36;36132 B16320.6;40322 B16320.8;31620 B16320.50;34574 B16320.52;39771 \
      B16320.10;40812 B16320.12;39775 B16320.38;40816 B16320.40;44558 B16320.14;44753 B16320.1\
      6;38719 B16320.58;45057 B16320.60;41809 B16320.18;45612 B16320.20;41819 B16320.42;45617 \
      B16320.84;43059 B16320.22;46360 B16320.24;45719 B16320.54;46022 B16320.56;46557 B16320.2\
      6;46839 B16320.28;46562 B16320.69;46844 B16320.70;47040 B16320.30;47155 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1485811) 67108864, degreeTerms% "14275 1;1\
    4280 -1;23389 -1;24089 -1;31859 -1;34362 -1;31864 -1;34367 -1;39872 -1;40322 -1;31948 -1;3\
    4574 -1;40120 -1;40812 -1;40129 -1;40816 -1;44653 -1;44753 -1;44001 -1;45057 -1;45376 -1;4\
    5612 -1;45391 -1;45617 -1;46310 -1;46360 -1;45866 -1;46022 -1;46743 -1;46839 -1;46749 -1;4\
    6844 -1;47093 -1;47155 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14280 B16320.0;23389 B16320.65;24089 B16320.62;31859 B16320.71;34362 B16320.4;31864 B1632\
      0.76;34367 B16320.36;39872 B16320.86;40322 B16320.8;31948 B16320.51;34574 B16320.52;4012\
      0 B16320.11;40812 B16320.12;40129 B16320.39;40816 B16320.40;44653 B16320.87;44753 B16320\
      .16;44001 B16320.59;45057 B16320.60;45376 B16320.72;45612 B16320.20;45391 B16320.88;4561\
      7 B16320.84;46310 B16320.23;46360 B16320.24;45866 B16320.55;46022 B16320.56;46743 B16320\
      .27;46839 B16320.28;46749 B16320.47;46844 B16320.70;47093 B16320.31;47155 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-209169) 16777216, degreeTerms% "14275 1;14\
    279 -1;26927 -1;29638 -1;31859 -1;34362 -1;33902 -1;36132 -1;39872 -1;40322 -1;38770 -1;39\
    771 -1;40120 -1;40812 -1;44273 -1;44558 -1;44653 -1;44753 -1;39640 -1;41809 -1;45376 -1;45\
    612 -1;42417 -1;43059 -1;46310 -1;46360 -1;46476 -1;46557 -1;46743 -1;46839 -1;46952 -1;47\
    040 -1;47093 -1;47155 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14279 B16320.0;26927 B16320.1;29638 B16320.2;31859 B16320.71;34362 B16320.4;33902 B16320.\
      5;36132 B16320.6;39872 B16320.86;40322 B16320.8;38770 B16320.73;39771 B16320.10;40120 B1\
      6320.11;40812 B16320.12;44273 B16320.13;44558 B16320.14;44653 B16320.87;44753 B16320.16;\
      39640 B16320.17;41809 B16320.18;45376 B16320.72;45612 B16320.20;42417 B16320.21;43059 B1\
      6320.22;46310 B16320.23;46360 B16320.24;46476 B16320.74;46557 B16320.26;46743 B16320.27;\
      46839 B16320.28;46952 B16320.29;47040 B16320.30;47093 B16320.31;47155 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-287641) 16777216, degreeTerms% "14275 1;14\
    278 -1;26944 -1;29647 -1;31864 -1;34367 -1;33902 -1;36132 -1;39872 -1;40322 -1;38758 -1;39\
    775 -1;40129 -1;40816 -1;44273 -1;44558 -1;44653 -1;44753 -1;39649 -1;41819 -1;45391 -1;45\
    617 -1;42417 -1;43059 -1;46310 -1;46360 -1;46464 -1;46562 -1;46749 -1;46844 -1;46952 -1;47\
    040 -1;47093 -1;47155 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14278 B16320.0;26944 B16320.33;29647 B16320.34;31864 B16320.76;34367 B16320.36;33902 B16320.5;\
    36132 B16320.6;39872 B16320.86;40322 B16320.8;38758 B16320.79;39775 B16320.38;40129 B16320.39;\
    40816 B16320.40;44273 B16320.13;44558 B16320.14;44653 B16320.87;44753 B16320.16;39649 B16320.4\
    1;41819 B16320.42;45391 B16320.88;45617 B16320.84;42417 B16320.21;43059 B16320.22;46310 B16320\
    .23;46360 B16320.24;46464 B16320.80;46562 B16320.69;46749 B16320.47;46844 B16320.70;46952 B163\
    20.29;47040 B16320.30;47093 B16320.31;47155 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-628925) 67108864, degreeTerms% "14275 1;14\
    277 -1;30793 -1;31620 -1;31948 -1;34574 -1;38770 -1;39771 -1;40120 -1;40812 -1;38758 -1;39\
    775 -1;40129 -1;40816 -1;44273 -1;44558 -1;44653 -1;44753 -1;44359 -1;45719 -1;45866 -1;46\
    022 -1;46476 -1;46557 -1;46743 -1;46839 -1;46464 -1;46562 -1;46749 -1;46844 -1;46952 -1;47\
    040 -1;47093 -1;47155 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14277 B16320.0;30793 B16320.81;31620 B16320.50;31948 B16320.51;34574 B16320.52;38770 B163\
      20.73;39771 B16320.10;40120 B16320.11;40812 B16320.12;38758 B16320.79;39775 B16320.38;40\
      129 B16320.39;40816 B16320.40;44273 B16320.13;44558 B16320.14;44653 B16320.87;44753 B163\
      20.16;44359 B16320.82;45719 B16320.54;45866 B16320.55;46022 B16320.56;46476 B16320.74;46\
      557 B16320.26;46743 B16320.27;46839 B16320.28;46464 B16320.80;46562 B16320.69;46749 B163\
      20.47;46844 B16320.70;46952 B16320.29;47040 B16320.30;47093 B16320.31;47155 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1082849) 67108864, degreeTerms% "14275 1;1\
    4276 -1;37921 -1;38719 -1;44001 -1;45057 -1;39640 -1;41809 -1;45376 -1;45612 -1;39649 -1;4\
    1819 -1;45391 -1;45617 -1;42417 -1;43059 -1;46310 -1;46360 -1;44359 -1;45719 -1;45866 -1;4\
    6022 -1;46476 -1;46557 -1;46743 -1;46839 -1;46464 -1;46562 -1;46749 -1;46844 -1;46952 -1;4\
    7040 -1;47093 -1;47155 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14276 B16320.0;37921 B16320.57;38719 B16320.58;44001 B16320.59;45057 B16320.60;39640 B163\
      20.17;41809 B16320.18;45376 B16320.72;45612 B16320.20;39649 B16320.41;41819 B16320.42;45\
      391 B16320.88;45617 B16320.84;42417 B16320.21;43059 B16320.22;46310 B16320.23;46360 B163\
      20.24;44359 B16320.82;45719 B16320.54;45866 B16320.55;46022 B16320.56;46476 B16320.74;46\
      557 B16320.26;46743 B16320.27;46839 B16320.28;46464 B16320.80;46562 B16320.69;46749 B163\
      20.47;46844 B16320.70;46952 B16320.29;47040 B16320.30;47093 B16320.31;47155 B16320.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16480


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-87689) 4194304, degreeTerms% "14282 1;1428\
    7 -1;23162 -1;24090 -1;29657 -2;34376 -2;36139 -1;40328 -1;31623 -1;34582 -1;39780 -2;4082\
    1 -2;44560 -1;44754 -1;38704 -1;45046 -1;41830 -2;45619 -2;43065 -1;46361 -1;45721 -1;4602\
    4 -1;46565 -2;46847 -2;47041 -1;47156 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14287 B16320.0;23162 B16320.61;24090 B16320.62;29657 B16320.2;34376 B16320.4;29657 B16320\
      .34;34376 B16320.36;36139 B16320.6;40328 B16320.8;31623 B16320.50;34582 B16320.52;39780 \
      B16320.10;40821 B16320.12;39780 B16320.38;40821 B16320.40;44560 B16320.14;44754 B16320.1\
      6;38704 B16320.58;45046 B16320.60;41830 B16320.18;45619 B16320.83;41830 B16320.42;45619 \
      B16320.84;43065 B16320.22;46361 B16320.85;45721 B16320.54;46024 B16320.56;46565 B16320.2\
      6;46847 B16320.28;46565 B16320.69;46847 B16320.70;47041 B16320.30;47156 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1170985) 67108864, degreeTerms% "14282 1;14286 \
    -1;23390 -1;24090 -1;31867 -2;34376 -2;39881 -1;40328 -1;31959 -1;34582 -1;40145 -2;40821 -2;4\
    4664 -1;44754 -1;43972 -1;45046 -1;45403 -2;45619 -2;46329 -1;46361 -1;45868 -1;46024 -1;4675\
    2 -2;46847 -2;47094 -1;47156 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14286 B16320.0;23390 B16320.65;24090 B16320.62;31867 B16320.71;34376 B16320.4;31867 B1632\
      0.76;34376 B16320.36;39881 B16320.86;40328 B16320.8;31959 B16320.51;34582 B16320.52;4014\
      5 B16320.11;40821 B16320.12;40145 B16320.39;40821 B16320.40;44664 B16320.87;44754 B16320\
      .16;43972 B16320.59;45046 B16320.60;45403 B16320.72;45619 B16320.83;45403 B16320.88;4561\
      9 B16320.84;46329 B16320.23;46361 B16320.85;45868 B16320.55;46024 B16320.56;46752 B16320\
      .27;46847 B16320.28;46752 B16320.47;46847 B16320.70;47094 B16320.31;47156 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-595041) 33554432, degreeTerms% "14282 1;14285 -\
    1;26980 -1;29657 -1;31867 -1;34376 -1;33931 -1;36139 -1;39881 -1;40328 -1;38794 -1;39780 -1;40\
    145 -1;40821 -1;44276 -1;44560 -1;44664 -1;44754 -1;39668 -1;41830 -1;45403 -1;45619 -1;42451 \
    -1;43065 -1;46329 -1;46361 -1;46504 -1;46565 -1;46752 -1;46847 -1;46953 -1;47041 -1;47094 -1;4\
    7156 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14285 B16320.66;26980 B16320.1;29657 B16320.2;31867 B16320.71;34376 B16320.4;33931 B16320\
      .5;36139 B16320.6;39881 B16320.86;40328 B16320.8;38794 B16320.9;39780 B16320.10;40145 B1\
      6320.11;40821 B16320.12;44276 B16320.13;44560 B16320.14;44664 B16320.87;44754 B16320.16;\
      39668 B16320.17;41830 B16320.18;45403 B16320.72;45619 B16320.83;42451 B16320.21;43065 B1\
      6320.22;46329 B16320.23;46361 B16320.85;46504 B16320.25;46565 B16320.26;46752 B16320.27;\
      46847 B16320.28;46953 B16320.29;47041 B16320.30;47094 B16320.31;47156 B16320.32"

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
noncomputable def row3 : WeightedRow := ⟨mkRat (-595041) 33554432, degreeTerms% "14282 1;14285 -\
    1;26980 -1;29657 -1;31867 -1;34376 -1;33931 -1;36139 -1;39881 -1;40328 -1;38794 -1;39780 -1;40\
    145 -1;40821 -1;44276 -1;44560 -1;44664 -1;44754 -1;39668 -1;41830 -1;45403 -1;45619 -1;42451 \
    -1;43065 -1;46329 -1;46361 -1;46504 -1;46565 -1;46752 -1;46847 -1;46953 -1;47041 -1;47094 -1;4\
    7156 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1284847) 67108864, degreeTerms% "14282 1;14284 \
    -1;30824 -1;31623 -1;31959 -1;34582 -1;38794 -2;39780 -2;40145 -2;40821 -2;44276 -1;44560 -1;4\
    4664 -1;44754 -1;44376 -1;45721 -1;45868 -1;46024 -1;46504 -2;46565 -2;46752 -2;46847 -2;4695\
    3 -1;47041 -1;47094 -1;47156 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14284 B16320.0;30824 B16320.49;31623 B16320.50;31959 B16320.51;34582 B16320.52;38794 B16320.9;\
    39780 B16320.10;40145 B16320.11;40821 B16320.12;38794 B16320.37;39780 B16320.38;40145 B16320.3\
    9;40821 B16320.40;44276 B16320.13;44560 B16320.14;44664 B16320.87;44754 B16320.16;44376 B16320\
    .53;45721 B16320.54;45868 B16320.55;46024 B16320.56;46504 B16320.25;46565 B16320.26;46752 B163\
    20.27;46847 B16320.28;46504 B16320.45;46565 B16320.69;46752 B16320.47;46847 B16320.70;46953 B1\
    6320.29;47041 B16320.30;47094 B16320.31;47156 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1022069) 67108864, degreeTerms% "14282 1;14283 \
    -1;37882 -1;38704 -1;43972 -1;45046 -1;39668 -2;41830 -2;45403 -2;45619 -2;42451 -1;43065 -1;4\
    6329 -1;46361 -1;44376 -1;45721 -1;45868 -1;46024 -1;46504 -2;46565 -2;46752 -2;46847 -2;4695\
    3 -1;47041 -1;47094 -1;47156 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14283 B16320.0;37882 B16320.57;38704 B16320.58;43972 B16320.59;45046 B16320.60;39668 B163\
      20.17;41830 B16320.18;45403 B16320.72;45619 B16320.83;39668 B16320.41;41830 B16320.42;45\
      403 B16320.88;45619 B16320.84;42451 B16320.21;43065 B16320.22;46329 B16320.23;46361 B163\
      20.85;44376 B16320.53;45721 B16320.54;45868 B16320.55;46024 B16320.56;46504 B16320.25;46\
      565 B16320.26;46752 B16320.27;46847 B16320.28;46504 B16320.45;46565 B16320.69;46752 B163\
      20.47;46847 B16320.70;46953 B16320.29;47041 B16320.30;47094 B16320.31;47156 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-324469) 16777216, degreeTerms% "14288 1;14293 -\
    1;23163 -1;24092 -1;29643 -2;34377 -2;36128 -1;40329 -1;31625 -1;34585 -1;39782 -2;40823 -2;44\
    561 -1;44755 -1;38706 -1;45050 -1;41803 -2;45607 -2;43053 -1;46355 -1;45724 -1;46028 -1;46568 \
    -2;46850 -2;47042 -1;47157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14293 B16320.0;23163 B16320.61;24092 B16320.62;29643 B16320.2;34377 B16320.4;29643 B16320\
      .34;34377 B16320.36;36128 B16320.6;40329 B16320.8;31625 B16320.50;34585 B16320.52;39782 \
      B16320.10;40823 B16320.12;39782 B16320.38;40823 B16320.40;44561 B16320.14;44755 B16320.1\
      6;38706 B16320.58;45050 B16320.60;41803 B16320.18;45607 B16320.20;41803 B16320.42;45607 \
      B16320.44;43053 B16320.22;46355 B16320.24;45724 B16320.54;46028 B16320.56;46568 B16320.2\
      6;46850 B16320.28;46568 B16320.69;46850 B16320.70;47042 B16320.30;47157 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-454685) 67108864, degreeTerms% "14288 1;14292 -\
    1;23395 -1;24092 -1;31870 -2;34377 -2;39883 -1;40329 -1;31965 -1;34585 -1;40151 -2;40823 -2;44\
    666 -1;44755 -1;43980 -1;45050 -1;45366 -2;45607 -2;46303 -1;46355 -1;45872 -1;46028 -1;46757 \
    -2;46850 -2;47095 -1;47157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14292 B16320.0;23395 B16320.65;24092 B16320.62;31870 B16320.71;34377 B16320.4;31870 B1632\
      0.76;34377 B16320.36;39883 B16320.86;40329 B16320.8;31965 B16320.51;34585 B16320.52;4015\
      1 B16320.11;40823 B16320.12;40151 B16320.39;40823 B16320.40;44666 B16320.87;44755 B16320\
      .16;43980 B16320.59;45050 B16320.60;45366 B16320.72;45607 B16320.20;45366 B16320.88;4560\
      7 B16320.44;46303 B16320.23;46355 B16320.24;45872 B16320.55;46028 B16320.56;46757 B16320\
      .27;46850 B16320.28;46757 B16320.47;46850 B16320.70;47095 B16320.31;47157 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-217371) 33554432, degreeTerms% "14288 1;14291 -\
    1;26936 -1;29643 -1;31870 -1;34377 -1;33885 -1;36128 -1;39883 -1;40329 -1;38783 -1;39782 -1;40\
    151 -1;40823 -1;44277 -1;44561 -1;44666 -1;44755 -1;39623 -1;41803 -1;45366 -1;45607 -1;42397 \
    -1;43053 -1;46303 -1;46355 -1;46488 -1;46568 -1;46757 -1;46850 -1;46954 -1;47042 -1;47095 -1;4\
    7157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14291 B16320.66;26936 B16320.1;29643 B16320.2;31870 B16320.71;34377 B16320.4;33885 B16320.5;36\
    128 B16320.6;39883 B16320.86;40329 B16320.8;38783 B16320.73;39782 B16320.10;40151 B16320.11;40\
    823 B16320.12;44277 B16320.13;44561 B16320.14;44666 B16320.87;44755 B16320.16;39623 B16320.17;\
    41803 B16320.18;45366 B16320.72;45607 B16320.20;42397 B16320.21;43053 B16320.22;46303 B16320.2\
    3;46355 B16320.24;46488 B16320.74;46568 B16320.26;46757 B16320.27;46850 B16320.28;46954 B16320\
    .29;47042 B16320.30;47095 B16320.31;47157 B16320.32"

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

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-217371) 33554432, degreeTerms% "14288 1;14291 -\
    1;26936 -1;29643 -1;31870 -1;34377 -1;33885 -1;36128 -1;39883 -1;40329 -1;38783 -1;39782 -1;40\
    151 -1;40823 -1;44277 -1;44561 -1;44666 -1;44755 -1;39623 -1;41803 -1;45366 -1;45607 -1;42397 \
    -1;43053 -1;46303 -1;46355 -1;46488 -1;46568 -1;46757 -1;46850 -1;46954 -1;47042 -1;47095 -1;4\
    7157 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-339819) 33554432, degreeTerms% "14288 1;14290 \
    -1;30825 -1;31625 -1;31965 -1;34585 -1;38783 -2;39782 -2;40151 -2;40823 -2;44277 -1;44561 -1;4\
    4666 -1;44755 -1;44381 -1;45724 -1;45872 -1;46028 -1;46488 -2;46568 -2;46757 -2;46850 -2;4695\
    4 -1;47042 -1;47095 -1;47157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14290 B16320.0;30825 B16320.49;31625 B16320.50;31965 B16320.51;34585 B16320.52;38783 B163\
      20.73;39782 B16320.10;40151 B16320.11;40823 B16320.12;38783 B16320.79;39782 B16320.38;40\
      151 B16320.39;40823 B16320.40;44277 B16320.13;44561 B16320.14;44666 B16320.87;44755 B163\
      20.16;44381 B16320.53;45724 B16320.54;45872 B16320.55;46028 B16320.56;46488 B16320.74;46\
      568 B16320.26;46757 B16320.27;46850 B16320.28;46488 B16320.80;46568 B16320.69;46757 B163\
      20.47;46850 B16320.70;46954 B16320.29;47042 B16320.30;47095 B16320.31;47157 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-625579) 67108864, degreeTerms% "14288 1;14289 \
    -1;37887 -1;38706 -1;43980 -1;45050 -1;39623 -2;41803 -2;45366 -2;45607 -2;42397 -1;43053 -1;4\
    6303 -1;46355 -1;44381 -1;45724 -1;45872 -1;46028 -1;46488 -2;46568 -2;46757 -2;46850 -2;4695\
    4 -1;47042 -1;47095 -1;47157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14289 B16320.0;37887 B16320.57;38706 B16320.58;43980 B16320.59;45050 B16320.60;39623 B163\
      20.17;41803 B16320.18;45366 B16320.72;45607 B16320.20;39623 B16320.41;41803 B16320.42;45\
      366 B16320.88;45607 B16320.44;42397 B16320.21;43053 B16320.22;46303 B16320.23;46355 B163\
      20.24;44381 B16320.53;45724 B16320.54;45872 B16320.55;46028 B16320.56;46488 B16320.74;46\
      568 B16320.26;46757 B16320.27;46850 B16320.28;46488 B16320.80;46568 B16320.69;46757 B163\
      20.47;46850 B16320.70;46954 B16320.29;47042 B16320.30;47095 B16320.31;47157 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-669825) 33554432, degreeTerms% "14294 1;14\
    300 -1;23164 -1;24093 -1;29648 -1;34378 -1;29658 -1;34380 -1;36138 -1;40331 -1;31621 -1;34\
    583 -1;39781 -1;40822 -1;39784 -1;40824 -1;44562 -1;44756 -1;38708 -1;45051 -1;41821 -1;45\
    621 -1;41828 -1;45622 -1;43064 -1;46363 -1;45716 -1;46027 -1;46567 -1;46849 -1;46569 -1;46\
    851 -1;47043 -1;47158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14300 B16320.0;23164 B16320.61;24093 B16320.62;29648 B16320.2;34378 B16320.4;29658 B16320\
      .34;34380 B16320.36;36138 B16320.6;40331 B16320.8;31621 B16320.67;34583 B16320.52;39781 \
      B16320.10;40822 B16320.12;39784 B16320.38;40824 B16320.40;44562 B16320.14;44756 B16320.1\
      6;38708 B16320.58;45051 B16320.60;41821 B16320.18;45621 B16320.83;41828 B16320.42;45622 \
      B16320.84;43064 B16320.22;46363 B16320.24;45716 B16320.68;46027 B16320.56;46567 B16320.2\
      6;46849 B16320.28;46569 B16320.69;46851 B16320.70;47043 B16320.30;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-27479) 2097152, degreeTerms% "14294 1;1429\
    9 -1;23396 -1;24093 -1;31871 -1;34378 -1;31876 -1;34380 -1;39884 -1;40331 -1;31963 -1;3458\
    3 -1;40150 -1;40822 -1;40153 -1;40824 -1;44667 -1;44756 -1;43981 -1;45051 -1;45393 -1;4562\
    1 -1;45401 -1;45622 -1;46324 -1;46363 -1;45871 -1;46027 -1;46756 -1;46849 -1;46758 -1;4685\
    1 -1;47096 -1;47158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14299 B16320.0;23396 B16320.65;24093 B16320.62;31871 B16320.71;34378 B16320.4;31876 B1632\
      0.76;34380 B16320.36;39884 B16320.86;40331 B16320.8;31963 B16320.51;34583 B16320.52;4015\
      0 B16320.11;40822 B16320.12;40153 B16320.39;40824 B16320.40;44667 B16320.87;44756 B16320\
      .16;43981 B16320.59;45051 B16320.60;45393 B16320.72;45621 B16320.83;45401 B16320.88;4562\
      2 B16320.84;46324 B16320.23;46363 B16320.24;45871 B16320.55;46027 B16320.56;46756 B16320\
      .27;46849 B16320.28;46758 B16320.47;46851 B16320.70;47096 B16320.31;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-377439) 33554432, degreeTerms% "14294 1;14\
    298 -1;26945 -1;29648 -1;31871 -1;34378 -1;33915 -1;36138 -1;39884 -1;40331 -1;38759 -1;39\
    781 -1;40150 -1;40822 -1;44278 -1;44562 -1;44667 -1;44756 -1;39644 -1;41821 -1;45393 -1;45\
    621 -1;42437 -1;43064 -1;46324 -1;46363 -1;46460 -1;46567 -1;46756 -1;46849 -1;46955 -1;47\
    043 -1;47096 -1;47158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14298 B16320.0;26945 B16320.1;29648 B16320.2;31871 B16320.71;34378 B16320.4;33915 B16320.\
      5;36138 B16320.6;39884 B16320.86;40331 B16320.8;38759 B16320.73;39781 B16320.10;40150 B1\
      6320.11;40822 B16320.12;44278 B16320.13;44562 B16320.14;44667 B16320.87;44756 B16320.16;\
      39644 B16320.17;41821 B16320.18;45393 B16320.72;45621 B16320.83;42437 B16320.21;43064 B1\
      6320.22;46324 B16320.23;46363 B16320.24;46460 B16320.74;46567 B16320.26;46756 B16320.27;\
      46849 B16320.28;46955 B16320.29;47043 B16320.30;47096 B16320.31;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1669117) 67108864, degreeTerms% "14294 1;1\
    4297 -1;26981 -1;29658 -1;31876 -1;34380 -1;33915 -1;36138 -1;39884 -1;40331 -1;38793 -1;3\
    9784 -1;40153 -1;40824 -1;44278 -1;44562 -1;44667 -1;44756 -1;39674 -1;41828 -1;45401 -1;4\
    5622 -1;42437 -1;43064 -1;46324 -1;46363 -1;46501 -1;46569 -1;46758 -1;46851 -1;46955 -1;4\
    7043 -1;47096 -1;47158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14297 B16320.0;26981 B16320.33;29658 B16320.34;31876 B16320.76;34380 B16320.36;33915 B16320.5;\
    36138 B16320.6;39884 B16320.86;40331 B16320.8;38793 B16320.79;39784 B16320.38;40153 B16320.39;\
    40824 B16320.40;44278 B16320.13;44562 B16320.14;44667 B16320.87;44756 B16320.16;39674 B16320.4\
    1;41828 B16320.42;45401 B16320.88;45622 B16320.84;42437 B16320.21;43064 B16320.22;46324 B16320\
    .23;46363 B16320.24;46501 B16320.80;46569 B16320.69;46758 B16320.47;46851 B16320.70;46955 B163\
    20.29;47043 B16320.30;47096 B16320.31;47158 B16320.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16496


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1016899) 67108864, degreeTerms% "14294 1;14\
    296 -1;30794 -1;31621 -1;31963 -1;34583 -1;38759 -1;39781 -1;40150 -1;40822 -1;38793 -1;39\
    784 -1;40153 -1;40824 -1;44278 -1;44562 -1;44667 -1;44756 -1;44353 -1;45716 -1;45871 -1;46\
    027 -1;46460 -1;46567 -1;46756 -1;46849 -1;46501 -1;46569 -1;46758 -1;46851 -1;46955 -1;47\
    043 -1;47096 -1;47158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14296 B16320.0;30794 B16320.49;31621 B16320.67;31963 B16320.51;34583 B16320.52;38759 B163\
      20.73;39781 B16320.10;40150 B16320.11;40822 B16320.12;38793 B16320.79;39784 B16320.38;40\
      153 B16320.39;40824 B16320.40;44278 B16320.13;44562 B16320.14;44667 B16320.87;44756 B163\
      20.16;44353 B16320.53;45716 B16320.68;45871 B16320.55;46027 B16320.56;46460 B16320.74;46\
      567 B16320.26;46756 B16320.27;46849 B16320.28;46501 B16320.80;46569 B16320.69;46758 B163\
      20.47;46851 B16320.70;46955 B16320.29;47043 B16320.30;47096 B16320.31;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-591717) 67108864, degreeTerms% "14294 1;14295 -\
    1;37889 -1;38708 -1;43981 -1;45051 -1;39644 -1;41821 -1;45393 -1;45621 -1;39674 -1;41828 -1;45\
    401 -1;45622 -1;42437 -1;43064 -1;46324 -1;46363 -1;44353 -1;45716 -1;45871 -1;46027 -1;46460 \
    -1;46567 -1;46756 -1;46849 -1;46501 -1;46569 -1;46758 -1;46851 -1;46955 -1;47043 -1;47096 -1;4\
    7158 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14295 B16320.0;37889 B16320.57;38708 B16320.58;43981 B16320.59;45051 B16320.60;39644 B163\
      20.17;41821 B16320.18;45393 B16320.72;45621 B16320.83;39674 B16320.41;41828 B16320.42;45\
      401 B16320.88;45622 B16320.84;42437 B16320.21;43064 B16320.22;46324 B16320.23;46363 B163\
      20.24;44353 B16320.53;45716 B16320.68;45871 B16320.55;46027 B16320.56;46460 B16320.74;46\
      567 B16320.26;46756 B16320.27;46849 B16320.28;46501 B16320.80;46569 B16320.69;46758 B163\
      20.47;46851 B16320.70;46955 B16320.29;47043 B16320.30;47096 B16320.31;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-364367) 33554432, degreeTerms% "14301 1;14306 -\
    1;23165 -1;24094 -1;29639 -2;34381 -2;36125 -1;40332 -1;31626 -1;34592 -1;39791 -2;40828 -2;44\
    564 -1;44757 -1;38713 -1;45061 -1;41797 -2;45600 -2;43050 -1;46351 -1;45727 -1;46039 -1;46570 \
    -2;46852 -2;47044 -1;47159 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14306 B16320.0;23165 B16320.61;24094 B16320.62;29639 B16320.2;34381 B16320.4;29639 B16320\
      .34;34381 B16320.36;36125 B16320.6;40332 B16320.8;31626 B16320.50;34592 B16320.52;39791 \
      B16320.10;40828 B16320.12;39791 B16320.38;40828 B16320.40;44564 B16320.14;44757 B16320.1\
      6;38713 B16320.58;45061 B16320.60;41797 B16320.18;45600 B16320.20;41797 B16320.42;45600 \
      B16320.44;43050 B16320.22;46351 B16320.24;45727 B16320.54;46039 B16320.56;46570 B16320.6\
      3;46852 B16320.64;46570 B16320.46;46852 B16320.48;47044 B16320.30;47159 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-522915) 67108864, degreeTerms% "14301 1;14305 -\
    1;23417 -1;24094 -1;31882 -2;34381 -2;39886 -1;40332 -1;31989 -1;34592 -1;40190 -2;40828 -2;44\
    670 -1;44757 -1;44029 -1;45061 -1;45356 -2;45600 -2;46298 -1;46351 -1;45883 -1;46039 -1;46777 \
    -2;46852 -2;47097 -1;47159 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14305 B16320.0;23417 B16320.65;24094 B16320.62;31882 B16320.71;34381 B16320.4;31882 B16320.76;\
    34381 B16320.36;39886 B16320.7;40332 B16320.8;31989 B16320.51;34592 B16320.52;40190 B16320.11;\
    40828 B16320.12;40190 B16320.39;40828 B16320.40;44670 B16320.15;44757 B16320.16;44029 B16320.5\
    9;45061 B16320.60;45356 B16320.72;45600 B16320.20;45356 B16320.88;45600 B16320.44;46298 B16320\
    .23;46351 B16320.24;45883 B16320.55;46039 B16320.56;46777 B16320.27;46852 B16320.64;46777 B163\
    20.47;46852 B16320.48;47097 B16320.31;47159 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-416003) 33554432, degreeTerms% "14301 1;14304 -\
    1;26928 -1;29639 -1;31882 -1;34381 -1;33877 -1;36125 -1;39886 -1;40332 -1;38776 -1;39791 -1;40\
    190 -1;40828 -1;44281 -1;44564 -1;44670 -1;44757 -1;39618 -1;41797 -1;45356 -1;45600 -1;42389 \
    -1;43050 -1;46298 -1;46351 -1;46483 -1;46570 -1;46777 -1;46852 -1;46956 -1;47044 -1;47097 -1;4\
    7159 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14304 B16320.66;26928 B16320.1;29639 B16320.2;31882 B16320.71;34381 B16320.4;33877 B16320\
      .5;36125 B16320.6;39886 B16320.7;40332 B16320.8;38776 B16320.73;39791 B16320.10;40190 B1\
      6320.11;40828 B16320.12;44281 B16320.13;44564 B16320.14;44670 B16320.15;44757 B16320.16;\
      39618 B16320.17;41797 B16320.18;45356 B16320.72;45600 B16320.20;42389 B16320.21;43050 B1\
      6320.22;46298 B16320.23;46351 B16320.24;46483 B16320.74;46570 B16320.63;46777 B16320.27;\
      46852 B16320.64;46956 B16320.29;47044 B16320.30;47097 B16320.31;47159 B16320.32"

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
noncomputable def row5 : WeightedRow := ⟨mkRat (-416003) 33554432, degreeTerms% "14301 1;14304 -\
    1;26928 -1;29639 -1;31882 -1;34381 -1;33877 -1;36125 -1;39886 -1;40332 -1;38776 -1;39791 -1;40\
    190 -1;40828 -1;44281 -1;44564 -1;44670 -1;44757 -1;39618 -1;41797 -1;45356 -1;45600 -1;42389 \
    -1;43050 -1;46298 -1;46351 -1;46483 -1;46570 -1;46777 -1;46852 -1;46956 -1;47044 -1;47097 -1;4\
    7159 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-68549) 4194304, degreeTerms% "14301 1;1430\
    3 -1;30826 -1;31626 -1;31989 -1;34592 -1;38776 -2;39791 -2;40190 -2;40828 -2;44281 -1;4456\
    4 -1;44670 -1;44757 -1;44399 -1;45727 -1;45883 -1;46039 -1;46483 -2;46570 -2;46777 -2;4685\
    2 -2;46956 -1;47044 -1;47097 -1;47159 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14303 B16320.0;30826 B16320.49;31626 B16320.50;31989 B16320.51;34592 B16320.52;38776 B163\
      20.73;39791 B16320.10;40190 B16320.11;40828 B16320.12;38776 B16320.79;39791 B16320.38;40\
      190 B16320.39;40828 B16320.40;44281 B16320.13;44564 B16320.14;44670 B16320.15;44757 B163\
      20.16;44399 B16320.53;45727 B16320.54;45883 B16320.55;46039 B16320.56;46483 B16320.74;46\
      570 B16320.63;46777 B16320.27;46852 B16320.64;46483 B16320.80;46570 B16320.46;46777 B163\
      20.47;46852 B16320.48;46956 B16320.29;47044 B16320.30;47097 B16320.31;47159 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-359387) 33554432, degreeTerms% "14301 1;14302 -\
    1;37915 -1;38713 -1;44029 -1;45061 -1;39618 -2;41797 -2;45356 -2;45600 -2;42389 -1;43050 -1;46\
    298 -1;46351 -1;44399 -1;45727 -1;45883 -1;46039 -1;46483 -2;46570 -2;46777 -2;46852 -2;46956 \
    -1;47044 -1;47097 -1;47159 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14302 B16320.0;37915 B16320.57;38713 B16320.58;44029 B16320.59;45061 B16320.60;39618 B163\
      20.17;41797 B16320.18;45356 B16320.72;45600 B16320.20;39618 B16320.41;41797 B16320.42;45\
      356 B16320.88;45600 B16320.44;42389 B16320.21;43050 B16320.22;46298 B16320.23;46351 B163\
      20.24;44399 B16320.53;45727 B16320.54;45883 B16320.55;46039 B16320.56;46483 B16320.74;46\
      570 B16320.63;46777 B16320.27;46852 B16320.64;46483 B16320.80;46570 B16320.46;46777 B163\
      20.47;46852 B16320.48;46956 B16320.29;47044 B16320.30;47097 B16320.31;47159 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2140523) 67108864, degreeTerms% "14307 1;14\
    313 -1;23166 -1;24095 -1;29640 -1;34382 -1;29644 -1;34384 -1;36127 -1;40334 -1;31622 -1;34\
    589 -1;39787 -1;40826 -1;39793 -1;40830 -1;44565 -1;44759 -1;38715 -1;45062 -1;41800 -1;45\
    603 -1;41802 -1;45605 -1;43052 -1;46353 -1;45720 -1;46038 -1;46571 -1;46853 -1;46572 -1;46\
    854 -1;47045 -1;47160 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14313 B16320.0;23166 B16320.61;24095 B16320.62;29640 B16320.2;34382 B16320.4;29644 B16320\
      .34;34384 B16320.36;36127 B16320.6;40334 B16320.8;31622 B16320.67;34589 B16320.52;39787 \
      B16320.10;40826 B16320.12;39793 B16320.38;40830 B16320.40;44565 B16320.14;44759 B16320.1\
      6;38715 B16320.58;45062 B16320.60;41800 B16320.18;45603 B16320.20;41802 B16320.42;45605 \
      B16320.44;43052 B16320.22;46353 B16320.24;45720 B16320.68;46038 B16320.56;46571 B16320.2\
      6;46853 B16320.28;46572 B16320.46;46854 B16320.48;47045 B16320.30;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1830421) 67108864, degreeTerms% "14307 1;14\
    312 -1;23418 -1;24095 -1;31883 -1;34382 -1;31888 -1;34384 -1;39887 -1;40334 -1;31986 -1;34\
    589 -1;40186 -1;40826 -1;40192 -1;40830 -1;44671 -1;44759 -1;44030 -1;45062 -1;45359 -1;45\
    603 -1;45365 -1;45605 -1;46301 -1;46353 -1;45882 -1;46038 -1;46775 -1;46853 -1;46778 -1;46\
    854 -1;47098 -1;47160 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14312 B16320.0;23418 B16320.65;24095 B16320.62;31883 B16320.71;34382 B16320.4;31888 B1632\
      0.76;34384 B16320.36;39887 B16320.86;40334 B16320.8;31986 B16320.51;34589 B16320.52;4018\
      6 B16320.11;40826 B16320.12;40192 B16320.39;40830 B16320.40;44671 B16320.87;44759 B16320\
      .16;44030 B16320.59;45062 B16320.60;45359 B16320.72;45603 B16320.20;45365 B16320.88;4560\
      5 B16320.44;46301 B16320.23;46353 B16320.24;45882 B16320.55;46038 B16320.56;46775 B16320\
      .27;46853 B16320.28;46778 B16320.47;46854 B16320.48;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1078967) 33554432, degreeTerms% "14307 1;1\
    4311 -1;26929 -1;29640 -1;31883 -1;34382 -1;33880 -1;36127 -1;39887 -1;40334 -1;38750 -1;3\
    9787 -1;40186 -1;40826 -1;44282 -1;44565 -1;44671 -1;44759 -1;39620 -1;41800 -1;45359 -1;4\
    5603 -1;42393 -1;43052 -1;46301 -1;46353 -1;46454 -1;46571 -1;46775 -1;46853 -1;46957 -1;4\
    7045 -1;47098 -1;47160 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14311 B16320.0;26929 B16320.1;29640 B16320.2;31883 B16320.71;34382 B16320.4;33880 B16320.\
      5;36127 B16320.6;39887 B16320.86;40334 B16320.8;38750 B16320.73;39787 B16320.10;40186 B1\
      6320.11;40826 B16320.12;44282 B16320.13;44565 B16320.14;44671 B16320.87;44759 B16320.16;\
      39620 B16320.17;41800 B16320.18;45359 B16320.72;45603 B16320.20;42393 B16320.21;43052 B1\
      6320.22;46301 B16320.23;46353 B16320.24;46454 B16320.74;46571 B16320.26;46775 B16320.27;\
      46853 B16320.28;46957 B16320.29;47045 B16320.30;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2292977) 67108864, degreeTerms% "14307 1;1\
    4310 -1;26937 -1;29644 -1;31888 -1;34384 -1;33880 -1;36127 -1;39887 -1;40334 -1;38778 -1;3\
    9793 -1;40192 -1;40830 -1;44282 -1;44565 -1;44671 -1;44759 -1;39629 -1;41802 -1;45365 -1;4\
    5605 -1;42393 -1;43052 -1;46301 -1;46353 -1;46485 -1;46572 -1;46778 -1;46854 -1;46957 -1;4\
    7045 -1;47098 -1;47160 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14310 B16320.0;26937 B16320.33;29644 B16320.34;31888 B16320.76;34384 B16320.36;33880 B16320.5;\
    36127 B16320.6;39887 B16320.86;40334 B16320.8;38778 B16320.79;39793 B16320.38;40192 B16320.39;\
    40830 B16320.40;44282 B16320.13;44565 B16320.14;44671 B16320.87;44759 B16320.16;39629 B16320.4\
    1;41802 B16320.42;45365 B16320.88;45605 B16320.44;42393 B16320.21;43052 B16320.22;46301 B16320\
    .23;46353 B16320.24;46485 B16320.80;46572 B16320.46;46778 B16320.47;46854 B16320.48;46957 B163\
    20.29;47045 B16320.30;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-230989) 8388608, degreeTerms% "14307 1;14309 -\
    1;30795 -1;31622 -1;31986 -1;34589 -1;38750 -1;39787 -1;40186 -1;40826 -1;38778 -1;39793 -1;40\
    192 -1;40830 -1;44282 -1;44565 -1;44671 -1;44759 -1;44360 -1;45720 -1;45882 -1;46038 -1;46454 \
    -1;46571 -1;46775 -1;46853 -1;46485 -1;46572 -1;46778 -1;46854 -1;46957 -1;47045 -1;47098 -1;4\
    7160 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14309 B16320.0;30795 B16320.49;31622 B16320.67;31986 B16320.51;34589 B16320.52;38750 B163\
      20.73;39787 B16320.10;40186 B16320.11;40826 B16320.12;38778 B16320.79;39793 B16320.38;40\
      192 B16320.39;40830 B16320.40;44282 B16320.13;44565 B16320.14;44671 B16320.87;44759 B163\
      20.16;44360 B16320.53;45720 B16320.68;45882 B16320.55;46038 B16320.56;46454 B16320.74;46\
      571 B16320.26;46775 B16320.27;46853 B16320.28;46485 B16320.80;46572 B16320.46;46778 B163\
      20.47;46854 B16320.48;46957 B16320.29;47045 B16320.30;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-998139) 33554432, degreeTerms% "14307 1;14\
    308 -1;37917 -1;38715 -1;44030 -1;45062 -1;39620 -1;41800 -1;45359 -1;45603 -1;39629 -1;41\
    802 -1;45365 -1;45605 -1;42393 -1;43052 -1;46301 -1;46353 -1;44360 -1;45720 -1;45882 -1;46\
    038 -1;46454 -1;46571 -1;46775 -1;46853 -1;46485 -1;46572 -1;46778 -1;46854 -1;46957 -1;47\
    045 -1;47098 -1;47160 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14308 B16320.0;37917 B16320.57;38715 B16320.58;44030 B16320.59;45062 B16320.60;39620 B163\
      20.17;41800 B16320.18;45359 B16320.72;45603 B16320.20;39629 B16320.41;41802 B16320.42;45\
      365 B16320.88;45605 B16320.44;42393 B16320.21;43052 B16320.22;46301 B16320.23;46353 B163\
      20.24;44360 B16320.53;45720 B16320.68;45882 B16320.55;46038 B16320.56;46454 B16320.74;46\
      571 B16320.26;46775 B16320.27;46853 B16320.28;46485 B16320.80;46572 B16320.46;46778 B163\
      20.47;46854 B16320.48;46957 B16320.29;47045 B16320.30;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-725503) 33554432, degreeTerms% "14314 1;14\
    320 -1;23167 -1;24096 -1;29645 -1;34385 -1;29659 -1;34390 -1;36134 -1;40339 -1;31616 -1;34\
    586 -1;39786 -1;40825 -1;39798 -1;40832 -1;44567 -1;44761 -1;38720 -1;45063 -1;41818 -1;45\
    619 -1;41827 -1;45623 -1;43062 -1;46361 -1;45713 -1;46036 -1;46570 -1;46852 -1;46573 -1;46\
    855 -1;47046 -1;47161 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14320 B16320.0;23167 B16320.61;24096 B16320.62;29645 B16320.2;34385 B16320.4;29659 B16320\
      .34;34390 B16320.36;36134 B16320.6;40339 B16320.8;31616 B16320.67;34586 B16320.52;39786 \
      B16320.10;40825 B16320.12;39798 B16320.38;40832 B16320.40;44567 B16320.14;44761 B16320.1\
      6;38720 B16320.58;45063 B16320.60;41818 B16320.18;45619 B16320.20;41827 B16320.42;45623 \
      B16320.44;43062 B16320.22;46361 B16320.24;45713 B16320.68;46036 B16320.56;46570 B16320.2\
      6;46852 B16320.28;46573 B16320.69;46855 B16320.70;47046 B16320.30;47161 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1174167) 67108864, degreeTerms% "14314 1;1\
    4319 -1;23419 -1;24096 -1;31889 -1;34385 -1;31897 -1;34390 -1;39888 -1;40339 -1;31983 -1;3\
    4586 -1;40185 -1;40825 -1;40197 -1;40832 -1;44673 -1;44761 -1;44031 -1;45063 -1;45389 -1;4\
    5619 -1;45400 -1;45623 -1;46321 -1;46361 -1;45880 -1;46036 -1;46774 -1;46852 -1;46779 -1;4\
    6855 -1;47099 -1;47161 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14319 B16320.0;23419 B16320.65;24096 B16320.62;31889 B16320.71;34385 B16320.4;31897 B1632\
      0.35;34390 B16320.36;39888 B16320.86;40339 B16320.8;31983 B16320.51;34586 B16320.52;4018\
      5 B16320.11;40825 B16320.12;40197 B16320.39;40832 B16320.40;44673 B16320.87;44761 B16320\
      .16;44031 B16320.59;45063 B16320.60;45389 B16320.72;45619 B16320.20;45400 B16320.43;4562\
      3 B16320.44;46321 B16320.23;46361 B16320.24;45880 B16320.55;46036 B16320.56;46774 B16320\
      .27;46852 B16320.28;46779 B16320.47;46855 B16320.70;47099 B16320.31;47161 B16320.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16496
end
end
end

/- ENReplay.Batches.Degree.B0258 -/
section
/- ENReplay.Batches.Degree.B0258 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16512


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-857695) 67108864, degreeTerms% "14314 1;14318 -\
    1;26938 -1;29645 -1;31889 -1;34385 -1;33908 -1;36134 -1;39888 -1;40339 -1;38747 -1;39786 -1;40\
    185 -1;40825 -1;44285 -1;44567 -1;44673 -1;44761 -1;39641 -1;41818 -1;45389 -1;45619 -1;42432 \
    -1;43062 -1;46321 -1;46361 -1;46451 -1;46570 -1;46774 -1;46852 -1;46958 -1;47046 -1;47099 -1;4\
    7161 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14318 B16512.0;26938 B16512.1;29645 B16512.2;31889 B16512.3;34385 B16512.4;33908 B16512.5;3613\
    4 B16512.6;39888 B16512.7;40339 B16512.8;38747 B16512.9;39786 B16512.10;40185 B16512.11;40825 \
    B16512.12;44285 B16512.13;44567 B16512.14;44673 B16512.15;44761 B16512.16;39641 B16512.17;4181\
    8 B16512.18;45389 B16512.19;45619 B16512.20;42432 B16512.21;43062 B16512.22;46321 B16512.23;46\
    361 B16512.24;46451 B16512.25;46570 B16512.26;46774 B16512.27;46852 B16512.28;46958 B16512.29;\
    47046 B16512.30;47099 B16512.31;47161 B16512.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-851861) 67108864, degreeTerms% "14314 1;14317 -\
    1;26982 -1;29659 -1;31897 -1;34390 -1;33908 -1;36134 -1;39888 -1;40339 -1;38790 -1;39798 -1;40\
    197 -1;40832 -1;44285 -1;44567 -1;44673 -1;44761 -1;39695 -1;41827 -1;45400 -1;45623 -1;42432 \
    -1;43062 -1;46321 -1;46361 -1;46499 -1;46573 -1;46779 -1;46855 -1;46958 -1;47046 -1;47099 -1;4\
    7161 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14317 B16512.0;26982 B16512.33;29659 B16512.34;31897 B16512.35;34390 B16512.36;33908 B165\
      12.5;36134 B16512.6;39888 B16512.7;40339 B16512.8;38790 B16512.37;39798 B16512.38;40197 \
      B16512.39;40832 B16512.40;44285 B16512.13;44567 B16512.14;44673 B16512.15;44761 B16512.1\
      6;39695 B16512.41;41827 B16512.42;45400 B16512.43;45623 B16512.44;42432 B16512.21;43062 \
      B16512.22;46321 B16512.23;46361 B16512.24;46499 B16512.45;46573 B16512.46;46779 B16512.4\
      7;46855 B16512.48;46958 B16512.29;47046 B16512.30;47099 B16512.31;47161 B16512.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-308805) 33554432, degreeTerms% "14314 1;14316 -\
    1;30785 -1;31616 -1;31983 -1;34586 -1;38747 -1;39786 -1;40185 -1;40825 -1;38790 -1;39798 -1;40\
    197 -1;40832 -1;44285 -1;44567 -1;44673 -1;44761 -1;44349 -1;45713 -1;45880 -1;46036 -1;46451 \
    -1;46570 -1;46774 -1;46852 -1;46499 -1;46573 -1;46779 -1;46855 -1;46958 -1;47046 -1;47099 -1;4\
    7161 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14316 B16512.0;30785 B16512.49;31616 B16512.50;31983 B16512.51;34586 B16512.52;38747 B16512.9;\
    39786 B16512.10;40185 B16512.11;40825 B16512.12;38790 B16512.37;39798 B16512.38;40197 B16512.3\
    9;40832 B16512.40;44285 B16512.13;44567 B16512.14;44673 B16512.15;44761 B16512.16;44349 B16512\
    .53;45713 B16512.54;45880 B16512.55;46036 B16512.56;46451 B16512.25;46570 B16512.26;46774 B165\
    12.27;46852 B16512.28;46499 B16512.45;46573 B16512.46;46779 B16512.47;46855 B16512.48;46958 B1\
    6512.29;47046 B16512.30;47099 B16512.31;47161 B16512.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1308291) 67108864, degreeTerms% "14314 1;14\
    315 -1;37922 -1;38720 -1;44031 -1;45063 -1;39641 -1;41818 -1;45389 -1;45619 -1;39695 -1;41\
    827 -1;45400 -1;45623 -1;42432 -1;43062 -1;46321 -1;46361 -1;44349 -1;45713 -1;45880 -1;46\
    036 -1;46451 -1;46570 -1;46774 -1;46852 -1;46499 -1;46573 -1;46779 -1;46855 -1;46958 -1;47\
    046 -1;47099 -1;47161 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14315 B16512.0;37922 B16512.57;38720 B16512.58;44031 B16512.59;45063 B16512.60;39641 B165\
      12.17;41818 B16512.18;45389 B16512.19;45619 B16512.20;39695 B16512.41;41827 B16512.42;45\
      400 B16512.43;45623 B16512.44;42432 B16512.21;43062 B16512.22;46321 B16512.23;46361 B165\
      12.24;44349 B16512.53;45713 B16512.54;45880 B16512.55;46036 B16512.56;46451 B16512.25;46\
      570 B16512.26;46774 B16512.27;46852 B16512.28;46499 B16512.45;46573 B16512.46;46779 B165\
      12.47;46855 B16512.48;46958 B16512.29;47046 B16512.30;47099 B16512.31;47161 B16512.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14321 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-806213) 33554432, degreeTerms% "14321 1;14326 -\
    1;23168 -1;24097 -1;29649 -2;34387 -2;36136 -1;40340 -1;31617 -1;34587 -1;39789 -2;40827 -2;44\
    569 -1;44762 -1;38721 -1;45064 -1;41820 -2;45620 -2;43063 -1;46362 -1;45714 -1;46037 -1;46572 \
    -2;46854 -2;47047 -1;47162 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14326 B16512.0;23168 B16512.61;24097 B16512.62;29649 B16512.2;34387 B16512.4;29649 B16512\
      .34;34387 B16512.36;36136 B16512.6;40340 B16512.8;31617 B16512.50;34587 B16512.52;39789 \
      B16512.10;40827 B16512.12;39789 B16512.38;40827 B16512.40;44569 B16512.14;44762 B16512.1\
      6;38721 B16512.58;45064 B16512.60;41820 B16512.18;45620 B16512.20;41820 B16512.42;45620 \
      B16512.44;43063 B16512.22;46362 B16512.24;45714 B16512.54;46037 B16512.56;46572 B16512.2\
      6;46854 B16512.28;46572 B16512.46;46854 B16512.48;47047 B16512.30;47162 B16512.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14321 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-203699) 16777216, degreeTerms% "14321 1;14325 -\
    1;23420 -1;24097 -1;31893 -2;34387 -2;39890 -1;40340 -1;31984 -1;34587 -1;40188 -2;40827 -2;44\
    675 -1;44762 -1;44032 -1;45064 -1;45392 -2;45620 -2;46322 -1;46362 -1;45881 -1;46037 -1;46776 \
    -2;46854 -2;47100 -1;47162 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14325 B16512.0;23420 B16512.63;24097 B16512.62;31893 B16512.3;34387 B16512.4;31893 B16512\
      .64;34387 B16512.36;39890 B16512.7;40340 B16512.8;31984 B16512.51;34587 B16512.52;40188 \
      B16512.11;40827 B16512.12;40188 B16512.39;40827 B16512.40;44675 B16512.15;44762 B16512.1\
      6;44032 B16512.59;45064 B16512.60;45392 B16512.19;45620 B16512.20;45392 B16512.65;45620 \
      B16512.44;46322 B16512.23;46362 B16512.24;45881 B16512.55;46037 B16512.56;46776 B16512.2\
      7;46854 B16512.28;46776 B16512.47;46854 B16512.48;47100 B16512.31;47162 B16512.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14321 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1134547) 67108864, degreeTerms% "14321 1;14\
    324 -1;26946 -1;29649 -1;31893 -1;34387 -1;33910 -1;36136 -1;39890 -1;40340 -1;38753 -1;39\
    789 -1;40188 -1;40827 -1;44287 -1;44569 -1;44675 -1;44762 -1;39650 -1;41820 -1;45392 -1;45\
    620 -1;42433 -1;43063 -1;46322 -1;46362 -1;46457 -1;46572 -1;46776 -1;46854 -1;46959 -1;47\
    047 -1;47100 -1;47162 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14324 B16512.66;26946 B16512.1;29649 B16512.2;31893 B16512.3;34387 B16512.4;33910 B16512.5;361\
    36 B16512.6;39890 B16512.7;40340 B16512.8;38753 B16512.9;39789 B16512.10;40188 B16512.11;4082\
    7 B16512.12;44287 B16512.13;44569 B16512.14;44675 B16512.15;44762 B16512.16;39650 B16512.17;41\
    820 B16512.18;45392 B16512.19;45620 B16512.20;42433 B16512.21;43063 B16512.22;46322 B16512.23;\
    46362 B16512.24;46457 B16512.25;46572 B16512.26;46776 B16512.27;46854 B16512.28;46959 B16512.2\
    9;47047 B16512.30;47100 B16512.31;47162 B16512.32"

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
noncomputable def row7 : WeightedRow := ⟨mkRat (-1134547) 67108864, degreeTerms% "14321 1;14\
    324 -1;26946 -1;29649 -1;31893 -1;34387 -1;33910 -1;36136 -1;39890 -1;40340 -1;38753 -1;39\
    789 -1;40188 -1;40827 -1;44287 -1;44569 -1;44675 -1;44762 -1;39650 -1;41820 -1;45392 -1;45\
    620 -1;42433 -1;43063 -1;46322 -1;46362 -1;46457 -1;46572 -1;46776 -1;46854 -1;46959 -1;47\
    047 -1;47100 -1;47162 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14321 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1081939) 67108864, degreeTerms% "14321 1;14323 \
    -1;30786 -1;31617 -1;31984 -1;34587 -1;38753 -2;39789 -2;40188 -2;40827 -2;44287 -1;44569 -1;4\
    4675 -1;44762 -1;44350 -1;45714 -1;45881 -1;46037 -1;46457 -2;46572 -2;46776 -2;46854 -2;4695\
    9 -1;47047 -1;47100 -1;47162 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14323 B16512.0;30786 B16512.49;31617 B16512.50;31984 B16512.51;34587 B16512.52;38753 B16512.9;\
    39789 B16512.10;40188 B16512.11;40827 B16512.12;38753 B16512.37;39789 B16512.38;40188 B16512.3\
    9;40827 B16512.40;44287 B16512.13;44569 B16512.14;44675 B16512.15;44762 B16512.16;44350 B16512\
    .53;45714 B16512.54;45881 B16512.55;46037 B16512.56;46457 B16512.25;46572 B16512.26;46776 B165\
    12.27;46854 B16512.28;46457 B16512.45;46572 B16512.46;46776 B16512.47;46854 B16512.48;46959 B1\
    6512.29;47047 B16512.30;47100 B16512.31;47162 B16512.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14321 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-397311) 33554432, degreeTerms% "14321 1;14322 -\
    1;37923 -1;38721 -1;44032 -1;45064 -1;39650 -2;41820 -2;45392 -2;45620 -2;42433 -1;43063 -1;46\
    322 -1;46362 -1;44350 -1;45714 -1;45881 -1;46037 -1;46457 -2;46572 -2;46776 -2;46854 -2;46959 \
    -1;47047 -1;47100 -1;47162 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14322 B16512.0;37923 B16512.57;38721 B16512.58;44032 B16512.59;45064 B16512.60;39650 B165\
      12.17;41820 B16512.18;45392 B16512.19;45620 B16512.20;39650 B16512.41;41820 B16512.42;45\
      392 B16512.65;45620 B16512.44;42433 B16512.21;43063 B16512.22;46322 B16512.23;46362 B165\
      12.24;44350 B16512.53;45714 B16512.54;45881 B16512.55;46037 B16512.56;46457 B16512.25;46\
      572 B16512.26;46776 B16512.27;46854 B16512.28;46457 B16512.45;46572 B16512.46;46776 B165\
      12.47;46854 B16512.48;46959 B16512.29;47047 B16512.30;47100 B16512.31;47162 B16512.32"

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
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14327 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-618263) 33554432, degreeTerms% "14327 1;14332 \
    -1;23421 -1;24098 -1;31929 -1;34593 -1;31939 -2;34604 -2;40200 -2;40834 -2;40214 -1;40845 -1;4\
    4679 -1;44763 -1;44057 -1;45073 -1;45812 -1;46102 -1;45860 -2;46112 -2;46895 -2;47060 -2;4690\
    9 -1;47074 -1;47169 -1;47215 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14332 B16512.67;23421 B16512.68;24098 B16512.69;31929 B16512.70;34593 B16512.71;31939 B16512.7\
    2;34604 B16512.73;40200 B16512.74;40834 B16512.75;31939 B16512.76;34604 B16512.77;40200 B16512\
    .78;40834 B16512.79;40214 B16512.80;40845 B16512.81;44679 B16512.82;44763 B16512.83;44057 B165\
    12.84;45073 B16512.85;45812 B16512.86;46102 B16512.87;45860 B16512.88;46112 B16512.89;46895 B1\
    6512.90;47060 B16512.91;45860 B16512.92;46112 B16512.93;46895 B16512.94;47060 B16512.95;46909 \
    B16512.96;47074 B16512.97;47169 B16512.98;47215 B16512.99"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14327 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1359467) 67108864, degreeTerms% "14327 1;1\
    4331 -1;23439 -1;24098 -1;31966 -1;34593 -1;31983 -2;34604 -2;40238 -2;40834 -2;40247 -1;4\
    0845 -1;44701 -1;44763 -1;44078 -1;45073 -1;45823 -1;46102 -1;45880 -2;46112 -2;46926 -2;4\
    7060 -2;46936 -1;47074 -1;47185 -1;47215 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14331 B16512.67;23439 B16512.100;24098 B16512.69;31966 B16512.101;34593 B16512.71;31983 B16512\
    .102;34604 B16512.73;40238 B16512.103;40834 B16512.75;31983 B16512.104;34604 B16512.77;40238 B\
    16512.105;40834 B16512.79;40247 B16512.106;40845 B16512.81;44701 B16512.107;44763 B16512.83;44\
    078 B16512.108;45073 B16512.85;45823 B16512.109;46102 B16512.87;45880 B16512.110;46112 B16512.\
    89;46926 B16512.111;47060 B16512.91;45880 B16512.112;46112 B16512.93;46926 B16512.113;47060 B1\
    6512.95;46936 B16512.114;47074 B16512.97;47185 B16512.115;47215 B16512.99"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14327 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-755735) 67108864, degreeTerms% "14327 1;14330 \
    -1;30366 -1;31929 -1;31966 -1;34593 -1;37517 -2;40200 -2;40238 -2;40834 -2;42902 -1;44679 -1;4\
    4701 -1;44763 -1;40475 -1;45812 -1;45823 -1;46102 -1;43103 -2;46895 -2;46926 -2;47060 -2;4353\
    1 -1;47169 -1;47185 -1;47215 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14330 B16512.67;30366 B16512.116;31929 B16512.70;31966 B16512.101;34593 B16512.71;37517 B16512\
    .117;40200 B16512.74;40238 B16512.103;40834 B16512.75;37517 B16512.118;40200 B16512.78;40238 B\
    16512.105;40834 B16512.79;42902 B16512.119;44679 B16512.82;44701 B16512.107;44763 B16512.83;40\
    475 B16512.120;45812 B16512.86;45823 B16512.109;46102 B16512.87;43103 B16512.121;46895 B16512.\
    90;46926 B16512.111;47060 B16512.91;43103 B16512.122;46895 B16512.94;46926 B16512.113;47060 B1\
    6512.95;43531 B16512.123;47169 B16512.98;47185 B16512.115;47215 B16512.99"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14327 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-302491) 33554432, degreeTerms% "14327 1;14\
    329 -1;30386 -1;31939 -1;31983 -1;34604 -1;37517 -1;40200 -1;40238 -1;40834 -1;37539 -1;40\
    214 -1;40247 -1;40845 -1;42902 -1;44679 -1;44701 -1;44763 -1;40500 -1;45860 -1;45880 -1;46\
    112 -1;43103 -1;46895 -1;46926 -1;47060 -1;43126 -1;46909 -1;46936 -1;47074 -1;43531 -1;47\
    169 -1;47185 -1;47215 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14329 B16512.124;30386 B16512.125;31939 B16512.72;31983 B16512.102;34604 B16512.73;37517 B1651\
    2.117;40200 B16512.74;40238 B16512.103;40834 B16512.75;37539 B16512.126;40214 B16512.80;40247 \
    B16512.106;40845 B16512.81;42902 B16512.119;44679 B16512.82;44701 B16512.107;44763 B16512.83;4\
    0500 B16512.127;45860 B16512.88;45880 B16512.110;46112 B16512.89;43103 B16512.121;46895 B16512\
    .90;46926 B16512.111;47060 B16512.91;43126 B16512.128;46909 B16512.96;46936 B16512.114;47074 B\
    16512.97;43531 B16512.123;47169 B16512.98;47185 B16512.115;47215 B16512.99"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-302491) 33554432, degreeTerms% "14327 1;14\
    329 -1;30386 -1;31939 -1;31983 -1;34604 -1;37517 -1;40200 -1;40238 -1;40834 -1;37539 -1;40\
    214 -1;40247 -1;40845 -1;42902 -1;44679 -1;44701 -1;44763 -1;40500 -1;45860 -1;45880 -1;46\
    112 -1;43103 -1;46895 -1;46926 -1;47060 -1;43126 -1;46909 -1;46936 -1;47074 -1;43531 -1;47\
    169 -1;47185 -1;47215 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14327 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-56023) 33554432, degreeTerms% "14327 1;14328 -\
    1;38023 -1;44057 -1;44078 -1;45073 -1;40475 -1;45812 -1;45823 -1;46102 -1;40500 -2;45860 -2;45\
    880 -2;46112 -2;43103 -2;46895 -2;46926 -2;47060 -2;43126 -1;46909 -1;46936 -1;47074 -1;43531 \
    -1;47169 -1;47185 -1;47215 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14328 B16512.67;38023 B16512.129;44057 B16512.84;44078 B16512.108;45073 B16512.85;40475 B16512\
    .120;45812 B16512.86;45823 B16512.109;46102 B16512.87;40500 B16512.127;45860 B16512.88;45880 B\
    16512.110;46112 B16512.89;43103 B16512.121;46895 B16512.90;46926 B16512.111;47060 B16512.91;40\
    500 B16512.130;45860 B16512.92;45880 B16512.112;46112 B16512.93;43103 B16512.122;46895 B16512.\
    94;46926 B16512.113;47060 B16512.95;43126 B16512.128;46909 B16512.96;46936 B16512.114;47074 B1\
    6512.97;43531 B16512.123;47169 B16512.98;47185 B16512.115;47215 B16512.99"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16528


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14333 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1192781) 67108864, degreeTerms% "14333 1;14338 \
    -1;23422 -1;24099 -1;31930 -2;34594 -2;40201 -1;40835 -1;31940 -1;34605 -1;40202 -2;40836 -2;4\
    4680 -1;44764 -1;44058 -1;45074 -1;45817 -2;46103 -2;46896 -1;47061 -1;45861 -1;46113 -1;4689\
    7 -2;47062 -2;47170 -1;47216 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14338 B16512.67;23422 B16512.68;24099 B16512.69;31930 B16512.70;34594 B16512.71;31930 B16512.7\
    2;34594 B16512.73;40201 B16512.74;40835 B16512.75;31940 B16512.76;34605 B16512.77;40202 B16512\
    .78;40836 B16512.79;40202 B16512.80;40836 B16512.81;44680 B16512.82;44764 B16512.83;44058 B165\
    12.84;45074 B16512.85;45817 B16512.86;46103 B16512.87;45817 B16512.88;46103 B16512.89;46896 B1\
    6512.90;47061 B16512.91;45861 B16512.92;46113 B16512.93;46897 B16512.94;47062 B16512.95;46897 \
    B16512.96;47062 B16512.97;47170 B16512.98;47216 B16512.99"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14333 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-674643) 67108864, degreeTerms% "14333 1;14337 -\
    1;23440 -1;24099 -1;31969 -2;34594 -2;40239 -1;40835 -1;31984 -1;34605 -1;40240 -2;40836 -2;44\
    702 -1;44764 -1;44079 -1;45074 -1;45831 -2;46103 -2;46927 -1;47061 -1;45881 -1;46113 -1;46928 \
    -2;47062 -2;47186 -1;47216 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14337 B16512.67;23440 B16512.100;24099 B16512.69;31969 B16512.101;34594 B16512.71;31969 B16512\
    .102;34594 B16512.73;40239 B16512.103;40835 B16512.75;31984 B16512.104;34605 B16512.77;40240 B\
    16512.105;40836 B16512.79;40240 B16512.106;40836 B16512.81;44702 B16512.107;44764 B16512.83;44\
    079 B16512.108;45074 B16512.85;45831 B16512.109;46103 B16512.87;45831 B16512.110;46103 B16512.\
    89;46927 B16512.111;47061 B16512.91;45881 B16512.112;46113 B16512.93;46928 B16512.113;47062 B1\
    6512.95;46928 B16512.114;47062 B16512.97;47186 B16512.115;47216 B16512.99"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14333 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-589601) 67108864, degreeTerms% "14333 1;14336 -\
    1;30370 -1;31930 -1;31969 -1;34594 -1;37521 -1;40201 -1;40239 -1;40835 -1;37525 -1;40202 -1;40\
    240 -1;40836 -1;42905 -1;44680 -1;44702 -1;44764 -1;40482 -1;45817 -1;45831 -1;46103 -1;43106 \
    -1;46896 -1;46927 -1;47061 -1;43112 -1;46897 -1;46928 -1;47062 -1;43533 -1;47170 -1;47186 -1;4\
    7216 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14336 B16512.131;30370 B16512.116;31930 B16512.70;31969 B16512.101;34594 B16512.71;37521 B1651\
    2.117;40201 B16512.74;40239 B16512.103;40835 B16512.75;37525 B16512.118;40202 B16512.78;40240 \
    B16512.105;40836 B16512.79;42905 B16512.119;44680 B16512.82;44702 B16512.107;44764 B16512.83;4\
    0482 B16512.120;45817 B16512.86;45831 B16512.109;46103 B16512.87;43106 B16512.121;46896 B16512\
    .90;46927 B16512.111;47061 B16512.91;43112 B16512.122;46897 B16512.94;46928 B16512.113;47062 B\
    16512.95;43533 B16512.123;47170 B16512.98;47186 B16512.115;47216 B16512.99"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-589601) 67108864, degreeTerms% "14333 1;14336 -\
    1;30370 -1;31930 -1;31969 -1;34594 -1;37521 -1;40201 -1;40239 -1;40835 -1;37525 -1;40202 -1;40\
    240 -1;40836 -1;42905 -1;44680 -1;44702 -1;44764 -1;40482 -1;45817 -1;45831 -1;46103 -1;43106 \
    -1;46896 -1;46927 -1;47061 -1;43112 -1;46897 -1;46928 -1;47062 -1;43533 -1;47170 -1;47186 -1;4\
    7216 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14333 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-797959) 67108864, degreeTerms% "14333 1;14335 -\
    1;30387 -1;31940 -1;31984 -1;34605 -1;37525 -2;40202 -2;40240 -2;40836 -2;42905 -1;44680 -1;44\
    702 -1;44764 -1;40502 -1;45861 -1;45881 -1;46113 -1;43112 -2;46897 -2;46928 -2;47062 -2;43533 \
    -1;47170 -1;47186 -1;47216 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14335 B16512.67;30387 B16512.132;31940 B16512.76;31984 B16512.104;34605 B16512.77;37525 B16512\
    .118;40202 B16512.78;40240 B16512.105;40836 B16512.79;37525 B16512.126;40202 B16512.80;40240 B\
    16512.106;40836 B16512.81;42905 B16512.119;44680 B16512.82;44702 B16512.107;44764 B16512.83;40\
    502 B16512.130;45861 B16512.92;45881 B16512.112;46113 B16512.93;43112 B16512.122;46897 B16512.\
    94;46928 B16512.113;47062 B16512.95;43112 B16512.128;46897 B16512.96;46928 B16512.114;47062 B1\
    6512.97;43533 B16512.123;47170 B16512.98;47186 B16512.115;47216 B16512.99"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14333 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-424169) 33554432, degreeTerms% "14333 1;14334 -\
    1;38025 -1;44058 -1;44079 -1;45074 -1;40482 -2;45817 -2;45831 -2;46103 -2;43106 -1;46896 -1;46\
    927 -1;47061 -1;40502 -1;45861 -1;45881 -1;46113 -1;43112 -2;46897 -2;46928 -2;47062 -2;43533 \
    -1;47170 -1;47186 -1;47216 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14334 B16512.67;38025 B16512.129;44058 B16512.84;44079 B16512.108;45074 B16512.85;40482 B16512\
    .120;45817 B16512.86;45831 B16512.109;46103 B16512.87;40482 B16512.127;45817 B16512.88;45831 B\
    16512.110;46103 B16512.89;43106 B16512.121;46896 B16512.90;46927 B16512.111;47061 B16512.91;40\
    502 B16512.130;45861 B16512.92;45881 B16512.112;46113 B16512.93;43112 B16512.122;46897 B16512.\
    94;46928 B16512.113;47062 B16512.95;43112 B16512.128;46897 B16512.96;46928 B16512.114;47062 B1\
    6512.97;43533 B16512.123;47170 B16512.98;47186 B16512.115;47216 B16512.99"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14339 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1058475) 33554432, degreeTerms% "14339 1;14344 \
    -1;23423 -1;24100 -1;31931 -1;34596 -1;31941 -2;34607 -2;40204 -2;40837 -2;40216 -1;40847 -1;4\
    4682 -1;44765 -1;44051 -1;45066 -1;45816 -1;46104 -1;45854 -2;46114 -2;46898 -2;47063 -2;4691\
    0 -1;47075 -1;47171 -1;47217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14344 B16512.67;23423 B16512.68;24100 B16512.69;31931 B16512.70;34596 B16512.71;31941 B16512.7\
    2;34607 B16512.73;40204 B16512.74;40837 B16512.75;31941 B16512.76;34607 B16512.77;40204 B16512\
    .78;40837 B16512.79;40216 B16512.80;40847 B16512.81;44682 B16512.82;44765 B16512.83;44051 B165\
    12.84;45066 B16512.85;45816 B16512.86;46104 B16512.87;45854 B16512.88;46114 B16512.89;46898 B1\
    6512.90;47063 B16512.91;45854 B16512.92;46114 B16512.93;46898 B16512.94;47063 B16512.95;46910 \
    B16512.96;47075 B16512.97;47171 B16512.98;47217 B16512.99"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14339 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-676253) 67108864, degreeTerms% "14339 1;14343 -\
    1;23441 -1;24100 -1;31970 -1;34596 -1;31985 -2;34607 -2;40241 -2;40837 -2;40248 -1;40847 -1;44\
    703 -1;44765 -1;44073 -1;45066 -1;45829 -1;46104 -1;45875 -2;46114 -2;46929 -2;47063 -2;46937 \
    -1;47075 -1;47187 -1;47217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14343 B16512.67;23441 B16512.100;24100 B16512.69;31970 B16512.101;34596 B16512.71;31985 B16512\
    .102;34607 B16512.73;40241 B16512.103;40837 B16512.75;31985 B16512.104;34607 B16512.77;40241 B\
    16512.105;40837 B16512.79;40248 B16512.106;40847 B16512.81;44703 B16512.107;44765 B16512.83;44\
    073 B16512.108;45066 B16512.85;45829 B16512.109;46104 B16512.87;45875 B16512.110;46114 B16512.\
    89;46929 B16512.111;47063 B16512.91;45875 B16512.112;46114 B16512.93;46929 B16512.113;47063 B1\
    6512.95;46937 B16512.114;47075 B16512.97;47187 B16512.115;47217 B16512.99"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14339 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-105371) 8388608, degreeTerms% "14339 1;1434\
    2 -1;30371 -1;31931 -1;31970 -1;34596 -1;37526 -2;40204 -2;40241 -2;40837 -2;42908 -1;4468\
    2 -1;44703 -1;44765 -1;40478 -1;45816 -1;45829 -1;46104 -1;43109 -2;46898 -2;46929 -2;4706\
    3 -2;43535 -1;47171 -1;47187 -1;47217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14342 B16512.67;30371 B16512.116;31931 B16512.70;31970 B16512.101;34596 B16512.71;37526 B16512\
    .117;40204 B16512.74;40241 B16512.103;40837 B16512.75;37526 B16512.118;40204 B16512.78;40241 B\
    16512.105;40837 B16512.79;42908 B16512.119;44682 B16512.82;44703 B16512.107;44765 B16512.83;40\
    478 B16512.120;45816 B16512.86;45829 B16512.109;46104 B16512.87;43109 B16512.121;46898 B16512.\
    90;46929 B16512.111;47063 B16512.91;43109 B16512.122;46898 B16512.94;46929 B16512.113;47063 B1\
    6512.95;43535 B16512.123;47171 B16512.98;47187 B16512.115;47217 B16512.99"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14339 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-439391) 33554432, degreeTerms% "14339 1;14341 -\
    1;30388 -1;31941 -1;31985 -1;34607 -1;37526 -1;40204 -1;40241 -1;40837 -1;37540 -1;40216 -1;40\
    248 -1;40847 -1;42908 -1;44682 -1;44703 -1;44765 -1;40493 -1;45854 -1;45875 -1;46114 -1;43109 \
    -1;46898 -1;46929 -1;47063 -1;43122 -1;46910 -1;46937 -1;47075 -1;43535 -1;47171 -1;47187 -1;4\
    7217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14341 B16512.124;30388 B16512.125;31941 B16512.72;31985 B16512.102;34607 B16512.73;37526 B1651\
    2.117;40204 B16512.74;40241 B16512.103;40837 B16512.75;37540 B16512.126;40216 B16512.80;40248 \
    B16512.106;40847 B16512.81;42908 B16512.119;44682 B16512.82;44703 B16512.107;44765 B16512.83;4\
    0493 B16512.127;45854 B16512.88;45875 B16512.110;46114 B16512.89;43109 B16512.121;46898 B16512\
    .90;46929 B16512.111;47063 B16512.91;43122 B16512.128;46910 B16512.96;46937 B16512.114;47075 B\
    16512.97;43535 B16512.123;47171 B16512.98;47187 B16512.115;47217 B16512.99"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-439391) 33554432, degreeTerms% "14339 1;14\
    341 -1;30388 -1;31941 -1;31985 -1;34607 -1;37526 -1;40204 -1;40241 -1;40837 -1;37540 -1;40\
    216 -1;40248 -1;40847 -1;42908 -1;44682 -1;44703 -1;44765 -1;40493 -1;45854 -1;45875 -1;46\
    114 -1;43109 -1;46898 -1;46929 -1;47063 -1;43122 -1;46910 -1;46937 -1;47075 -1;43535 -1;47\
    171 -1;47187 -1;47217 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14339 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-444883) 33554432, degreeTerms% "14339 1;14340 \
    -1;38014 -1;44051 -1;44073 -1;45066 -1;40478 -1;45816 -1;45829 -1;46104 -1;40493 -2;45854 -2;4\
    5875 -2;46114 -2;43109 -2;46898 -2;46929 -2;47063 -2;43122 -1;46910 -1;46937 -1;47075 -1;4353\
    5 -1;47171 -1;47187 -1;47217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14340 B16512.67;38014 B16512.129;44051 B16512.84;44073 B16512.108;45066 B16512.85;40478 B16512\
    .120;45816 B16512.86;45829 B16512.109;46104 B16512.87;40493 B16512.127;45854 B16512.88;45875 B\
    16512.110;46114 B16512.89;43109 B16512.121;46898 B16512.90;46929 B16512.111;47063 B16512.91;40\
    493 B16512.130;45854 B16512.92;45875 B16512.112;46114 B16512.93;43109 B16512.122;46898 B16512.\
    94;46929 B16512.113;47063 B16512.95;43122 B16512.128;46910 B16512.96;46937 B16512.114;47075 B1\
    6512.97;43535 B16512.123;47171 B16512.98;47187 B16512.115;47217 B16512.99"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14345 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (10811) 67108864, degreeTerms% "14345 1;1434\
    9 -1;23425 -1;24101 -1;31933 -1;34597 -1;31947 -2;34608 -2;40205 -2;40838 -2;40218 -1;4084\
    8 -1;44683 -1;44766 -1;44062 -1;45075 -1;45813 -1;46105 -1;45865 -2;46115 -2;46899 -2;4706\
    4 -2;46912 -1;47076 -1;47175 -1;47218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14349 B16512.133;23425 B16512.68;24101 B16512.69;31933 B16512.70;34597 B16512.71;31947 B16512.\
    72;34608 B16512.73;40205 B16512.74;40838 B16512.75;31947 B16512.76;34608 B16512.77;40205 B1651\
    2.78;40838 B16512.79;40218 B16512.80;40848 B16512.81;44683 B16512.82;44766 B16512.83;44062 B16\
    512.84;45075 B16512.85;45813 B16512.86;46105 B16512.87;45865 B16512.88;46115 B16512.89;46899 B\
    16512.90;47064 B16512.91;45865 B16512.92;46115 B16512.93;46899 B16512.94;47064 B16512.95;4691\
    2 B16512.96;47076 B16512.97;47175 B16512.98;47218 B16512.99"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (10811) 67108864, degreeTerms% "14345 1;1434\
    9 -1;23425 -1;24101 -1;31933 -1;34597 -1;31947 -2;34608 -2;40205 -2;40838 -2;40218 -1;4084\
    8 -1;44683 -1;44766 -1;44062 -1;45075 -1;45813 -1;46105 -1;45865 -2;46115 -2;46899 -2;4706\
    4 -2;46912 -1;47076 -1;47175 -1;47218 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14345 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-120787) 4194304, degreeTerms% "14345 1;14348 -\
    1;30367 -1;31933 -2;34597 -1;37518 -2;40205 -4;40838 -2;42903 -1;44683 -2;44766 -1;40476 -1;45\
    813 -2;46105 -1;43104 -2;46899 -4;47064 -2;43532 -1;47175 -2;47218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14348 B16512.67;30367 B16512.116;31933 B16512.70;31933 B16512.101;34597 B16512.71;37518 B16512\
    .117;40205 B16512.74;40205 B16512.103;40838 B16512.75;37518 B16512.118;40205 B16512.78;40205 B\
    16512.105;40838 B16512.79;42903 B16512.119;44683 B16512.82;44683 B16512.107;44766 B16512.83;40\
    476 B16512.120;45813 B16512.86;45813 B16512.109;46105 B16512.87;43104 B16512.121;46899 B16512.\
    90;46899 B16512.111;47064 B16512.91;43104 B16512.122;46899 B16512.94;46899 B16512.113;47064 B1\
    6512.95;43532 B16512.123;47175 B16512.98;47175 B16512.115;47218 B16512.99"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14345 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-183671) 67108864, degreeTerms% "14345 1;14347 \
    -1;30389 -1;31947 -2;34608 -1;37518 -1;40205 -2;40838 -1;37541 -1;40218 -2;40848 -1;42903 -1;4\
    4683 -2;44766 -1;40501 -1;45865 -2;46115 -1;43104 -1;46899 -2;47064 -1;43127 -1;46912 -2;4707\
    6 -1;43532 -1;47175 -2;47218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14347 B16512.124;30389 B16512.125;31947 B16512.72;31947 B16512.102;34608 B16512.73;37518 B1651\
    2.117;40205 B16512.74;40205 B16512.103;40838 B16512.75;37541 B16512.126;40218 B16512.80;40218 \
    B16512.106;40848 B16512.81;42903 B16512.119;44683 B16512.82;44683 B16512.107;44766 B16512.83;4\
    0501 B16512.127;45865 B16512.88;45865 B16512.110;46115 B16512.89;43104 B16512.121;46899 B16512\
    .90;46899 B16512.111;47064 B16512.91;43127 B16512.128;46912 B16512.96;46912 B16512.114;47076 B\
    16512.97;43532 B16512.123;47175 B16512.98;47175 B16512.115;47218 B16512.99"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16544


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14345 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-183671) 67108864, degreeTerms% "14345 1;14347 -\
    1;30389 -1;31947 -2;34608 -1;37518 -1;40205 -2;40838 -1;37541 -1;40218 -2;40848 -1;42903 -1;44\
    683 -2;44766 -1;40501 -1;45865 -2;46115 -1;43104 -1;46899 -2;47064 -1;43127 -1;46912 -2;47076 \
    -1;43532 -1;47175 -2;47218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14347 B16512.124;30389 B16512.125;31947 B16512.72;31947 B16512.102;34608 B16512.73;37518 B1651\
    2.117;40205 B16512.74;40205 B16512.103;40838 B16512.75;37541 B16512.126;40218 B16512.80;40218 \
    B16512.106;40848 B16512.81;42903 B16512.119;44683 B16512.82;44683 B16512.107;44766 B16512.83;4\
    0501 B16512.127;45865 B16512.88;45865 B16512.110;46115 B16512.89;43104 B16512.121;46899 B16512\
    .90;46899 B16512.111;47064 B16512.91;43127 B16512.128;46912 B16512.96;46912 B16512.114;47076 B\
    16512.97;43532 B16512.123;47175 B16512.98;47175 B16512.115;47218 B16512.99"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14345 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-593537) 16777216, degreeTerms% "14345 1;14346 -\
    1;38024 -1;44062 -2;45075 -1;40476 -1;45813 -2;46105 -1;40501 -2;45865 -4;46115 -2;43104 -2;46\
    899 -4;47064 -2;43127 -1;46912 -2;47076 -1;43532 -1;47175 -2;47218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14346 B16512.67;38024 B16512.129;44062 B16512.84;44062 B16512.108;45075 B16512.85;40476 B16512\
    .120;45813 B16512.86;45813 B16512.109;46105 B16512.87;40501 B16512.127;45865 B16512.88;45865 B\
    16512.110;46115 B16512.89;43104 B16512.121;46899 B16512.90;46899 B16512.111;47064 B16512.91;40\
    501 B16512.130;45865 B16512.92;45865 B16512.112;46115 B16512.93;43104 B16512.122;46899 B16512.\
    94;46899 B16512.113;47064 B16512.95;43127 B16512.128;46912 B16512.96;46912 B16512.114;47076 B1\
    6512.97;43532 B16512.123;47175 B16512.98;47175 B16512.115;47218 B16512.99"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14350 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-115403) 16777216, degreeTerms% "14350 1;14354 -\
    1;23426 -1;24102 -1;31936 -1;34598 -2;31943 -1;40206 -1;40839 -1;31948 -1;34609 -1;40207 -1;40\
    840 -2;40217 -1;44684 -1;44767 -1;44063 -1;45076 -1;45821 -1;46106 -2;45827 -1;46900 -1;47065 \
    -1;45866 -1;46116 -1;46901 -1;47066 -2;46911 -1;47176 -1;47219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14354 B16512.134;23426 B16512.68;24102 B16512.69;31936 B16512.70;34598 B16512.71;31943 B16512.\
    72;34598 B16512.135;40206 B16512.74;40839 B16512.75;31948 B16512.76;34609 B16512.77;40207 B165\
    12.78;40840 B16512.79;40217 B16512.80;40840 B16512.136;44684 B16512.82;44767 B16512.83;44063 B\
    16512.84;45076 B16512.85;45821 B16512.86;46106 B16512.87;45827 B16512.88;46106 B16512.137;4690\
    0 B16512.90;47065 B16512.91;45866 B16512.92;46116 B16512.93;46901 B16512.94;47066 B16512.95;46\
    911 B16512.96;47066 B16512.138;47176 B16512.98;47219 B16512.99"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14350 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-115403) 16777216, degreeTerms% "14350 1;14354 -\
    1;23426 -1;24102 -1;31943 -1;34598 -2;31936 -1;40206 -1;40839 -1;31948 -1;34609 -1;40217 -1;40\
    840 -2;40207 -1;44684 -1;44767 -1;44063 -1;45076 -1;45827 -1;46106 -2;45821 -1;46900 -1;47065 \
    -1;45866 -1;46116 -1;46911 -1;47066 -2;46901 -1;47176 -1;47219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14354 B16512.134;23426 B16512.68;24102 B16512.69;31936 B16512.70;34598 B16512.71;31943 B16512.\
    72;34598 B16512.135;40206 B16512.74;40839 B16512.75;31948 B16512.76;34609 B16512.77;40207 B165\
    12.78;40840 B16512.79;40217 B16512.80;40840 B16512.136;44684 B16512.82;44767 B16512.83;44063 B\
    16512.84;45076 B16512.85;45821 B16512.86;46106 B16512.87;45827 B16512.88;46106 B16512.137;4690\
    0 B16512.90;47065 B16512.91;45866 B16512.92;46116 B16512.93;46901 B16512.94;47066 B16512.95;46\
    911 B16512.96;47066 B16512.138;47176 B16512.98;47219 B16512.99"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14350 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-182419) 33554432, degreeTerms% "14350 1;14353 -\
    1;30372 -1;31936 -1;31943 -1;34598 -1;37522 -1;40206 -2;40839 -1;37527 -1;40207 -1;40217 -1;40\
    840 -1;42906 -1;44684 -2;44767 -1;40483 -1;45821 -1;45827 -1;46106 -1;43107 -1;46900 -2;47065 \
    -1;43113 -1;46901 -1;46911 -1;47066 -1;43534 -1;47176 -2;47219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14353 B16512.134;30372 B16512.116;31936 B16512.70;31943 B16512.101;34598 B16512.71;37522 B1651\
    2.117;40206 B16512.74;40206 B16512.139;40839 B16512.75;37527 B16512.118;40207 B16512.78;40217 \
    B16512.105;40840 B16512.79;42906 B16512.119;44684 B16512.82;44684 B16512.140;44767 B16512.83;4\
    0483 B16512.120;45821 B16512.86;45827 B16512.109;46106 B16512.87;43107 B16512.121;46900 B16512\
    .90;46900 B16512.141;47065 B16512.91;43113 B16512.122;46901 B16512.94;46911 B16512.113;47066 B\
    16512.95;43534 B16512.123;47176 B16512.98;47176 B16512.142;47219 B16512.99"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14350 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-182419) 33554432, degreeTerms% "14350 1;14353 -\
    1;30372 -1;31943 -1;31936 -1;34598 -1;37522 -1;40206 -2;40839 -1;37527 -1;40217 -1;40207 -1;40\
    840 -1;42906 -1;44684 -2;44767 -1;40483 -1;45827 -1;45821 -1;46106 -1;43107 -1;46900 -2;47065 \
    -1;43113 -1;46911 -1;46901 -1;47066 -1;43534 -1;47176 -2;47219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14353 B16512.134;30372 B16512.116;31936 B16512.70;31943 B16512.101;34598 B16512.71;37522 B1651\
    2.117;40206 B16512.74;40206 B16512.139;40839 B16512.75;37527 B16512.118;40207 B16512.78;40217 \
    B16512.105;40840 B16512.79;42906 B16512.119;44684 B16512.82;44684 B16512.140;44767 B16512.83;4\
    0483 B16512.120;45821 B16512.86;45827 B16512.109;46106 B16512.87;43107 B16512.121;46900 B16512\
    .90;46900 B16512.141;47065 B16512.91;43113 B16512.122;46901 B16512.94;46911 B16512.113;47066 B\
    16512.95;43534 B16512.123;47176 B16512.98;47176 B16512.142;47219 B16512.99"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14350 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1290153) 67108864, degreeTerms% "14350 1;14352 \
    -1;30390 -1;31948 -2;34609 -1;37527 -2;40207 -2;40217 -2;40840 -2;42906 -1;44684 -2;44767 -1;4\
    0503 -1;45866 -2;46116 -1;43113 -2;46901 -2;46911 -2;47066 -2;43534 -1;47176 -2;47219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14352 B16512.67;30390 B16512.132;31948 B16512.76;31948 B16512.143;34609 B16512.77;37527 B16512\
    .118;40207 B16512.78;40217 B16512.105;40840 B16512.79;37527 B16512.144;40217 B16512.80;40207 B\
    16512.106;40840 B16512.136;42906 B16512.119;44684 B16512.82;44684 B16512.140;44767 B16512.83;4\
    0503 B16512.130;45866 B16512.92;45866 B16512.145;46116 B16512.93;43113 B16512.122;46901 B16512\
    .94;46911 B16512.113;47066 B16512.95;43113 B16512.146;46911 B16512.96;46901 B16512.114;47066 B\
    16512.138;43534 B16512.123;47176 B16512.98;47176 B16512.142;47219 B16512.99"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14350 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-55295) 2097152, degreeTerms% "14350 1;14351 -1;\
    38026 -1;44063 -2;45076 -1;40483 -2;45821 -2;45827 -2;46106 -2;43107 -1;46900 -2;47065 -1;4050\
    3 -1;45866 -2;46116 -1;43113 -2;46901 -2;46911 -2;47066 -2;43534 -1;47176 -2;47219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14351 B16512.67;38026 B16512.129;44063 B16512.84;44063 B16512.147;45076 B16512.85;40483 B16512\
    .120;45821 B16512.86;45827 B16512.109;46106 B16512.87;40483 B16512.148;45827 B16512.88;45821 B\
    16512.110;46106 B16512.137;43107 B16512.121;46900 B16512.90;46900 B16512.141;47065 B16512.91;4\
    0503 B16512.130;45866 B16512.92;45866 B16512.145;46116 B16512.93;43113 B16512.122;46901 B16512\
    .94;46911 B16512.113;47066 B16512.95;43113 B16512.146;46911 B16512.96;46901 B16512.114;47066 B\
    16512.138;43534 B16512.123;47176 B16512.98;47176 B16512.142;47219 B16512.99"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14355 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1552615) 67108864, degreeTerms% "14355 1;14360 \
    -1;23427 -1;24103 -1;31937 -1;34600 -1;31949 -2;34611 -2;40208 -2;40841 -2;40219 -1;40850 -1;4\
    4685 -1;44768 -1;44060 -1;45069 -1;45819 -1;46107 -1;45863 -2;46117 -2;46902 -2;47067 -2;4691\
    3 -1;47077 -1;47177 -1;47220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14360 B16512.67;23427 B16512.68;24103 B16512.69;31937 B16512.70;34600 B16512.71;31949 B16512.7\
    2;34611 B16512.73;40208 B16512.74;40841 B16512.75;31949 B16512.76;34611 B16512.77;40208 B16512\
    .78;40841 B16512.79;40219 B16512.80;40850 B16512.81;44685 B16512.82;44768 B16512.83;44060 B165\
    12.84;45069 B16512.149;45819 B16512.86;46107 B16512.87;45863 B16512.88;46117 B16512.89;46902 B\
    16512.90;47067 B16512.91;45863 B16512.92;46117 B16512.93;46902 B16512.94;47067 B16512.95;4691\
    3 B16512.96;47077 B16512.97;47177 B16512.98;47220 B16512.99"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14355 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1300233) 67108864, degreeTerms% "14355 1;14359 \
    -1;23432 -1;24103 -1;31953 -1;34600 -1;31956 -2;34611 -2;40232 -2;40841 -2;40233 -1;40850 -1;4\
    4697 -1;44768 -1;44055 -1;45069 -1;45826 -1;46107 -1;45858 -2;46117 -2;46919 -2;47067 -2;4692\
    0 -1;47077 -1;47182 -1;47220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14359 B16512.67;23432 B16512.100;24103 B16512.69;31953 B16512.101;34600 B16512.71;31956 B16512\
    .102;34611 B16512.73;40232 B16512.103;40841 B16512.75;31956 B16512.104;34611 B16512.77;40232 B\
    16512.105;40841 B16512.79;40233 B16512.106;40850 B16512.81;44697 B16512.107;44768 B16512.83;44\
    055 B16512.108;45069 B16512.149;45826 B16512.109;46107 B16512.87;45858 B16512.110;46117 B16512\
    .89;46919 B16512.111;47067 B16512.91;45858 B16512.112;46117 B16512.93;46919 B16512.113;47067 B\
    16512.95;46920 B16512.114;47077 B16512.97;47182 B16512.115;47220 B16512.99"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14355 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1189801) 67108864, degreeTerms% "14355 1;1\
    4358 -1;30373 -1;31937 -1;31953 -1;34600 -1;37528 -2;40208 -2;40232 -2;40841 -2;42909 -1;4\
    4685 -1;44697 -1;44768 -1;40479 -1;45819 -1;45826 -1;46107 -1;43110 -2;46902 -2;46919 -2;4\
    7067 -2;43536 -1;47177 -1;47182 -1;47220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14358 B16512.67;30373 B16512.116;31937 B16512.70;31953 B16512.101;34600 B16512.71;37528 B16512\
    .117;40208 B16512.74;40232 B16512.103;40841 B16512.75;37528 B16512.118;40208 B16512.78;40232 B\
    16512.105;40841 B16512.79;42909 B16512.119;44685 B16512.82;44697 B16512.107;44768 B16512.83;40\
    479 B16512.120;45819 B16512.86;45826 B16512.109;46107 B16512.87;43110 B16512.121;46902 B16512.\
    90;46919 B16512.111;47067 B16512.91;43110 B16512.122;46902 B16512.94;46919 B16512.113;47067 B1\
    6512.95;43536 B16512.123;47177 B16512.98;47182 B16512.115;47220 B16512.99"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14355 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-92215) 4194304, degreeTerms% "14355 1;1435\
    7 -1;30391 -1;31949 -1;31956 -1;34611 -1;37528 -1;40208 -1;40232 -1;40841 -1;37542 -1;4021\
    9 -1;40233 -1;40850 -1;42909 -1;44685 -1;44697 -1;44768 -1;40494 -1;45863 -1;45858 -1;4611\
    7 -1;43110 -1;46902 -1;46919 -1;47067 -1;43123 -1;46913 -1;46920 -1;47077 -1;43536 -1;4717\
    7 -1;47182 -1;47220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14357 B16512.124;30391 B16512.125;31949 B16512.72;31956 B16512.102;34611 B16512.73;37528 B1651\
    2.117;40208 B16512.74;40232 B16512.103;40841 B16512.75;37542 B16512.126;40219 B16512.80;40233 \
    B16512.106;40850 B16512.81;42909 B16512.119;44685 B16512.82;44697 B16512.107;44768 B16512.83;4\
    0494 B16512.148;45863 B16512.88;45858 B16512.110;46117 B16512.89;43110 B16512.121;46902 B16512\
    .90;46919 B16512.111;47067 B16512.91;43123 B16512.146;46913 B16512.96;46920 B16512.114;47077 B\
    16512.97;43536 B16512.123;47177 B16512.98;47182 B16512.115;47220 B16512.99"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-92215) 4194304, degreeTerms% "14355 1;1435\
    7 -1;30391 -1;31949 -1;31956 -1;34611 -1;37528 -1;40208 -1;40232 -1;40841 -1;37542 -1;4021\
    9 -1;40233 -1;40850 -1;42909 -1;44685 -1;44697 -1;44768 -1;40494 -1;45863 -1;45858 -1;4611\
    7 -1;43110 -1;46902 -1;46919 -1;47067 -1;43123 -1;46913 -1;46920 -1;47077 -1;43536 -1;4717\
    7 -1;47182 -1;47220 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14355 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-859279) 33554432, degreeTerms% "14355 1;14356 \
    -1;38015 -1;44060 -1;44055 -1;45069 -1;40479 -1;45819 -1;45826 -1;46107 -1;40494 -2;45863 -2;4\
    5858 -2;46117 -2;43110 -2;46902 -2;46919 -2;47067 -2;43123 -1;46913 -1;46920 -1;47077 -1;4353\
    6 -1;47177 -1;47182 -1;47220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14356 B16512.67;38015 B16512.150;44060 B16512.84;44055 B16512.108;45069 B16512.149;40479 B1651\
    2.120;45819 B16512.86;45826 B16512.109;46107 B16512.87;40494 B16512.148;45863 B16512.88;45858 \
    B16512.110;46117 B16512.89;43110 B16512.121;46902 B16512.90;46919 B16512.111;47067 B16512.91;4\
    0494 B16512.151;45863 B16512.92;45858 B16512.112;46117 B16512.93;43110 B16512.122;46902 B16512\
    .94;46919 B16512.113;47067 B16512.95;43123 B16512.146;46913 B16512.96;46920 B16512.114;47077 B\
    16512.97;43536 B16512.123;47177 B16512.98;47182 B16512.115;47220 B16512.99"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14361 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-749615) 67108864, degreeTerms% "14361 1;14\
    367 -1;23428 -1;24104 -1;31934 -1;34601 -1;31944 -1;34612 -1;40209 -1;40842 -1;31950 -1;34\
    615 -1;40210 -1;40843 -1;40221 -1;40852 -1;44686 -1;44769 -1;44064 -1;45078 -1;45814 -1;46\
    110 -1;45837 -1;46120 -1;46906 -1;47071 -1;45867 -1;46122 -1;46907 -1;47072 -1;46917 -1;47\
    081 -1;47178 -1;47221 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14367 B16512.67;23428 B16512.68;24104 B16512.69;31934 B16512.70;34601 B16512.71;31944 B16512.7\
    2;34612 B16512.73;40209 B16512.74;40842 B16512.75;31950 B16512.76;34615 B16512.77;40210 B16512\
    .78;40843 B16512.79;40221 B16512.80;40852 B16512.81;44686 B16512.82;44769 B16512.83;44064 B165\
    12.84;45078 B16512.85;45814 B16512.86;46110 B16512.87;45837 B16512.88;46120 B16512.89;46906 B1\
    6512.90;47071 B16512.91;45867 B16512.92;46122 B16512.93;46907 B16512.94;47072 B16512.95;46917 \
    B16512.96;47081 B16512.97;47178 B16512.98;47221 B16512.99"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14361 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-719059) 67108864, degreeTerms% "14361 1;14\
    366 -1;23442 -1;24104 -1;31967 -1;34601 -1;31975 -1;34612 -1;40242 -1;40842 -1;31986 -1;34\
    615 -1;40243 -1;40843 -1;40250 -1;40852 -1;44704 -1;44769 -1;44080 -1;45078 -1;45824 -1;46\
    110 -1;45842 -1;46120 -1;46933 -1;47071 -1;45882 -1;46122 -1;46934 -1;47072 -1;46941 -1;47\
    081 -1;47188 -1;47221 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14366 B16512.67;23442 B16512.100;24104 B16512.69;31967 B16512.101;34601 B16512.71;31975 B16512\
    .102;34612 B16512.73;40242 B16512.103;40842 B16512.75;31986 B16512.104;34615 B16512.77;40243 B\
    16512.105;40843 B16512.79;40250 B16512.106;40852 B16512.81;44704 B16512.107;44769 B16512.83;44\
    080 B16512.108;45078 B16512.85;45824 B16512.109;46110 B16512.87;45842 B16512.110;46120 B16512.\
    89;46933 B16512.111;47071 B16512.91;45882 B16512.112;46122 B16512.93;46934 B16512.113;47072 B1\
    6512.95;46941 B16512.114;47081 B16512.97;47188 B16512.115;47221 B16512.99"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16560


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14361 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-897081) 67108864, degreeTerms% "14361 1;14365 -\
    1;30368 -1;31934 -1;31967 -1;34601 -1;37512 -1;40209 -1;40242 -1;40842 -1;37519 -1;40210 -1;40\
    243 -1;40843 -1;42897 -1;44686 -1;44704 -1;44769 -1;40468 -1;45814 -1;45824 -1;46110 -1;43089 \
    -1;46906 -1;46933 -1;47071 -1;43095 -1;46907 -1;46934 -1;47072 -1;43528 -1;47178 -1;47188 -1;4\
    7221 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14365 B16512.67;30368 B16512.116;31934 B16512.70;31967 B16512.101;34601 B16512.71;37512 B16512\
    .117;40209 B16512.74;40242 B16512.103;40842 B16512.75;37519 B16512.118;40210 B16512.78;40243 B\
    16512.105;40843 B16512.79;42897 B16512.119;44686 B16512.82;44704 B16512.107;44769 B16512.83;40\
    468 B16512.120;45814 B16512.86;45824 B16512.109;46110 B16512.87;43089 B16512.121;46906 B16512.\
    90;46933 B16512.111;47071 B16512.91;43095 B16512.122;46907 B16512.94;46934 B16512.113;47072 B1\
    6512.95;43528 B16512.123;47178 B16512.98;47188 B16512.115;47221 B16512.99"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14361 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-392175) 33554432, degreeTerms% "14361 1;14364 -\
    1;30378 -1;31944 -1;31975 -1;34612 -1;37512 -1;40209 -1;40242 -1;40842 -1;37533 -1;40221 -1;40\
    250 -1;40852 -1;42897 -1;44686 -1;44704 -1;44769 -1;40473 -1;45837 -1;45842 -1;46120 -1;43089 \
    -1;46906 -1;46933 -1;47071 -1;43102 -1;46917 -1;46941 -1;47081 -1;43528 -1;47178 -1;47188 -1;4\
    7221 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14364 B16512.67;30378 B16512.125;31944 B16512.72;31975 B16512.102;34612 B16512.73;37512 B16512\
    .117;40209 B16512.74;40242 B16512.103;40842 B16512.75;37533 B16512.126;40221 B16512.80;40250 B\
    16512.106;40852 B16512.81;42897 B16512.119;44686 B16512.82;44704 B16512.107;44769 B16512.83;40\
    473 B16512.127;45837 B16512.88;45842 B16512.110;46120 B16512.89;43089 B16512.121;46906 B16512.\
    90;46933 B16512.111;47071 B16512.91;43102 B16512.128;46917 B16512.96;46941 B16512.114;47081 B1\
    6512.97;43528 B16512.123;47178 B16512.98;47188 B16512.115;47221 B16512.99"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14361 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-794963) 67108864, degreeTerms% "14361 1;14363 -\
    1;30392 -1;31950 -1;31986 -1;34615 -1;37519 -1;40210 -1;40243 -1;40843 -1;37533 -1;40221 -1;40\
    250 -1;40852 -1;42897 -1;44686 -1;44704 -1;44769 -1;40499 -1;45867 -1;45882 -1;46122 -1;43095 \
    -1;46907 -1;46934 -1;47072 -1;43102 -1;46917 -1;46941 -1;47081 -1;43528 -1;47178 -1;47188 -1;4\
    7221 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14363 B16512.67;30392 B16512.132;31950 B16512.76;31986 B16512.104;34615 B16512.77;37519 B16512\
    .118;40210 B16512.78;40243 B16512.105;40843 B16512.79;37533 B16512.126;40221 B16512.80;40250 B\
    16512.106;40852 B16512.81;42897 B16512.119;44686 B16512.82;44704 B16512.107;44769 B16512.83;40\
    499 B16512.130;45867 B16512.92;45882 B16512.112;46122 B16512.93;43095 B16512.122;46907 B16512.\
    94;46934 B16512.113;47072 B16512.95;43102 B16512.128;46917 B16512.96;46941 B16512.114;47081 B1\
    6512.97;43528 B16512.123;47178 B16512.98;47188 B16512.115;47221 B16512.99"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14361 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-880437) 67108864, degreeTerms% "14361 1;14362 -\
    1;38021 -1;44064 -1;44080 -1;45078 -1;40468 -1;45814 -1;45824 -1;46110 -1;40473 -1;45837 -1;45\
    842 -1;46120 -1;43089 -1;46906 -1;46933 -1;47071 -1;40499 -1;45867 -1;45882 -1;46122 -1;43095 \
    -1;46907 -1;46934 -1;47072 -1;43102 -1;46917 -1;46941 -1;47081 -1;43528 -1;47178 -1;47188 -1;4\
    7221 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14362 B16512.67;38021 B16512.129;44064 B16512.84;44080 B16512.108;45078 B16512.85;40468 B16512\
    .120;45814 B16512.86;45824 B16512.109;46110 B16512.87;40473 B16512.127;45837 B16512.88;45842 B\
    16512.110;46120 B16512.89;43089 B16512.121;46906 B16512.90;46933 B16512.111;47071 B16512.91;40\
    499 B16512.130;45867 B16512.92;45882 B16512.112;46122 B16512.93;43095 B16512.122;46907 B16512.\
    94;46934 B16512.113;47072 B16512.95;43102 B16512.128;46917 B16512.96;46941 B16512.114;47081 B1\
    6512.97;43528 B16512.123;47178 B16512.98;47188 B16512.115;47221 B16512.99"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14368 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-689887) 67108864, degreeTerms% "14368 1;14373 -\
    1;23429 -1;24105 -1;31938 -1;34603 -1;31945 -2;34613 -2;40212 -2;40844 -2;40220 -1;40851 -1;44\
    688 -1;44770 -1;44065 -1;45079 -1;45822 -1;46111 -1;45838 -2;46121 -2;46908 -2;47073 -2;46916 \
    -1;47080 -1;47179 -1;47222 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14373 B16512.67;23429 B16512.68;24105 B16512.69;31938 B16512.70;34603 B16512.71;31945 B16512.7\
    2;34613 B16512.73;40212 B16512.74;40844 B16512.75;31945 B16512.76;34613 B16512.77;40212 B16512\
    .78;40844 B16512.79;40220 B16512.80;40851 B16512.81;44688 B16512.82;44770 B16512.83;44065 B165\
    12.84;45079 B16512.85;45822 B16512.86;46111 B16512.87;45838 B16512.152;46121 B16512.89;46908 B\
    16512.90;47073 B16512.91;45838 B16512.153;46121 B16512.93;46908 B16512.94;47073 B16512.95;4691\
    6 B16512.96;47080 B16512.97;47179 B16512.98;47222 B16512.99"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14368 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-147997) 8388608, degreeTerms% "14368 1;1437\
    2 -1;23443 -1;24105 -1;31971 -1;34603 -1;31976 -2;34613 -2;40245 -2;40844 -2;40249 -1;4085\
    1 -1;44706 -1;44770 -1;44081 -1;45079 -1;45832 -1;46111 -1;45843 -2;46121 -2;46935 -2;4707\
    3 -2;46940 -1;47080 -1;47189 -1;47222 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14372 B16512.67;23443 B16512.100;24105 B16512.69;31971 B16512.101;34603 B16512.71;31976 B16512\
    .154;34613 B16512.73;40245 B16512.103;40844 B16512.75;31976 B16512.143;34613 B16512.77;40245 B\
    16512.105;40844 B16512.79;40249 B16512.106;40851 B16512.81;44706 B16512.107;44770 B16512.83;44\
    081 B16512.108;45079 B16512.85;45832 B16512.109;46111 B16512.87;45843 B16512.155;46121 B16512.\
    89;46935 B16512.111;47073 B16512.91;45843 B16512.145;46121 B16512.93;46935 B16512.113;47073 B1\
    6512.95;46940 B16512.114;47080 B16512.97;47189 B16512.115;47222 B16512.99"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14368 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-265709) 67108864, degreeTerms% "14368 1;14371 -\
    1;30374 -1;31938 -1;31971 -1;34603 -1;37523 -2;40212 -2;40245 -2;40844 -2;42899 -1;44688 -1;44\
    706 -1;44770 -1;40481 -1;45822 -1;45832 -1;46111 -1;43098 -2;46908 -2;46935 -2;47073 -2;43529 \
    -1;47179 -1;47189 -1;47222 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14371 B16512.67;30374 B16512.116;31938 B16512.70;31971 B16512.101;34603 B16512.71;37523 B16512\
    .117;40212 B16512.74;40245 B16512.103;40844 B16512.75;37523 B16512.118;40212 B16512.78;40245 B\
    16512.105;40844 B16512.79;42899 B16512.156;44688 B16512.82;44706 B16512.107;44770 B16512.83;40\
    481 B16512.120;45822 B16512.86;45832 B16512.109;46111 B16512.87;43098 B16512.157;46908 B16512.\
    90;46935 B16512.111;47073 B16512.91;43098 B16512.158;46908 B16512.94;46935 B16512.113;47073 B1\
    6512.95;43529 B16512.159;47179 B16512.98;47189 B16512.115;47222 B16512.99"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14368 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-594245) 67108864, degreeTerms% "14368 1;14370 -\
    1;30379 -1;31945 -1;31976 -1;34613 -1;37523 -1;40212 -1;40245 -1;40844 -1;37515 -1;40220 -1;40\
    249 -1;40851 -1;42899 -1;44688 -1;44706 -1;44770 -1;40474 -1;45838 -1;45843 -1;46121 -1;43098 \
    -1;46908 -1;46935 -1;47073 -1;43093 -1;46916 -1;46940 -1;47080 -1;43529 -1;47179 -1;47189 -1;4\
    7222 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14370 B16512.124;30379 B16512.160;31945 B16512.72;31976 B16512.154;34613 B16512.73;37523 B1651\
    2.117;40212 B16512.74;40245 B16512.103;40844 B16512.75;37515 B16512.126;40220 B16512.80;40249 \
    B16512.106;40851 B16512.81;42899 B16512.156;44688 B16512.82;44706 B16512.107;44770 B16512.83;4\
    0474 B16512.161;45838 B16512.152;45843 B16512.155;46121 B16512.89;43098 B16512.157;46908 B1651\
    2.90;46935 B16512.111;47073 B16512.91;43093 B16512.128;46916 B16512.96;46940 B16512.114;47080 \
    B16512.97;43529 B16512.159;47179 B16512.98;47189 B16512.115;47222 B16512.99"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-594245) 67108864, degreeTerms% "14368 1;14370 -\
    1;30379 -1;31945 -1;31976 -1;34613 -1;37523 -1;40212 -1;40245 -1;40844 -1;37515 -1;40220 -1;40\
    249 -1;40851 -1;42899 -1;44688 -1;44706 -1;44770 -1;40474 -1;45838 -1;45843 -1;46121 -1;43098 \
    -1;46908 -1;46935 -1;47073 -1;43093 -1;46916 -1;46940 -1;47080 -1;43529 -1;47179 -1;47189 -1;4\
    7222 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14368 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-544945) 33554432, degreeTerms% "14368 1;14369 -\
    1;38022 -1;44065 -1;44081 -1;45079 -1;40481 -1;45822 -1;45832 -1;46111 -1;40474 -2;45838 -2;45\
    843 -2;46121 -2;43098 -2;46908 -2;46935 -2;47073 -2;43093 -1;46916 -1;46940 -1;47080 -1;43529 \
    -1;47179 -1;47189 -1;47222 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14369 B16512.67;38022 B16512.162;44065 B16512.84;44081 B16512.108;45079 B16512.85;40481 B16512\
    .120;45822 B16512.86;45832 B16512.109;46111 B16512.87;40474 B16512.161;45838 B16512.152;45843 \
    B16512.155;46121 B16512.89;43098 B16512.157;46908 B16512.90;46935 B16512.111;47073 B16512.91;4\
    0474 B16512.163;45838 B16512.153;45843 B16512.145;46121 B16512.93;43098 B16512.158;46908 B1651\
    2.94;46935 B16512.113;47073 B16512.95;43093 B16512.128;46916 B16512.96;46940 B16512.114;47080 \
    B16512.97;43529 B16512.159;47179 B16512.98;47189 B16512.115;47222 B16512.99"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14374 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3207219) 67108864, degreeTerms% "14374 1;1\
    4378 -1;23430 -1;24106 -1;31951 -3;34623 -3;40231 -3;40854 -3;44696 -1;44771 -1;44050 -1;4\
    5065 -1;45853 -3;46123 -3;46918 -3;47082 -3;47180 -1;47223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14378 B16512.67;23430 B16512.68;24106 B16512.69;31951 B16512.70;34623 B16512.71;31951 B16512.7\
    2;34623 B16512.73;40231 B16512.74;40854 B16512.75;31951 B16512.76;34623 B16512.77;40231 B16512\
    .78;40854 B16512.79;40231 B16512.80;40854 B16512.81;44696 B16512.82;44771 B16512.83;44050 B165\
    12.84;45065 B16512.85;45853 B16512.86;46123 B16512.87;45853 B16512.88;46123 B16512.89;46918 B1\
    6512.90;47082 B16512.91;45853 B16512.92;46123 B16512.93;46918 B16512.94;47082 B16512.95;46918 \
    B16512.96;47082 B16512.97;47180 B16512.98;47223 B16512.99"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14374 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2997355) 67108864, degreeTerms% "14374 1;1\
    4377 -1;23444 -1;24106 -1;31987 -3;34623 -3;40252 -3;40854 -3;44708 -1;44771 -1;44071 -1;4\
    5065 -1;45873 -3;46123 -3;46942 -3;47082 -3;47190 -1;47223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14377 B16512.67;23444 B16512.100;24106 B16512.69;31987 B16512.101;34623 B16512.71;31987 B16512\
    .102;34623 B16512.73;40252 B16512.103;40854 B16512.75;31987 B16512.104;34623 B16512.77;40252 B\
    16512.105;40854 B16512.79;40252 B16512.106;40854 B16512.81;44708 B16512.107;44771 B16512.83;44\
    071 B16512.108;45065 B16512.85;45873 B16512.109;46123 B16512.87;45873 B16512.110;46123 B16512.\
    89;46942 B16512.111;47082 B16512.91;45873 B16512.112;46123 B16512.93;46942 B16512.113;47082 B1\
    6512.95;46942 B16512.114;47082 B16512.97;47190 B16512.115;47223 B16512.99"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14374 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-242487) 67108864, degreeTerms% "14374 1;14376 \
    -1;30393 -1;31951 -1;31987 -1;34623 -1;37543 -2;40231 -2;40252 -2;40854 -2;42913 -1;44696 -1;4\
    4708 -1;44771 -1;40489 -1;45853 -1;45873 -1;46123 -1;43119 -2;46918 -2;46942 -2;47082 -2;4353\
    7 -1;47180 -1;47190 -1;47223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14376 B16512.164;30393 B16512.116;31951 B16512.70;31987 B16512.101;34623 B16512.71;37543 B1651\
    2.117;40231 B16512.74;40252 B16512.103;40854 B16512.75;37543 B16512.118;40231 B16512.78;40252 \
    B16512.105;40854 B16512.79;42913 B16512.119;44696 B16512.82;44708 B16512.107;44771 B16512.83;4\
    0489 B16512.120;45853 B16512.86;45873 B16512.109;46123 B16512.87;43119 B16512.121;46918 B16512\
    .90;46942 B16512.111;47082 B16512.91;43119 B16512.122;46918 B16512.94;46942 B16512.113;47082 B\
    16512.95;43537 B16512.123;47180 B16512.98;47190 B16512.115;47223 B16512.99"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-242487) 67108864, degreeTerms% "14374 1;14376 \
    -1;30393 -1;31951 -1;31987 -1;34623 -1;37543 -2;40231 -2;40252 -2;40854 -2;42913 -1;44696 -1;4\
    4708 -1;44771 -1;40489 -1;45853 -1;45873 -1;46123 -1;43119 -2;46918 -2;46942 -2;47082 -2;4353\
    7 -1;47180 -1;47190 -1;47223 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-242487) 67108864, degreeTerms% "14374 1;14376 \
    -1;30393 -1;31951 -1;31987 -1;34623 -1;37543 -2;40231 -2;40252 -2;40854 -2;42913 -1;44696 -1;4\
    4708 -1;44771 -1;40489 -1;45853 -1;45873 -1;46123 -1;43119 -2;46918 -2;46942 -2;47082 -2;4353\
    7 -1;47180 -1;47190 -1;47223 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14374 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-206823) 16777216, degreeTerms% "14374 1;14375 \
    -1;38010 -1;44050 -1;44071 -1;45065 -1;40489 -3;45853 -3;45873 -3;46123 -3;43119 -3;46918 -3;4\
    6942 -3;47082 -3;43537 -1;47180 -1;47190 -1;47223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14375 B16512.67;38010 B16512.129;44050 B16512.84;44071 B16512.108;45065 B16512.85;40489 B16512\
    .120;45853 B16512.86;45873 B16512.109;46123 B16512.87;40489 B16512.127;45853 B16512.88;45873 B\
    16512.110;46123 B16512.89;43119 B16512.121;46918 B16512.90;46942 B16512.111;47082 B16512.91;40\
    489 B16512.130;45853 B16512.92;45873 B16512.112;46123 B16512.93;43119 B16512.122;46918 B16512.\
    94;46942 B16512.113;47082 B16512.95;43119 B16512.128;46918 B16512.96;46942 B16512.114;47082 B1\
    6512.97;43537 B16512.123;47180 B16512.98;47190 B16512.115;47223 B16512.99"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16560
end
end

/- ENReplay.Batches.Degree.B0259 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16576


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14379 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-272597) 33554432, degreeTerms% "14379 1;14382 -\
    1;23433 -1;24108 -1;31957 -3;34624 -3;40234 -3;40855 -3;44698 -1;44772 -1;44053 -1;45068 -1;45\
    856 -3;46124 -3;46921 -3;47083 -3;47183 -1;47224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14382 B16512.133;23433 B16512.68;24108 B16512.69;31957 B16512.70;34624 B16512.71;31957 B16512.\
    72;34624 B16512.73;40234 B16512.74;40855 B16512.75;31957 B16512.76;34624 B16512.77;40234 B1651\
    2.78;40855 B16512.79;40234 B16512.80;40855 B16512.81;44698 B16512.82;44772 B16512.83;44053 B16\
    512.84;45068 B16512.85;45856 B16512.86;46124 B16512.87;45856 B16512.88;46124 B16512.89;46921 B\
    16512.90;47083 B16512.91;45856 B16512.92;46124 B16512.93;46921 B16512.94;47083 B16512.95;4692\
    1 B16512.96;47083 B16512.97;47183 B16512.98;47224 B16512.99"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-272597) 33554432, degreeTerms% "14379 1;14382 -\
    1;23433 -1;24108 -1;31957 -3;34624 -3;40234 -3;40855 -3;44698 -1;44772 -1;44053 -1;45068 -1;45\
    856 -3;46124 -3;46921 -3;47083 -3;47183 -1;47224 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14379 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (432377) 67108864, degreeTerms% "14379 1;1438\
    1 -1;30394 -1;31957 -2;34624 -1;37544 -2;40234 -4;40855 -2;42914 -1;44698 -2;44772 -1;4049\
    0 -1;45856 -2;46124 -1;43120 -2;46921 -4;47083 -2;43538 -1;47183 -2;47224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14381 B16512.164;30394 B16512.116;31957 B16512.70;31957 B16512.101;34624 B16512.71;37544 B1651\
    2.117;40234 B16512.74;40234 B16512.103;40855 B16512.75;37544 B16512.118;40234 B16512.78;40234 \
    B16512.105;40855 B16512.79;42914 B16512.119;44698 B16512.82;44698 B16512.107;44772 B16512.83;4\
    0490 B16512.120;45856 B16512.86;45856 B16512.109;46124 B16512.87;43120 B16512.121;46921 B16512\
    .90;46921 B16512.111;47083 B16512.91;43120 B16512.122;46921 B16512.94;46921 B16512.113;47083 B\
    16512.95;43538 B16512.123;47183 B16512.98;47183 B16512.115;47224 B16512.99"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (432377) 67108864, degreeTerms% "14379 1;1438\
    1 -1;30394 -1;31957 -2;34624 -1;37544 -2;40234 -4;40855 -2;42914 -1;44698 -2;44772 -1;4049\
    0 -1;45856 -2;46124 -1;43120 -2;46921 -4;47083 -2;43538 -1;47183 -2;47224 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (432377) 67108864, degreeTerms% "14379 1;1438\
    1 -1;30394 -1;31957 -2;34624 -1;37544 -2;40234 -4;40855 -2;42914 -1;44698 -2;44772 -1;4049\
    0 -1;45856 -2;46124 -1;43120 -2;46921 -4;47083 -2;43538 -1;47183 -2;47224 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14379 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1088415) 67108864, degreeTerms% "14379 1;14380 \
    -1;38011 -1;44053 -2;45068 -1;40490 -3;45856 -6;46124 -3;43120 -3;46921 -6;47083 -3;43538 -1;4\
    7183 -2;47224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14380 B16512.67;38011 B16512.129;44053 B16512.84;44053 B16512.108;45068 B16512.85;40490 B16512\
    .120;45856 B16512.86;45856 B16512.109;46124 B16512.87;40490 B16512.127;45856 B16512.88;45856 B\
    16512.110;46124 B16512.89;43120 B16512.121;46921 B16512.90;46921 B16512.111;47083 B16512.91;40\
    490 B16512.130;45856 B16512.92;45856 B16512.112;46124 B16512.93;43120 B16512.122;46921 B16512.\
    94;46921 B16512.113;47083 B16512.95;43120 B16512.128;46921 B16512.96;46921 B16512.114;47083 B1\
    6512.97;43538 B16512.123;47183 B16512.98;47183 B16512.115;47224 B16512.99"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1120841) 33554432, degreeTerms% "14383 1;14388 \
    -1;23434 -1;24110 -1;31954 -2;34625 -2;40235 -1;40856 -1;31958 -1;34627 -1;40236 -2;40857 -2;4\
    4699 -1;44773 -1;44056 -1;45072 -1;45836 -2;46127 -2;46924 -1;47086 -1;45859 -1;46128 -1;4692\
    5 -2;47087 -2;47184 -1;47225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14388 B16512.67;23434 B16512.68;24110 B16512.69;31954 B16512.70;34625 B16512.71;31954 B16512.7\
    2;34625 B16512.73;40235 B16512.74;40856 B16512.75;31958 B16512.76;34627 B16512.77;40236 B16512\
    .78;40857 B16512.79;40236 B16512.80;40857 B16512.81;44699 B16512.82;44773 B16512.83;44056 B165\
    12.84;45072 B16512.85;45836 B16512.86;46127 B16512.87;45836 B16512.88;46127 B16512.89;46924 B1\
    6512.90;47086 B16512.91;45859 B16512.92;46128 B16512.93;46925 B16512.94;47087 B16512.95;46925 \
    B16512.96;47087 B16512.97;47184 B16512.98;47225 B16512.99"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-817269) 33554432, degreeTerms% "14383 1;14387 -\
    1;23445 -1;24110 -1;31977 -2;34625 -2;40253 -1;40856 -1;31988 -1;34627 -1;40254 -2;40857 -2;44\
    709 -1;44773 -1;44074 -1;45072 -1;45840 -2;46127 -2;46945 -1;47086 -1;45876 -1;46128 -1;46946 \
    -2;47087 -2;47191 -1;47225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14387 B16512.67;23445 B16512.100;24110 B16512.69;31977 B16512.101;34625 B16512.71;31977 B16512\
    .102;34625 B16512.73;40253 B16512.103;40856 B16512.75;31988 B16512.104;34627 B16512.77;40254 B\
    16512.105;40857 B16512.79;40254 B16512.106;40857 B16512.81;44709 B16512.107;44773 B16512.83;44\
    074 B16512.108;45072 B16512.85;45840 B16512.109;46127 B16512.87;45840 B16512.110;46127 B16512.\
    89;46945 B16512.111;47086 B16512.91;45876 B16512.112;46128 B16512.93;46946 B16512.113;47087 B1\
    6512.95;46946 B16512.114;47087 B16512.97;47191 B16512.115;47225 B16512.99"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-216889) 67108864, degreeTerms% "14383 1;14386 -\
    1;30380 -1;31954 -1;31977 -1;34625 -1;37516 -1;40235 -1;40253 -1;40856 -1;37534 -1;40236 -1;40\
    254 -1;40857 -1;42901 -1;44699 -1;44709 -1;44773 -1;40470 -1;45836 -1;45840 -1;46127 -1;43091 \
    -1;46924 -1;46945 -1;47086 -1;43100 -1;46925 -1;46946 -1;47087 -1;43530 -1;47184 -1;47191 -1;4\
    7225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14386 B16512.131;30380 B16512.116;31954 B16512.70;31977 B16512.101;34625 B16512.71;37516 B1651\
    2.117;40235 B16512.74;40253 B16512.103;40856 B16512.75;37534 B16512.118;40236 B16512.78;40254 \
    B16512.105;40857 B16512.79;42901 B16512.119;44699 B16512.82;44709 B16512.107;44773 B16512.83;4\
    0470 B16512.120;45836 B16512.86;45840 B16512.109;46127 B16512.87;43091 B16512.121;46924 B16512\
    .90;46945 B16512.111;47086 B16512.91;43100 B16512.122;46925 B16512.94;46946 B16512.113;47087 B\
    16512.95;43530 B16512.123;47184 B16512.98;47191 B16512.115;47225 B16512.99"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-216889) 67108864, degreeTerms% "14383 1;14386 -\
    1;30380 -1;31954 -1;31977 -1;34625 -1;37516 -1;40235 -1;40253 -1;40856 -1;37534 -1;40236 -1;40\
    254 -1;40857 -1;42901 -1;44699 -1;44709 -1;44773 -1;40470 -1;45836 -1;45840 -1;46127 -1;43091 \
    -1;46924 -1;46945 -1;47086 -1;43100 -1;46925 -1;46946 -1;47087 -1;43530 -1;47184 -1;47191 -1;4\
    7225 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1573861) 67108864, degreeTerms% "14383 1;1\
    4385 -1;30395 -1;31958 -1;31988 -1;34627 -1;37534 -2;40236 -2;40254 -2;40857 -2;42901 -1;4\
    4699 -1;44709 -1;44773 -1;40492 -1;45859 -1;45876 -1;46128 -1;43100 -2;46925 -2;46946 -2;4\
    7087 -2;43530 -1;47184 -1;47191 -1;47225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14385 B16512.67;30395 B16512.132;31958 B16512.76;31988 B16512.104;34627 B16512.77;37534 B16512\
    .118;40236 B16512.78;40254 B16512.105;40857 B16512.79;37534 B16512.126;40236 B16512.80;40254 B\
    16512.106;40857 B16512.81;42901 B16512.119;44699 B16512.82;44709 B16512.107;44773 B16512.83;40\
    492 B16512.130;45859 B16512.92;45876 B16512.112;46128 B16512.93;43100 B16512.122;46925 B16512.\
    94;46946 B16512.113;47087 B16512.95;43100 B16512.128;46925 B16512.96;46946 B16512.114;47087 B1\
    6512.97;43530 B16512.123;47184 B16512.98;47191 B16512.115;47225 B16512.99"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14383 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-153873) 33554432, degreeTerms% "14383 1;14384 \
    -1;38013 -1;44056 -1;44074 -1;45072 -1;40470 -2;45836 -2;45840 -2;46127 -2;43091 -1;46924 -1;4\
    6945 -1;47086 -1;40492 -1;45859 -1;45876 -1;46128 -1;43100 -2;46925 -2;46946 -2;47087 -2;4353\
    0 -1;47184 -1;47191 -1;47225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14384 B16512.67;38013 B16512.129;44056 B16512.84;44074 B16512.108;45072 B16512.85;40470 B16512\
    .120;45836 B16512.86;45840 B16512.109;46127 B16512.87;40470 B16512.127;45836 B16512.88;45840 B\
    16512.110;46127 B16512.89;43091 B16512.121;46924 B16512.90;46945 B16512.111;47086 B16512.91;40\
    492 B16512.130;45859 B16512.92;45876 B16512.112;46128 B16512.93;43100 B16512.122;46925 B16512.\
    94;46946 B16512.113;47087 B16512.95;43100 B16512.128;46925 B16512.96;46946 B16512.114;47087 B1\
    6512.97;43530 B16512.123;47184 B16512.98;47191 B16512.115;47225 B16512.99"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14389 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-64075) 67108864, degreeTerms% "14389 1;14393 -\
    1;23446 -1;24111 -1;31972 -2;34628 -2;40256 -1;40858 -1;31989 -1;34634 -1;40259 -2;40860 -2;44\
    711 -1;44774 -1;44082 -1;45082 -1;45833 -2;46136 -2;46956 -1;47097 -1;45883 -1;46139 -1;46958 \
    -2;47099 -2;47192 -1;47226 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14393 B16512.133;23446 B16512.68;24111 B16512.69;31972 B16512.70;34628 B16512.71;31972 B16512.\
    72;34628 B16512.73;40256 B16512.74;40858 B16512.75;31989 B16512.76;34634 B16512.77;40259 B1651\
    2.78;40860 B16512.79;40259 B16512.80;40860 B16512.81;44711 B16512.82;44774 B16512.83;44082 B16\
    512.84;45082 B16512.85;45833 B16512.86;46136 B16512.87;45833 B16512.88;46136 B16512.89;46956 B\
    16512.90;47097 B16512.91;45883 B16512.92;46139 B16512.93;46958 B16512.94;47099 B16512.95;4695\
    8 B16512.96;47099 B16512.97;47192 B16512.98;47226 B16512.99"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-64075) 67108864, degreeTerms% "14389 1;14393 -\
    1;23446 -1;24111 -1;31972 -2;34628 -2;40256 -1;40858 -1;31989 -1;34634 -1;40259 -2;40860 -2;44\
    711 -1;44774 -1;44082 -1;45082 -1;45833 -2;46136 -2;46956 -1;47097 -1;45883 -1;46139 -1;46958 \
    -2;47099 -2;47192 -1;47226 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14389 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-129165) 67108864, degreeTerms% "14389 1;14392 \
    -1;30375 -1;31972 -2;34628 -1;37511 -1;40256 -2;40858 -1;37529 -1;40259 -2;40860 -1;42895 -1;4\
    4711 -2;44774 -1;40466 -1;45833 -2;46136 -1;43087 -1;46956 -2;47097 -1;43094 -1;46958 -2;4709\
    9 -1;43526 -1;47192 -2;47226 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14392 B16512.131;30375 B16512.116;31972 B16512.70;31972 B16512.101;34628 B16512.71;37511 B1651\
    2.117;40256 B16512.74;40256 B16512.103;40858 B16512.75;37529 B16512.118;40259 B16512.78;40259 \
    B16512.105;40860 B16512.79;42895 B16512.119;44711 B16512.82;44711 B16512.107;44774 B16512.83;4\
    0466 B16512.120;45833 B16512.86;45833 B16512.109;46136 B16512.87;43087 B16512.121;46956 B16512\
    .90;46956 B16512.111;47097 B16512.91;43094 B16512.122;46958 B16512.94;46958 B16512.113;47099 B\
    16512.95;43526 B16512.123;47192 B16512.98;47192 B16512.115;47226 B16512.99"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-129165) 67108864, degreeTerms% "14389 1;14392 \
    -1;30375 -1;31972 -2;34628 -1;37511 -1;40256 -2;40858 -1;37529 -1;40259 -2;40860 -1;42895 -1;4\
    4711 -2;44774 -1;40466 -1;45833 -2;46136 -1;43087 -1;46956 -2;47097 -1;43094 -1;46958 -2;4709\
    9 -1;43526 -1;47192 -2;47226 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows16576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16592


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14389 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (13253) 67108864, degreeTerms% "14389 1;14391 -1;\
    30396 -1;31989 -2;34634 -1;37529 -2;40259 -4;40860 -2;42895 -1;44711 -2;44774 -1;40498 -1;4588\
    3 -2;46139 -1;43094 -2;46958 -4;47099 -2;43526 -1;47192 -2;47226 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14391 B16512.67;30396 B16512.132;31989 B16512.76;31989 B16512.104;34634 B16512.77;37529 B16512\
    .118;40259 B16512.78;40259 B16512.105;40860 B16512.79;37529 B16512.126;40259 B16512.80;40259 B\
    16512.106;40860 B16512.81;42895 B16512.119;44711 B16512.82;44711 B16512.107;44774 B16512.83;40\
    498 B16512.130;45883 B16512.92;45883 B16512.112;46139 B16512.93;43094 B16512.122;46958 B16512.\
    94;46958 B16512.113;47099 B16512.95;43094 B16512.128;46958 B16512.96;46958 B16512.114;47099 B1\
    6512.97;43526 B16512.123;47192 B16512.98;47192 B16512.115;47226 B16512.99"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14389 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-726075) 67108864, degreeTerms% "14389 1;14390 -\
    1;38019 -1;44082 -2;45082 -1;40466 -2;45833 -4;46136 -2;43087 -1;46956 -2;47097 -1;40498 -1;45\
    883 -2;46139 -1;43094 -2;46958 -4;47099 -2;43526 -1;47192 -2;47226 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14390 B16512.67;38019 B16512.129;44082 B16512.84;44082 B16512.108;45082 B16512.85;40466 B16512\
    .120;45833 B16512.86;45833 B16512.109;46136 B16512.87;40466 B16512.127;45833 B16512.88;45833 B\
    16512.110;46136 B16512.89;43087 B16512.121;46956 B16512.90;46956 B16512.111;47097 B16512.91;40\
    498 B16512.130;45883 B16512.92;45883 B16512.112;46139 B16512.93;43094 B16512.122;46958 B16512.\
    94;46958 B16512.113;47099 B16512.95;43094 B16512.128;46958 B16512.96;46958 B16512.114;47099 B1\
    6512.97;43526 B16512.123;47192 B16512.98;47192 B16512.115;47226 B16512.99"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14394 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-507433) 67108864, degreeTerms% "14394 1;14398 -\
    1;23447 -1;24112 -1;31973 -1;34629 -1;31978 -2;34631 -2;40257 -2;40859 -2;40261 -1;40862 -1;44\
    712 -1;44775 -1;44083 -1;45083 -1;45834 -1;46137 -1;45844 -2;46138 -2;46957 -2;47098 -2;46959 \
    -1;47100 -1;47193 -1;47227 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14398 B16512.133;23447 B16512.68;24112 B16512.69;31973 B16512.70;34629 B16512.71;31978 B16512.\
    72;34631 B16512.73;40257 B16512.74;40859 B16512.75;31978 B16512.76;34631 B16512.77;40257 B1651\
    2.78;40859 B16512.79;40261 B16512.80;40862 B16512.81;44712 B16512.82;44775 B16512.83;44083 B16\
    512.84;45083 B16512.85;45834 B16512.86;46137 B16512.87;45844 B16512.88;46138 B16512.89;46957 B\
    16512.90;47098 B16512.91;45844 B16512.92;46138 B16512.93;46957 B16512.94;47098 B16512.95;4695\
    9 B16512.96;47100 B16512.97;47193 B16512.98;47227 B16512.99"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-507433) 67108864, degreeTerms% "14394 1;14398 -\
    1;23447 -1;24112 -1;31973 -1;34629 -1;31978 -2;34631 -2;40257 -2;40859 -2;40261 -1;40862 -1;44\
    712 -1;44775 -1;44083 -1;45083 -1;45834 -1;46137 -1;45844 -2;46138 -2;46957 -2;47098 -2;46959 \
    -1;47100 -1;47193 -1;47227 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14394 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-158489) 33554432, degreeTerms% "14394 1;14397 -\
    1;30376 -1;31973 -2;34629 -1;37513 -2;40257 -4;40859 -2;42896 -1;44712 -2;44775 -1;40467 -1;45\
    834 -2;46137 -1;43088 -2;46957 -4;47098 -2;43527 -1;47193 -2;47227 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14397 B16512.67;30376 B16512.116;31973 B16512.70;31973 B16512.101;34629 B16512.71;37513 B16512\
    .117;40257 B16512.74;40257 B16512.103;40859 B16512.75;37513 B16512.118;40257 B16512.78;40257 B\
    16512.105;40859 B16512.79;42896 B16512.119;44712 B16512.82;44712 B16512.107;44775 B16512.83;40\
    467 B16512.120;45834 B16512.86;45834 B16512.109;46137 B16512.87;43088 B16512.121;46957 B16512.\
    90;46957 B16512.111;47098 B16512.91;43088 B16512.122;46957 B16512.94;46957 B16512.113;47098 B1\
    6512.95;43527 B16512.123;47193 B16512.98;47193 B16512.115;47227 B16512.99"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14394 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (140857) 33554432, degreeTerms% "14394 1;1439\
    6 -1;30381 -1;31978 -2;34631 -1;37513 -1;40257 -2;40859 -1;37531 -1;40261 -2;40862 -1;4289\
    6 -1;44712 -2;44775 -1;40472 -1;45844 -2;46138 -1;43088 -1;46957 -2;47098 -1;43097 -1;4695\
    9 -2;47100 -1;43527 -1;47193 -2;47227 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14396 B16512.124;30381 B16512.125;31978 B16512.72;31978 B16512.102;34631 B16512.73;37513 B1651\
    2.117;40257 B16512.74;40257 B16512.103;40859 B16512.75;37531 B16512.126;40261 B16512.80;40261 \
    B16512.106;40862 B16512.81;42896 B16512.119;44712 B16512.82;44712 B16512.107;44775 B16512.83;4\
    0472 B16512.127;45844 B16512.88;45844 B16512.110;46138 B16512.89;43088 B16512.121;46957 B16512\
    .90;46957 B16512.111;47098 B16512.91;43097 B16512.128;46959 B16512.96;46959 B16512.114;47100 B\
    16512.97;43527 B16512.123;47193 B16512.98;47193 B16512.115;47227 B16512.99"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (140857) 33554432, degreeTerms% "14394 1;1439\
    6 -1;30381 -1;31978 -2;34631 -1;37513 -1;40257 -2;40859 -1;37531 -1;40261 -2;40862 -1;4289\
    6 -1;44712 -2;44775 -1;40472 -1;45844 -2;46138 -1;43088 -1;46957 -2;47098 -1;43097 -1;4695\
    9 -2;47100 -1;43527 -1;47193 -2;47227 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6142, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14394 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1035623) 67108864, degreeTerms% "14394 1;14395 \
    -1;38020 -1;44083 -2;45083 -1;40467 -1;45834 -2;46137 -1;40472 -2;45844 -4;46138 -2;43088 -2;4\
    6957 -4;47098 -2;43097 -1;46959 -2;47100 -1;43527 -1;47193 -2;47227 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14395 B16512.67;38020 B16512.129;44083 B16512.84;44083 B16512.108;45083 B16512.85;40467 B16512\
    .120;45834 B16512.86;45834 B16512.109;46137 B16512.87;40472 B16512.127;45844 B16512.88;45844 B\
    16512.110;46138 B16512.89;43088 B16512.121;46957 B16512.90;46957 B16512.111;47098 B16512.91;40\
    472 B16512.130;45844 B16512.92;45844 B16512.112;46138 B16512.93;43088 B16512.122;46957 B16512.\
    94;46957 B16512.113;47098 B16512.95;43097 B16512.128;46959 B16512.96;46959 B16512.114;47100 B1\
    6512.97;43527 B16512.123;47193 B16512.98;47193 B16512.115;47227 B16512.99"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06142.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14399 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1159751) 33554432, degreeTerms% "14399 1;14402 \
    -1;23448 -1;24113 -1;31990 -3;34635 -3;40265 -3;40864 -3;44717 -1;44777 -1;44114 -1;45084 -1;4\
    6040 -3;46140 -3;46960 -3;47101 -3;47194 -1;47228 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14402 B16512.165;23448 B16512.166;24113 B16512.167;31990 B16512.168;34635 B16512.169;31990 B16\
    512.170;34635 B16512.171;40265 B16512.172;40864 B16512.173;31990 B16512.174;34635 B16512.175;4\
    0265 B16512.176;40864 B16512.177;40265 B16512.178;40864 B16512.179;44717 B16512.180;44777 B165\
    12.181;44114 B16512.182;45084 B16512.183;46040 B16512.184;46140 B16512.185;46040 B16512.186;46\
    140 B16512.187;46960 B16512.188;47101 B16512.189;46040 B16512.190;46140 B16512.191;46960 B1651\
    2.192;47101 B16512.193;46960 B16512.194;47101 B16512.195;47194 B16512.196;47228 B16512.197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1159751) 33554432, degreeTerms% "14399 1;14402 \
    -1;23448 -1;24113 -1;31990 -3;34635 -3;40265 -3;40864 -3;44717 -1;44777 -1;44114 -1;45084 -1;4\
    6040 -3;46140 -3;46960 -3;47101 -3;47194 -1;47228 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14399 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-493641) 16777216, degreeTerms% "14399 1;14401 \
    -1;30850 -1;31990 -2;34635 -1;39801 -2;40265 -4;40864 -2;44573 -1;44717 -2;44777 -1;44509 -1;4\
    6040 -2;46140 -1;46856 -2;46960 -4;47101 -2;47163 -1;47194 -2;47228 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14401 B16512.198;30850 B16512.199;31990 B16512.168;31990 B16512.200;34635 B16512.169;39801 B16\
    512.201;40265 B16512.172;40265 B16512.202;40864 B16512.173;39801 B16512.203;40265 B16512.176;4\
    0265 B16512.204;40864 B16512.177;44573 B16512.205;44717 B16512.180;44717 B16512.206;44777 B165\
    12.181;44509 B16512.207;46040 B16512.184;46040 B16512.208;46140 B16512.185;46856 B16512.209;46\
    960 B16512.188;46960 B16512.210;47101 B16512.189;46856 B16512.211;46960 B16512.192;46960 B1651\
    2.212;47101 B16512.193;47163 B16512.213;47194 B16512.196;47194 B16512.214;47228 B16512.197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-493641) 16777216, degreeTerms% "14399 1;14401 \
    -1;30850 -1;31990 -2;34635 -1;39801 -2;40265 -4;40864 -2;44573 -1;44717 -2;44777 -1;44509 -1;4\
    6040 -2;46140 -1;46856 -2;46960 -4;47101 -2;47163 -1;47194 -2;47228 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-493641) 16777216, degreeTerms% "14399 1;14401 \
    -1;30850 -1;31990 -2;34635 -1;39801 -2;40265 -4;40864 -2;44573 -1;44717 -2;44777 -1;44509 -1;4\
    6040 -2;46140 -1;46856 -2;46960 -4;47101 -2;47163 -1;47194 -2;47228 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14399 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1254879) 33554432, degreeTerms% "14399 1;1\
    4400 -1;43669 -1;44114 -2;45084 -1;44509 -3;46040 -6;46140 -3;46856 -3;46960 -6;47101 -3;4\
    7163 -1;47194 -2;47228 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14400 B16512.215;43669 B16512.216;44114 B16512.182;44114 B16512.217;45084 B16512.183;44509 B16\
    512.207;46040 B16512.184;46040 B16512.208;46140 B16512.185;44509 B16512.218;46040 B16512.186;4\
    6040 B16512.219;46140 B16512.187;46856 B16512.209;46960 B16512.188;46960 B16512.210;47101 B165\
    12.189;44509 B16512.220;46040 B16512.190;46040 B16512.221;46140 B16512.191;46856 B16512.211;46\
    960 B16512.192;46960 B16512.212;47101 B16512.193;46856 B16512.222;46960 B16512.194;46960 B1651\
    2.223;47101 B16512.195;47163 B16512.213;47194 B16512.196;47194 B16512.214;47228 B16512.197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-246249) 8388608, degreeTerms% "14403 1;14408 -\
    1;23449 -1;24114 -1;31991 -1;34636 -1;31992 -2;34637 -2;40266 -2;40865 -2;40267 -1;40866 -1;44\
    718 -1;44778 -1;44115 -1;45086 -1;46042 -1;46142 -1;46043 -2;46143 -2;46962 -2;47103 -2;46963 \
    -1;47104 -1;47196 -1;47230 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14408 B16512.215;23449 B16512.166;24114 B16512.167;31991 B16512.168;34636 B16512.169;31992 B16\
    512.170;34637 B16512.171;40266 B16512.172;40865 B16512.173;31992 B16512.174;34637 B16512.175;4\
    0266 B16512.176;40865 B16512.177;40267 B16512.178;40866 B16512.179;44718 B16512.180;44778 B165\
    12.181;44115 B16512.182;45086 B16512.183;46042 B16512.184;46142 B16512.185;46043 B16512.186;46\
    143 B16512.187;46962 B16512.188;47103 B16512.189;46043 B16512.190;46143 B16512.191;46962 B1651\
    2.192;47103 B16512.193;46963 B16512.194;47104 B16512.195;47196 B16512.196;47230 B16512.197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2894899) 67108864, degreeTerms% "14403 1;1\
    4407 -1;23452 -1;24114 -1;31995 -1;34636 -1;31996 -2;34637 -2;40270 -2;40865 -2;40271 -1;4\
    0866 -1;44721 -1;44778 -1;44119 -1;45086 -1;46045 -1;46142 -1;46046 -2;46143 -2;46965 -2;4\
    7103 -2;46966 -1;47104 -1;47198 -1;47230 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14407 B16512.215;23452 B16512.224;24114 B16512.167;31995 B16512.200;34636 B16512.169;31996 B16\
    512.225;34637 B16512.171;40270 B16512.202;40865 B16512.173;31996 B16512.226;34637 B16512.175;4\
    0270 B16512.204;40865 B16512.177;40271 B16512.227;40866 B16512.179;44721 B16512.206;44778 B165\
    12.181;44119 B16512.217;45086 B16512.183;46045 B16512.208;46142 B16512.185;46046 B16512.219;46\
    143 B16512.187;46965 B16512.210;47103 B16512.189;46046 B16512.221;46143 B16512.191;46965 B1651\
    2.212;47103 B16512.193;46966 B16512.223;47104 B16512.195;47198 B16512.214;47230 B16512.197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16608


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1969207) 67108864, degreeTerms% "14403 1;14406 \
    -1;30831 -1;31991 -1;31995 -1;34636 -1;39802 -2;40266 -2;40270 -2;40865 -2;44574 -1;44718 -1;4\
    4721 -1;44778 -1;44479 -1;46042 -1;46045 -1;46142 -1;46857 -2;46962 -2;46965 -2;47103 -2;4716\
    4 -1;47196 -1;47198 -1;47230 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14406 B16512.215;30831 B16512.199;31991 B16512.168;31995 B16512.200;34636 B16512.169;39802 B16\
    512.201;40266 B16512.172;40270 B16512.202;40865 B16512.173;39802 B16512.203;40266 B16512.176;4\
    0270 B16512.204;40865 B16512.177;44574 B16512.205;44718 B16512.180;44721 B16512.206;44778 B165\
    12.181;44479 B16512.207;46042 B16512.184;46045 B16512.208;46142 B16512.185;46857 B16512.209;46\
    962 B16512.188;46965 B16512.210;47103 B16512.189;46857 B16512.211;46962 B16512.192;46965 B1651\
    2.212;47103 B16512.193;47164 B16512.213;47196 B16512.196;47198 B16512.214;47230 B16512.197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1305135) 67108864, degreeTerms% "14403 1;14\
    405 -1;30851 -1;31992 -1;31996 -1;34637 -1;39802 -1;40266 -1;40270 -1;40865 -1;39803 -1;40\
    267 -1;40271 -1;40866 -1;44574 -1;44718 -1;44721 -1;44778 -1;44510 -1;46043 -1;46046 -1;46\
    143 -1;46857 -1;46962 -1;46965 -1;47103 -1;46858 -1;46963 -1;46966 -1;47104 -1;47164 -1;47\
    196 -1;47198 -1;47230 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14405 B16512.228;30851 B16512.229;31992 B16512.170;31996 B16512.225;34637 B16512.171;39802 B16\
    512.201;40266 B16512.172;40270 B16512.202;40865 B16512.173;39803 B16512.230;40267 B16512.178;4\
    0271 B16512.227;40866 B16512.179;44574 B16512.205;44718 B16512.180;44721 B16512.206;44778 B165\
    12.181;44510 B16512.218;46043 B16512.186;46046 B16512.219;46143 B16512.187;46857 B16512.209;46\
    962 B16512.188;46965 B16512.210;47103 B16512.189;46858 B16512.222;46963 B16512.194;46966 B1651\
    2.223;47104 B16512.195;47164 B16512.213;47196 B16512.196;47198 B16512.214;47230 B16512.197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1305135) 67108864, degreeTerms% "14403 1;14\
    405 -1;30851 -1;31992 -1;31996 -1;34637 -1;39802 -1;40266 -1;40270 -1;40865 -1;39803 -1;40\
    267 -1;40271 -1;40866 -1;44574 -1;44718 -1;44721 -1;44778 -1;44510 -1;46043 -1;46046 -1;46\
    143 -1;46857 -1;46962 -1;46965 -1;47103 -1;46858 -1;46963 -1;46966 -1;47104 -1;47164 -1;47\
    196 -1;47198 -1;47230 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14403 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-252971) 8388608, degreeTerms% "14403 1;1440\
    4 -1;43670 -1;44115 -1;44119 -1;45086 -1;44479 -1;46042 -1;46045 -1;46142 -1;44510 -2;4604\
    3 -2;46046 -2;46143 -2;46857 -2;46962 -2;46965 -2;47103 -2;46858 -1;46963 -1;46966 -1;4710\
    4 -1;47164 -1;47196 -1;47198 -1;47230 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14404 B16512.215;43670 B16512.216;44115 B16512.182;44119 B16512.217;45086 B16512.183;44479 B16\
    512.207;46042 B16512.184;46045 B16512.208;46142 B16512.185;44510 B16512.218;46043 B16512.186;4\
    6046 B16512.219;46143 B16512.187;46857 B16512.209;46962 B16512.188;46965 B16512.210;47103 B165\
    12.189;44510 B16512.220;46043 B16512.190;46046 B16512.221;46143 B16512.191;46857 B16512.211;46\
    962 B16512.192;46965 B16512.212;47103 B16512.193;46858 B16512.222;46963 B16512.194;46966 B1651\
    2.223;47104 B16512.195;47164 B16512.213;47196 B16512.196;47198 B16512.214;47230 B16512.197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14409 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-99007) 67108864, degreeTerms% "14409 1;1441\
    3 -1;23450 -1;24115 -1;31994 -3;34639 -3;40269 -3;40867 -3;44720 -1;44779 -1;44107 -1;4508\
    5 -1;46044 -3;46144 -3;46964 -3;47105 -3;47197 -1;47231 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14413 B16512.215;23450 B16512.166;24115 B16512.167;31994 B16512.168;34639 B16512.169;31994 B16\
    512.170;34639 B16512.171;40269 B16512.172;40867 B16512.173;31994 B16512.174;34639 B16512.175;4\
    0269 B16512.176;40867 B16512.177;40269 B16512.178;40867 B16512.179;44720 B16512.180;44779 B165\
    12.181;44107 B16512.182;45085 B16512.183;46044 B16512.184;46144 B16512.185;46044 B16512.186;46\
    144 B16512.187;46964 B16512.188;47105 B16512.189;46044 B16512.190;46144 B16512.191;46964 B1651\
    2.192;47105 B16512.193;46964 B16512.194;47105 B16512.195;47197 B16512.196;47231 B16512.197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14409 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-839471) 67108864, degreeTerms% "14409 1;14412 -\
    1;23453 -1;24115 -1;31997 -3;34639 -3;40272 -3;40867 -3;44722 -1;44779 -1;44117 -1;45085 -1;46\
    047 -3;46144 -3;46967 -3;47105 -3;47199 -1;47231 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14412 B16512.215;23453 B16512.224;24115 B16512.167;31997 B16512.200;34639 B16512.169;31997 B16\
    512.225;34639 B16512.171;40272 B16512.202;40867 B16512.173;31997 B16512.226;34639 B16512.175;4\
    0272 B16512.204;40867 B16512.177;40272 B16512.227;40867 B16512.179;44722 B16512.206;44779 B165\
    12.181;44117 B16512.217;45085 B16512.183;46047 B16512.208;46144 B16512.185;46047 B16512.219;46\
    144 B16512.187;46967 B16512.210;47105 B16512.189;46047 B16512.221;46144 B16512.191;46967 B1651\
    2.212;47105 B16512.193;46967 B16512.223;47105 B16512.195;47199 B16512.214;47231 B16512.197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14409 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-49173) 8388608, degreeTerms% "14409 1;1441\
    1 -1;30852 -1;31994 -1;31997 -1;34639 -1;39804 -2;40269 -2;40272 -2;40867 -2;44575 -1;4472\
    0 -1;44722 -1;44779 -1;44501 -1;46044 -1;46047 -1;46144 -1;46859 -2;46964 -2;46967 -2;4710\
    5 -2;47165 -1;47197 -1;47199 -1;47231 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14411 B16512.198;30852 B16512.199;31994 B16512.168;31997 B16512.200;34639 B16512.169;39804 B16\
    512.201;40269 B16512.172;40272 B16512.202;40867 B16512.173;39804 B16512.203;40269 B16512.176;4\
    0272 B16512.204;40867 B16512.177;44575 B16512.205;44720 B16512.180;44722 B16512.206;44779 B165\
    12.181;44501 B16512.207;46044 B16512.184;46047 B16512.208;46144 B16512.185;46859 B16512.209;46\
    964 B16512.188;46967 B16512.210;47105 B16512.189;46859 B16512.211;46964 B16512.192;46967 B1651\
    2.212;47105 B16512.193;47165 B16512.213;47197 B16512.196;47199 B16512.214;47231 B16512.197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-49173) 8388608, degreeTerms% "14409 1;1441\
    1 -1;30852 -1;31994 -1;31997 -1;34639 -1;39804 -2;40269 -2;40272 -2;40867 -2;44575 -1;4472\
    0 -1;44722 -1;44779 -1;44501 -1;46044 -1;46047 -1;46144 -1;46859 -2;46964 -2;46967 -2;4710\
    5 -2;47165 -1;47197 -1;47199 -1;47231 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-49173) 8388608, degreeTerms% "14409 1;1441\
    1 -1;30852 -1;31994 -1;31997 -1;34639 -1;39804 -2;40269 -2;40272 -2;40867 -2;44575 -1;4472\
    0 -1;44722 -1;44779 -1;44501 -1;46044 -1;46047 -1;46144 -1;46859 -2;46964 -2;46967 -2;4710\
    5 -2;47165 -1;47197 -1;47199 -1;47231 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14409 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-938087) 67108864, degreeTerms% "14409 1;14410 -\
    1;43661 -1;44107 -1;44117 -1;45085 -1;44501 -3;46044 -3;46047 -3;46144 -3;46859 -3;46964 -3;46\
    967 -3;47105 -3;47165 -1;47197 -1;47199 -1;47231 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14410 B16512.215;43661 B16512.216;44107 B16512.182;44117 B16512.217;45085 B16512.183;44501 B16\
    512.207;46044 B16512.184;46047 B16512.208;46144 B16512.185;44501 B16512.218;46044 B16512.186;4\
    6047 B16512.219;46144 B16512.187;46859 B16512.209;46964 B16512.188;46967 B16512.210;47105 B165\
    12.189;44501 B16512.220;46044 B16512.190;46047 B16512.221;46144 B16512.191;46859 B16512.211;46\
    964 B16512.192;46967 B16512.212;47105 B16512.193;46859 B16512.222;46964 B16512.194;46967 B1651\
    2.223;47105 B16512.195;47165 B16512.213;47197 B16512.196;47199 B16512.214;47231 B16512.197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14414 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-599955) 33554432, degreeTerms% "14414 1;14418 \
    -1;23454 -1;24116 -1;31998 -2;34640 -2;40273 -1;40868 -1;32000 -1;34642 -1;40274 -2;40869 -2;4\
    4723 -1;44780 -1;44120 -1;45088 -1;46050 -2;46147 -2;46970 -1;47108 -1;46051 -1;46148 -1;4697\
    1 -2;47109 -2;47202 -1;47234 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14418 B16512.165;23454 B16512.166;24116 B16512.167;31998 B16512.168;34640 B16512.169;31998 B16\
    512.170;34640 B16512.171;40273 B16512.172;40868 B16512.173;32000 B16512.174;34642 B16512.175;4\
    0274 B16512.176;40869 B16512.177;40274 B16512.178;40869 B16512.179;44723 B16512.180;44780 B165\
    12.181;44120 B16512.182;45088 B16512.183;46050 B16512.184;46147 B16512.185;46050 B16512.186;46\
    147 B16512.187;46970 B16512.188;47108 B16512.189;46051 B16512.190;46148 B16512.191;46971 B1651\
    2.192;47109 B16512.193;46971 B16512.194;47109 B16512.195;47202 B16512.196;47234 B16512.197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-599955) 33554432, degreeTerms% "14414 1;14418 \
    -1;23454 -1;24116 -1;31998 -2;34640 -2;40273 -1;40868 -1;32000 -1;34642 -1;40274 -2;40869 -2;4\
    4723 -1;44780 -1;44120 -1;45088 -1;46050 -2;46147 -2;46970 -1;47108 -1;46051 -1;46148 -1;4697\
    1 -2;47109 -2;47202 -1;47234 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14414 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-29623) 2097152, degreeTerms% "14414 1;1441\
    7 -1;30840 -1;31998 -2;34640 -1;39805 -1;40273 -2;40868 -1;39806 -1;40274 -2;40869 -1;4457\
    6 -1;44723 -2;44780 -1;44488 -1;46050 -2;46147 -1;46862 -1;46970 -2;47108 -1;46863 -1;4697\
    1 -2;47109 -1;47168 -1;47202 -2;47234 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14417 B16512.231;30840 B16512.199;31998 B16512.168;31998 B16512.200;34640 B16512.169;39805 B16\
    512.201;40273 B16512.172;40273 B16512.202;40868 B16512.173;39806 B16512.203;40274 B16512.176;4\
    0274 B16512.204;40869 B16512.177;44576 B16512.205;44723 B16512.180;44723 B16512.206;44780 B165\
    12.181;44488 B16512.207;46050 B16512.184;46050 B16512.208;46147 B16512.185;46862 B16512.209;46\
    970 B16512.188;46970 B16512.210;47108 B16512.189;46863 B16512.211;46971 B16512.192;46971 B1651\
    2.212;47109 B16512.193;47168 B16512.213;47202 B16512.196;47202 B16512.214;47234 B16512.197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-29623) 2097152, degreeTerms% "14414 1;1441\
    7 -1;30840 -1;31998 -2;34640 -1;39805 -1;40273 -2;40868 -1;39806 -1;40274 -2;40869 -1;4457\
    6 -1;44723 -2;44780 -1;44488 -1;46050 -2;46147 -1;46862 -1;46970 -2;47108 -1;46863 -1;4697\
    1 -2;47109 -1;47168 -1;47202 -2;47234 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14414 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-984899) 33554432, degreeTerms% "14414 1;14416 \
    -1;30853 -1;32000 -2;34642 -1;39806 -2;40274 -4;40869 -2;44576 -1;44723 -2;44780 -1;44511 -1;4\
    6051 -2;46148 -1;46863 -2;46971 -4;47109 -2;47168 -1;47202 -2;47234 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14416 B16512.215;30853 B16512.232;32000 B16512.174;32000 B16512.226;34642 B16512.175;39806 B16\
    512.203;40274 B16512.176;40274 B16512.204;40869 B16512.177;39806 B16512.230;40274 B16512.178;4\
    0274 B16512.227;40869 B16512.179;44576 B16512.205;44723 B16512.180;44723 B16512.206;44780 B165\
    12.181;44511 B16512.220;46051 B16512.190;46051 B16512.221;46148 B16512.191;46863 B16512.211;46\
    971 B16512.192;46971 B16512.212;47109 B16512.193;46863 B16512.222;46971 B16512.194;46971 B1651\
    2.223;47109 B16512.195;47168 B16512.213;47202 B16512.196;47202 B16512.214;47234 B16512.197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14414 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-960761) 67108864, degreeTerms% "14414 1;14415 \
    -1;43671 -1;44120 -2;45088 -1;44488 -2;46050 -4;46147 -2;46862 -1;46970 -2;47108 -1;44511 -1;4\
    6051 -2;46148 -1;46863 -2;46971 -4;47109 -2;47168 -1;47202 -2;47234 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14415 B16512.215;43671 B16512.216;44120 B16512.182;44120 B16512.217;45088 B16512.183;44488 B16\
    512.207;46050 B16512.184;46050 B16512.208;46147 B16512.185;44488 B16512.218;46050 B16512.186;4\
    6050 B16512.219;46147 B16512.187;46862 B16512.209;46970 B16512.188;46970 B16512.210;47108 B165\
    12.189;44511 B16512.220;46051 B16512.190;46051 B16512.221;46148 B16512.191;46863 B16512.211;46\
    971 B16512.192;46971 B16512.212;47109 B16512.193;46863 B16512.222;46971 B16512.194;46971 B1651\
    2.223;47109 B16512.195;47168 B16512.213;47202 B16512.196;47202 B16512.214;47234 B16512.197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16624


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3109743) 33554432, degreeTerms% "14419 1;14424 \
    -1;23455 -1;24117 -1;31990 -1;34643 -1;32001 -2;34654 -2;40276 -2;40870 -2;40290 -1;40881 -1;4\
    4725 -1;44781 -1;44121 -1;45097 -1;46040 -1;46161 -1;46062 -2;46171 -2;46983 -2;47122 -2;4699\
    7 -1;47136 -1;47203 -1;47235 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14424 B16512.215;23455 B16512.166;24117 B16512.167;31990 B16512.233;34643 B16512.169;32001 B16\
    512.170;34654 B16512.171;40276 B16512.172;40870 B16512.173;32001 B16512.174;34654 B16512.175;4\
    0276 B16512.176;40870 B16512.177;40290 B16512.178;40881 B16512.179;44725 B16512.180;44781 B165\
    12.181;44121 B16512.182;45097 B16512.183;46040 B16512.234;46161 B16512.185;46062 B16512.186;46\
    171 B16512.187;46983 B16512.188;47122 B16512.189;46062 B16512.190;46171 B16512.191;46983 B1651\
    2.192;47122 B16512.193;46997 B16512.194;47136 B16512.195;47203 B16512.196;47235 B16512.197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-6004959) 67108864, degreeTerms% "14419 1;14423 \
    -1;23473 -1;24117 -1;32017 -1;34643 -1;32021 -2;34654 -2;40314 -2;40870 -2;40323 -1;40881 -1;4\
    4747 -1;44781 -1;44142 -1;45097 -1;46070 -1;46161 -1;46075 -2;46171 -2;47014 -2;47122 -2;4702\
    4 -1;47136 -1;47215 -1;47235 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14423 B16512.215;23473 B16512.224;24117 B16512.167;32017 B16512.200;34643 B16512.169;32021 B16\
    512.225;34654 B16512.171;40314 B16512.202;40870 B16512.173;32021 B16512.226;34654 B16512.175;4\
    0314 B16512.204;40870 B16512.177;40323 B16512.227;40881 B16512.179;44747 B16512.206;44781 B165\
    12.181;44142 B16512.217;45097 B16512.183;46070 B16512.208;46161 B16512.185;46075 B16512.219;46\
    171 B16512.187;47014 B16512.210;47122 B16512.189;46075 B16512.221;46171 B16512.191;47014 B1651\
    2.212;47122 B16512.193;47024 B16512.223;47136 B16512.195;47215 B16512.214;47235 B16512.197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1440073) 33554432, degreeTerms% "14419 1;14422 \
    -1;30827 -1;31990 -1;32017 -1;34643 -1;39808 -2;40276 -2;40314 -2;40870 -2;44578 -1;44725 -1;4\
    4747 -1;44781 -1;44472 -1;46040 -1;46070 -1;46161 -1;46864 -2;46983 -2;47014 -2;47122 -2;4716\
    9 -1;47203 -1;47215 -1;47235 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14422 B16512.215;30827 B16512.199;31990 B16512.233;32017 B16512.200;34643 B16512.169;39808 B16\
    512.201;40276 B16512.172;40314 B16512.202;40870 B16512.173;39808 B16512.203;40276 B16512.176;4\
    0314 B16512.204;40870 B16512.177;44578 B16512.205;44725 B16512.180;44747 B16512.206;44781 B165\
    12.181;44472 B16512.207;46040 B16512.234;46070 B16512.208;46161 B16512.185;46864 B16512.209;46\
    983 B16512.188;47014 B16512.210;47122 B16512.189;46864 B16512.211;46983 B16512.192;47014 B1651\
    2.212;47122 B16512.193;47169 B16512.213;47203 B16512.196;47215 B16512.214;47235 B16512.197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2075425) 67108864, degreeTerms% "14419 1;14\
    421 -1;30854 -1;32001 -1;32021 -1;34654 -1;39808 -1;40276 -1;40314 -1;40870 -1;39815 -1;40\
    290 -1;40323 -1;40881 -1;44578 -1;44725 -1;44747 -1;44781 -1;44512 -1;46062 -1;46075 -1;46\
    171 -1;46864 -1;46983 -1;47014 -1;47122 -1;46872 -1;46997 -1;47024 -1;47136 -1;47169 -1;47\
    203 -1;47215 -1;47235 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14421 B16512.228;30854 B16512.229;32001 B16512.170;32021 B16512.225;34654 B16512.171;39808 B16\
    512.201;40276 B16512.172;40314 B16512.202;40870 B16512.173;39815 B16512.230;40290 B16512.178;4\
    0323 B16512.227;40881 B16512.179;44578 B16512.205;44725 B16512.180;44747 B16512.206;44781 B165\
    12.181;44512 B16512.218;46062 B16512.186;46075 B16512.219;46171 B16512.187;46864 B16512.209;46\
    983 B16512.188;47014 B16512.210;47122 B16512.189;46872 B16512.222;46997 B16512.194;47024 B1651\
    2.223;47136 B16512.195;47169 B16512.213;47203 B16512.196;47215 B16512.214;47235 B16512.197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2075425) 67108864, degreeTerms% "14419 1;14\
    421 -1;30854 -1;32001 -1;32021 -1;34654 -1;39808 -1;40276 -1;40314 -1;40870 -1;39815 -1;40\
    290 -1;40323 -1;40881 -1;44578 -1;44725 -1;44747 -1;44781 -1;44512 -1;46062 -1;46075 -1;46\
    171 -1;46864 -1;46983 -1;47014 -1;47122 -1;46872 -1;46997 -1;47024 -1;47136 -1;47169 -1;47\
    203 -1;47215 -1;47235 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14419 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1023777) 16777216, degreeTerms% "14419 1;14420 \
    -1;43672 -1;44121 -1;44142 -1;45097 -1;44472 -1;46040 -1;46070 -1;46161 -1;44512 -2;46062 -2;4\
    6075 -2;46171 -2;46864 -2;46983 -2;47014 -2;47122 -2;46872 -1;46997 -1;47024 -1;47136 -1;4716\
    9 -1;47203 -1;47215 -1;47235 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14420 B16512.215;43672 B16512.216;44121 B16512.182;44142 B16512.217;45097 B16512.183;44472 B16\
    512.207;46040 B16512.234;46070 B16512.208;46161 B16512.185;44512 B16512.218;46062 B16512.186;4\
    6075 B16512.219;46171 B16512.187;46864 B16512.209;46983 B16512.188;47014 B16512.210;47122 B165\
    12.189;44512 B16512.220;46062 B16512.190;46075 B16512.221;46171 B16512.191;46864 B16512.211;46\
    983 B16512.192;47014 B16512.212;47122 B16512.193;46872 B16512.222;46997 B16512.194;47024 B1651\
    2.223;47136 B16512.195;47169 B16512.213;47203 B16512.196;47215 B16512.214;47235 B16512.197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2331429) 67108864, degreeTerms% "14425 1;14430 \
    -1;23456 -1;24118 -1;31992 -2;34644 -2;40277 -1;40871 -1;32002 -1;34655 -1;40278 -2;40872 -2;4\
    4726 -1;44782 -1;44122 -1;45098 -1;46043 -2;46162 -2;46984 -1;47123 -1;46063 -1;46172 -1;4698\
    5 -2;47124 -2;47204 -1;47236 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14430 B16512.215;23456 B16512.166;24118 B16512.167;31992 B16512.233;34644 B16512.169;31992 B16\
    512.235;34644 B16512.171;40277 B16512.172;40871 B16512.173;32002 B16512.174;34655 B16512.175;4\
    0278 B16512.176;40872 B16512.177;40278 B16512.178;40872 B16512.179;44726 B16512.180;44782 B165\
    12.181;44122 B16512.182;45098 B16512.183;46043 B16512.234;46162 B16512.185;46043 B16512.236;46\
    162 B16512.187;46984 B16512.188;47123 B16512.189;46063 B16512.190;46172 B16512.191;46985 B1651\
    2.192;47124 B16512.193;46985 B16512.194;47124 B16512.195;47204 B16512.196;47236 B16512.197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1461981) 33554432, degreeTerms% "14425 1;14429 \
    -1;23474 -1;24118 -1;32018 -2;34644 -2;40315 -1;40871 -1;32022 -1;34655 -1;40316 -2;40872 -2;4\
    4748 -1;44782 -1;44143 -1;45098 -1;46071 -2;46162 -2;47015 -1;47123 -1;46076 -1;46172 -1;4701\
    6 -2;47124 -2;47216 -1;47236 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14429 B16512.215;23474 B16512.224;24118 B16512.167;32018 B16512.200;34644 B16512.169;32018 B16\
    512.225;34644 B16512.171;40315 B16512.202;40871 B16512.173;32022 B16512.226;34655 B16512.175;4\
    0316 B16512.204;40872 B16512.177;40316 B16512.227;40872 B16512.179;44748 B16512.206;44782 B165\
    12.181;44143 B16512.217;45098 B16512.183;46071 B16512.208;46162 B16512.185;46071 B16512.219;46\
    162 B16512.187;47015 B16512.210;47123 B16512.189;46076 B16512.221;46172 B16512.191;47016 B1651\
    2.212;47124 B16512.193;47016 B16512.223;47124 B16512.195;47216 B16512.214;47236 B16512.197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1944383) 67108864, degreeTerms% "14425 1;14\
    428 -1;30832 -1;31992 -1;32018 -1;34644 -1;39809 -1;40277 -1;40315 -1;40871 -1;39810 -1;40\
    278 -1;40316 -1;40872 -1;44579 -1;44726 -1;44748 -1;44782 -1;44480 -1;46043 -1;46071 -1;46\
    162 -1;46865 -1;46984 -1;47015 -1;47123 -1;46866 -1;46985 -1;47016 -1;47124 -1;47170 -1;47\
    204 -1;47216 -1;47236 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14428 B16512.231;30832 B16512.199;31992 B16512.233;32018 B16512.200;34644 B16512.169;39809 B16\
    512.201;40277 B16512.172;40315 B16512.202;40871 B16512.173;39810 B16512.203;40278 B16512.176;4\
    0316 B16512.204;40872 B16512.177;44579 B16512.205;44726 B16512.180;44748 B16512.206;44782 B165\
    12.181;44480 B16512.207;46043 B16512.234;46071 B16512.208;46162 B16512.185;46865 B16512.209;46\
    984 B16512.188;47015 B16512.210;47123 B16512.189;46866 B16512.211;46985 B16512.192;47016 B1651\
    2.212;47124 B16512.193;47170 B16512.213;47204 B16512.196;47216 B16512.214;47236 B16512.197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1944383) 67108864, degreeTerms% "14425 1;14\
    428 -1;30832 -1;31992 -1;32018 -1;34644 -1;39809 -1;40277 -1;40315 -1;40871 -1;39810 -1;40\
    278 -1;40316 -1;40872 -1;44579 -1;44726 -1;44748 -1;44782 -1;44480 -1;46043 -1;46071 -1;46\
    162 -1;46865 -1;46984 -1;47015 -1;47123 -1;46866 -1;46985 -1;47016 -1;47124 -1;47170 -1;47\
    204 -1;47216 -1;47236 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2887161) 67108864, degreeTerms% "14425 1;1\
    4427 -1;30855 -1;32002 -1;32022 -1;34655 -1;39810 -2;40278 -2;40316 -2;40872 -2;44579 -1;4\
    4726 -1;44748 -1;44782 -1;44513 -1;46063 -1;46076 -1;46172 -1;46866 -2;46985 -2;47016 -2;4\
    7124 -2;47170 -1;47204 -1;47216 -1;47236 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14427 B16512.215;30855 B16512.232;32002 B16512.174;32022 B16512.226;34655 B16512.175;39810 B16\
    512.203;40278 B16512.176;40316 B16512.204;40872 B16512.177;39810 B16512.230;40278 B16512.178;4\
    0316 B16512.227;40872 B16512.179;44579 B16512.205;44726 B16512.180;44748 B16512.206;44782 B165\
    12.181;44513 B16512.220;46063 B16512.190;46076 B16512.221;46172 B16512.191;46866 B16512.211;46\
    985 B16512.192;47016 B16512.212;47124 B16512.193;46866 B16512.222;46985 B16512.194;47016 B1651\
    2.223;47124 B16512.195;47170 B16512.213;47204 B16512.196;47216 B16512.214;47236 B16512.197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14425 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2061721) 67108864, degreeTerms% "14425 1;1\
    4426 -1;43673 -1;44122 -1;44143 -1;45098 -1;44480 -2;46043 -2;46071 -2;46162 -2;46865 -1;4\
    6984 -1;47015 -1;47123 -1;44513 -1;46063 -1;46076 -1;46172 -1;46866 -2;46985 -2;47016 -2;4\
    7124 -2;47170 -1;47204 -1;47216 -1;47236 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14426 B16512.215;43673 B16512.216;44122 B16512.182;44143 B16512.217;45098 B16512.183;44480 B16\
    512.207;46043 B16512.234;46071 B16512.208;46162 B16512.185;44480 B16512.218;46043 B16512.236;4\
    6071 B16512.219;46162 B16512.187;46865 B16512.209;46984 B16512.188;47015 B16512.210;47123 B165\
    12.189;44513 B16512.220;46063 B16512.190;46076 B16512.221;46172 B16512.191;46866 B16512.211;46\
    985 B16512.192;47016 B16512.212;47124 B16512.193;46866 B16512.222;46985 B16512.194;47016 B1651\
    2.223;47124 B16512.195;47170 B16512.213;47204 B16512.196;47216 B16512.214;47236 B16512.197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-80477) 8388608, degreeTerms% "14431 1;1443\
    6 -1;23457 -1;24119 -1;31993 -1;34646 -1;32003 -2;34657 -2;40280 -2;40873 -2;40292 -1;4088\
    3 -1;44728 -1;44783 -1;44108 -1;45090 -1;46041 -1;46163 -1;46053 -2;46173 -2;46986 -2;4712\
    5 -2;46998 -1;47137 -1;47205 -1;47237 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14436 B16512.215;23457 B16512.166;24119 B16512.167;31993 B16512.233;34646 B16512.169;32003 B16\
    512.235;34657 B16512.171;40280 B16512.172;40873 B16512.173;32003 B16512.237;34657 B16512.175;4\
    0280 B16512.176;40873 B16512.177;40292 B16512.178;40883 B16512.179;44728 B16512.180;44783 B165\
    12.181;44108 B16512.182;45090 B16512.183;46041 B16512.234;46163 B16512.185;46053 B16512.236;46\
    173 B16512.187;46986 B16512.188;47125 B16512.189;46053 B16512.238;46173 B16512.191;46986 B1651\
    2.192;47125 B16512.193;46998 B16512.194;47137 B16512.195;47205 B16512.196;47237 B16512.197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-569657) 67108864, degreeTerms% "14431 1;14435 \
    -1;23475 -1;24119 -1;32019 -1;34646 -1;32023 -2;34657 -2;40317 -2;40873 -2;40324 -1;40883 -1;4\
    4749 -1;44783 -1;44137 -1;45090 -1;46072 -1;46163 -1;46077 -2;46173 -2;47017 -2;47125 -2;4702\
    5 -1;47137 -1;47217 -1;47237 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14435 B16512.215;23475 B16512.224;24119 B16512.167;32019 B16512.200;34646 B16512.169;32023 B16\
    512.225;34657 B16512.171;40317 B16512.202;40873 B16512.173;32023 B16512.226;34657 B16512.175;4\
    0317 B16512.204;40873 B16512.177;40324 B16512.227;40883 B16512.179;44749 B16512.206;44783 B165\
    12.181;44137 B16512.217;45090 B16512.183;46072 B16512.208;46163 B16512.185;46077 B16512.219;46\
    173 B16512.187;47017 B16512.210;47125 B16512.189;46077 B16512.221;46173 B16512.191;47017 B1651\
    2.212;47125 B16512.193;47025 B16512.223;47137 B16512.195;47217 B16512.214;47237 B16512.197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-451673) 67108864, degreeTerms% "14431 1;14434 \
    -1;30833 -1;31993 -1;32019 -1;34646 -1;39811 -2;40280 -2;40317 -2;40873 -2;44580 -1;44728 -1;4\
    4749 -1;44783 -1;44476 -1;46041 -1;46072 -1;46163 -1;46867 -2;46986 -2;47017 -2;47125 -2;4717\
    1 -1;47205 -1;47217 -1;47237 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14434 B16512.215;30833 B16512.199;31993 B16512.233;32019 B16512.200;34646 B16512.169;39811 B16\
    512.201;40280 B16512.172;40317 B16512.202;40873 B16512.173;39811 B16512.203;40280 B16512.176;4\
    0317 B16512.204;40873 B16512.177;44580 B16512.205;44728 B16512.180;44749 B16512.206;44783 B165\
    12.181;44476 B16512.207;46041 B16512.234;46072 B16512.208;46163 B16512.185;46867 B16512.209;46\
    986 B16512.188;47017 B16512.210;47125 B16512.189;46867 B16512.211;46986 B16512.192;47017 B1651\
    2.212;47125 B16512.193;47171 B16512.213;47205 B16512.196;47217 B16512.214;47237 B16512.197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-474865) 33554432, degreeTerms% "14431 1;14\
    433 -1;30856 -1;32003 -1;32023 -1;34657 -1;39811 -1;40280 -1;40317 -1;40873 -1;39816 -1;40\
    292 -1;40324 -1;40883 -1;44580 -1;44728 -1;44749 -1;44783 -1;44502 -1;46053 -1;46077 -1;46\
    173 -1;46867 -1;46986 -1;47017 -1;47125 -1;46873 -1;46998 -1;47025 -1;47137 -1;47171 -1;47\
    205 -1;47217 -1;47237 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14433 B16512.228;30856 B16512.229;32003 B16512.235;32023 B16512.225;34657 B16512.171;39811 B16\
    512.201;40280 B16512.172;40317 B16512.202;40873 B16512.173;39816 B16512.230;40292 B16512.178;4\
    0324 B16512.227;40883 B16512.179;44580 B16512.205;44728 B16512.180;44749 B16512.206;44783 B165\
    12.181;44502 B16512.218;46053 B16512.236;46077 B16512.219;46173 B16512.187;46867 B16512.209;46\
    986 B16512.188;47017 B16512.210;47125 B16512.189;46873 B16512.222;46998 B16512.194;47025 B1651\
    2.223;47137 B16512.195;47171 B16512.213;47205 B16512.196;47217 B16512.214;47237 B16512.197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16624
end
end
end
