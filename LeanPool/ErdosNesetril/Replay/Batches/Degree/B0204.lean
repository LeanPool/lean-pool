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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows12480
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows13248
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P062

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0204 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13056


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11033 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5221869) 67108864, degreeTerms% "11033 1;11\
    038 -1;19253 -1;20681 -1;21219 -1;21409 -1;27914 -1;29958 -1;33637 -1;34437 -1;27930 -1;29\
    969 -1;33645 -1;34446 -1;33845 -1;37526 -1;40451 -1;40609 -1;35038 -1;35491 -1;36206 -1;36\
    444 -1;39281 -1;41520 -1;42193 -1;42421 -1;39318 -1;41529 -1;42201 -1;42431 -1;40561 -1;42\
    908 -1;43012 -1;43060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11038 B13056.0;19253 B13056.1;20681 B13056.2;21219 B13056.3;21409 B13056.4;27914 B13056.5;2995\
    8 B13056.6;33637 B13056.7;34437 B13056.8;27930 B13056.9;29969 B13056.10;33645 B13056.11;34446 \
    B13056.12;33845 B13056.13;37526 B13056.14;40451 B13056.15;40609 B13056.16;35038 B13056.17;3549\
    1 B13056.18;36206 B13056.19;36444 B13056.20;39281 B13056.21;41520 B13056.22;42193 B13056.23;42\
    421 B13056.24;39318 B13056.25;41529 B13056.26;42201 B13056.27;42431 B13056.28;40561 B13056.29;\
    42908 B13056.30;43012 B13056.31;43060 B13056.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11033 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (3203675) 67108864, degreeTerms% "11033 1;11037 -\
    1;20935 -1;21202 -1;21219 -1;21409 -1;33133 -1;33603 -1;33637 -1;34437 -1;33143 -1;33624 -1;33\
    645 -1;34446 -1;40353 -1;40437 -1;40451 -1;40609 -1;35891 -1;36195 -1;36206 -1;36444 -1;42069 \
    -1;42166 -1;42193 -1;42421 -1;42079 -1;42177 -1;42201 -1;42431 -1;42946 -1;43003 -1;43012 -1;4\
    3060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11037 B13056.0;20935 B13056.33;21202 B13056.34;21219 B13056.3;21409 B13056.4;33133 B13056\
      .35;33603 B13056.36;33637 B13056.7;34437 B13056.8;33143 B13056.37;33624 B13056.38;33645 \
      B13056.11;34446 B13056.12;40353 B13056.39;40437 B13056.40;40451 B13056.15;40609 B13056.1\
      6;35891 B13056.41;36195 B13056.42;36206 B13056.19;36444 B13056.20;42069 B13056.43;42166 \
      B13056.44;42193 B13056.23;42421 B13056.24;42079 B13056.45;42177 B13056.46;42201 B13056.2\
      7;42431 B13056.28;42946 B13056.47;43003 B13056.48;43012 B13056.31;43060 B13056.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11033 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (996737) 67108864, degreeTerms% "11033 1;1103\
    6 -1;22811 -1;27874 -1;27914 -1;29958 -1;33133 -1;33603 -1;33637 -1;34437 -1;23915 -1;3383\
    4 -1;33845 -1;37526 -1;40353 -1;40437 -1;40451 -1;40609 -1;31518 -1;39270 -1;39281 -1;4152\
    0 -1;42069 -1;42166 -1;42193 -1;42421 -1;34394 -1;40552 -1;40561 -1;42908 -1;42946 -1;4300\
    3 -1;43012 -1;43060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11036 B13056.0;22811 B13056.49;27874 B13056.50;27914 B13056.5;29958 B13056.6;33133 B13056\
      .35;33603 B13056.36;33637 B13056.7;34437 B13056.8;23915 B13056.51;33834 B13056.52;33845 \
      B13056.13;37526 B13056.14;40353 B13056.39;40437 B13056.40;40451 B13056.15;40609 B13056.1\
      6;31518 B13056.53;39270 B13056.54;39281 B13056.21;41520 B13056.22;42069 B13056.43;42166 \
      B13056.44;42193 B13056.23;42421 B13056.24;34394 B13056.55;40552 B13056.56;40561 B13056.2\
      9;42908 B13056.30;42946 B13056.47;43003 B13056.48;43012 B13056.31;43060 B13056.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11033 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-406675) 16777216, degreeTerms% "11033 1;11035 -\
    1;22832 -1;27897 -1;27930 -1;29969 -1;33143 -1;33624 -1;33645 -1;34446 -1;23915 -1;33834 -1;33\
    845 -1;37526 -1;40353 -1;40437 -1;40451 -1;40609 -1;31532 -1;39311 -1;39318 -1;41529 -1;42079 \
    -1;42177 -1;42201 -1;42431 -1;34394 -1;40552 -1;40561 -1;42908 -1;42946 -1;43003 -1;43012 -1;4\
    3060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11035 B13056.0;22832 B13056.57;27897 B13056.58;27930 B13056.9;29969 B13056.10;33143 B13056.37;\
    33624 B13056.38;33645 B13056.11;34446 B13056.12;23915 B13056.51;33834 B13056.52;33845 B13056.1\
    3;37526 B13056.14;40353 B13056.39;40437 B13056.40;40451 B13056.15;40609 B13056.16;31532 B13056\
    .59;39311 B13056.60;39318 B13056.25;41529 B13056.26;42079 B13056.45;42177 B13056.46;42201 B130\
    56.27;42431 B13056.28;34394 B13056.55;40552 B13056.56;40561 B13056.29;42908 B13056.30;42946 B1\
    3056.47;43003 B13056.48;43012 B13056.31;43060 B13056.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11033 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3658151) 67108864, degreeTerms% "11033 1;11\
    034 -1;30315 -1;35029 -1;35038 -1;35491 -1;35891 -1;36195 -1;36206 -1;36444 -1;31518 -1;39\
    270 -1;39281 -1;41520 -1;42069 -1;42166 -1;42193 -1;42421 -1;31532 -1;39311 -1;39318 -1;41\
    529 -1;42079 -1;42177 -1;42201 -1;42431 -1;34394 -1;40552 -1;40561 -1;42908 -1;42946 -1;43\
    003 -1;43012 -1;43060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11034 B13056.0;30315 B13056.61;35029 B13056.62;35038 B13056.17;35491 B13056.18;35891 B130\
      56.41;36195 B13056.42;36206 B13056.19;36444 B13056.20;31518 B13056.53;39270 B13056.54;39\
      281 B13056.21;41520 B13056.22;42069 B13056.43;42166 B13056.44;42193 B13056.23;42421 B130\
      56.24;31532 B13056.59;39311 B13056.60;39318 B13056.25;41529 B13056.26;42079 B13056.45;42\
      177 B13056.46;42201 B13056.27;42431 B13056.28;34394 B13056.55;40552 B13056.56;40561 B130\
      56.29;42908 B13056.30;42946 B13056.47;43003 B13056.48;43012 B13056.31;43060 B13056.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11040 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2116251) 33554432, degreeTerms% "11040 1;11\
    046 -1;19240 -1;20682 -1;21203 -1;21410 -1;27878 -1;29960 -1;33605 -1;34439 -1;27893 -1;29\
    967 -1;33622 -1;34445 -1;33838 -1;37528 -1;40438 -1;40610 -1;35030 -1;35492 -1;36196 -1;36\
    445 -1;39273 -1;41521 -1;42167 -1;42422 -1;39301 -1;41528 -1;42176 -1;42430 -1;40555 -1;42\
    909 -1;43004 -1;43061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11046 B13056.0;19240 B13056.63;20682 B13056.2;21203 B13056.34;21410 B13056.4;27878 B13056\
      .50;29960 B13056.6;33605 B13056.36;34439 B13056.8;27893 B13056.58;29967 B13056.10;33622 \
      B13056.38;34445 B13056.12;33838 B13056.52;37528 B13056.14;40438 B13056.40;40610 B13056.1\
      6;35030 B13056.62;35492 B13056.18;36196 B13056.42;36445 B13056.20;39273 B13056.54;41521 \
      B13056.22;42167 B13056.44;42422 B13056.24;39301 B13056.60;41528 B13056.26;42176 B13056.4\
      6;42430 B13056.28;40555 B13056.56;42909 B13056.30;43004 B13056.48;43061 B13056.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11040 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1392707) 16777216, degreeTerms% "11040 1;11\
    045 -1;19254 -1;20682 -1;21220 -1;21410 -1;27918 -1;29960 -1;33639 -1;34439 -1;27921 -1;29\
    967 -1;33643 -1;34445 -1;33848 -1;37528 -1;40452 -1;40610 -1;35039 -1;35492 -1;36207 -1;36\
    445 -1;39284 -1;41521 -1;42194 -1;42422 -1;39302 -1;41528 -1;42200 -1;42430 -1;40564 -1;42\
    909 -1;43013 -1;43061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11045 B13056.0;19254 B13056.1;20682 B13056.2;21220 B13056.3;21410 B13056.4;27918 B13056.5;2996\
    0 B13056.6;33639 B13056.7;34439 B13056.8;27921 B13056.9;29967 B13056.10;33643 B13056.11;34445 \
    B13056.12;33848 B13056.13;37528 B13056.14;40452 B13056.15;40610 B13056.16;35039 B13056.17;3549\
    2 B13056.18;36207 B13056.19;36445 B13056.20;39284 B13056.21;41521 B13056.22;42194 B13056.23;42\
    422 B13056.24;39302 B13056.25;41528 B13056.26;42200 B13056.27;42430 B13056.28;40564 B13056.29;\
    42909 B13056.30;43013 B13056.31;43061 B13056.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11040 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (72227) 16777216, degreeTerms% "11040 1;1104\
    4 -1;20936 -1;21203 -1;21220 -1;21410 -1;33135 -1;33605 -1;33639 -1;34439 -1;33141 -1;3362\
    2 -1;33643 -1;34445 -1;40354 -1;40438 -1;40452 -1;40610 -1;35892 -1;36196 -1;36207 -1;3644\
    5 -1;42070 -1;42167 -1;42194 -1;42422 -1;42078 -1;42176 -1;42200 -1;42430 -1;42947 -1;4300\
    4 -1;43013 -1;43061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11044 B13056.0;20936 B13056.64;21203 B13056.34;21220 B13056.3;21410 B13056.4;33135 B13056\
      .35;33605 B13056.36;33639 B13056.7;34439 B13056.8;33141 B13056.37;33622 B13056.38;33643 \
      B13056.11;34445 B13056.12;40354 B13056.39;40438 B13056.40;40452 B13056.15;40610 B13056.1\
      6;35892 B13056.65;36196 B13056.42;36207 B13056.19;36445 B13056.20;42070 B13056.43;42167 \
      B13056.44;42194 B13056.23;42422 B13056.24;42078 B13056.45;42176 B13056.46;42200 B13056.2\
      7;42430 B13056.28;42947 B13056.47;43004 B13056.48;43013 B13056.31;43061 B13056.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11040 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1063881) 67108864, degreeTerms% "11040 1;11043 -\
    1;22815 -1;27878 -1;27918 -1;29960 -1;33135 -1;33605 -1;33639 -1;34439 -1;23918 -1;33838 -1;33\
    848 -1;37528 -1;40354 -1;40438 -1;40452 -1;40610 -1;31521 -1;39273 -1;39284 -1;41521 -1;42070 \
    -1;42167 -1;42194 -1;42422 -1;34398 -1;40555 -1;40564 -1;42909 -1;42947 -1;43004 -1;43013 -1;4\
    3061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11043 B13056.0;22815 B13056.49;27878 B13056.50;27918 B13056.5;29960 B13056.6;33135 B13056\
      .35;33605 B13056.36;33639 B13056.7;34439 B13056.8;23918 B13056.51;33838 B13056.52;33848 \
      B13056.13;37528 B13056.14;40354 B13056.39;40438 B13056.40;40452 B13056.15;40610 B13056.1\
      6;31521 B13056.66;39273 B13056.54;39284 B13056.21;41521 B13056.22;42070 B13056.43;42167 \
      B13056.44;42194 B13056.23;42422 B13056.24;34398 B13056.55;40555 B13056.56;40564 B13056.2\
      9;42909 B13056.30;42947 B13056.47;43004 B13056.48;43013 B13056.31;43061 B13056.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11040 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-219527) 33554432, degreeTerms% "11040 1;11042 -\
    1;22821 -1;27893 -1;27921 -1;29967 -1;33141 -1;33622 -1;33643 -1;34445 -1;23918 -1;33838 -1;33\
    848 -1;37528 -1;40354 -1;40438 -1;40452 -1;40610 -1;31527 -1;39301 -1;39302 -1;41528 -1;42078 \
    -1;42176 -1;42200 -1;42430 -1;34398 -1;40555 -1;40564 -1;42909 -1;42947 -1;43004 -1;43013 -1;4\
    3061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11042 B13056.0;22821 B13056.57;27893 B13056.58;27921 B13056.9;29967 B13056.10;33141 B13056.37;\
    33622 B13056.38;33643 B13056.11;34445 B13056.12;23918 B13056.51;33838 B13056.52;33848 B13056.1\
    3;37528 B13056.14;40354 B13056.39;40438 B13056.40;40452 B13056.15;40610 B13056.16;31527 B13056\
    .67;39301 B13056.60;39302 B13056.25;41528 B13056.26;42078 B13056.45;42176 B13056.46;42200 B130\
    56.27;42430 B13056.28;34398 B13056.55;40555 B13056.56;40564 B13056.29;42909 B13056.30;42947 B1\
    3056.47;43004 B13056.48;43013 B13056.31;43061 B13056.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11040 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-696495) 16777216, degreeTerms% "11040 1;11\
    041 -1;30318 -1;35030 -1;35039 -1;35492 -1;35892 -1;36196 -1;36207 -1;36445 -1;31521 -1;39\
    273 -1;39284 -1;41521 -1;42070 -1;42167 -1;42194 -1;42422 -1;31527 -1;39301 -1;39302 -1;41\
    528 -1;42078 -1;42176 -1;42200 -1;42430 -1;34398 -1;40555 -1;40564 -1;42909 -1;42947 -1;43\
    004 -1;43013 -1;43061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11041 B13056.0;30318 B13056.61;35030 B13056.62;35039 B13056.17;35492 B13056.18;35892 B130\
      56.65;36196 B13056.42;36207 B13056.19;36445 B13056.20;31521 B13056.66;39273 B13056.54;39\
      284 B13056.21;41521 B13056.22;42070 B13056.43;42167 B13056.44;42194 B13056.23;42422 B130\
      56.24;31527 B13056.67;39301 B13056.60;39302 B13056.25;41528 B13056.26;42078 B13056.45;42\
      176 B13056.46;42200 B13056.27;42430 B13056.28;34398 B13056.55;40555 B13056.56;40564 B130\
      56.29;42909 B13056.30;42947 B13056.47;43004 B13056.48;43013 B13056.31;43061 B13056.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11047 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (443763) 67108864, degreeTerms% "11047 1;11052 -\
    1;19241 -1;20683 -1;21211 -1;21411 -1;27898 -2;29977 -2;33626 -2;34448 -2;33871 -1;37535 -1;40\
    439 -1;40611 -1;35011 -1;35479 -1;36182 -1;36432 -1;39330 -2;41530 -2;42178 -2;42432 -2;40575 \
    -1;42910 -1;43005 -1;43062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11052 B13056.0;19241 B13056.63;20683 B13056.2;21211 B13056.34;21411 B13056.4;27898 B13056\
      .50;29977 B13056.6;33626 B13056.36;34448 B13056.8;27898 B13056.58;29977 B13056.10;33626 \
      B13056.38;34448 B13056.12;33871 B13056.52;37535 B13056.14;40439 B13056.40;40611 B13056.1\
      6;35011 B13056.62;35479 B13056.18;36182 B13056.42;36432 B13056.20;39330 B13056.54;41530 \
      B13056.22;42178 B13056.44;42432 B13056.24;39330 B13056.60;41530 B13056.26;42178 B13056.4\
      6;42432 B13056.28;40575 B13056.56;42910 B13056.30;43005 B13056.48;43062 B13056.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11047 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-184435) 67108864, degreeTerms% "11047 1;11051 \
    -1;19255 -1;20683 -1;21222 -1;21411 -1;27931 -2;29977 -2;33647 -2;34448 -2;33876 -1;37535 -1;4\
    0453 -1;40611 -1;35032 -1;35479 -1;36198 -1;36432 -1;39342 -2;41530 -2;42202 -2;42432 -2;4058\
    2 -1;42910 -1;43014 -1;43062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11051 B13056.0;19255 B13056.1;20683 B13056.2;21222 B13056.3;21411 B13056.4;27931 B13056.5;2997\
    7 B13056.6;33647 B13056.7;34448 B13056.8;27931 B13056.9;29977 B13056.10;33647 B13056.11;34448 \
    B13056.12;33876 B13056.13;37535 B13056.14;40453 B13056.15;40611 B13056.16;35032 B13056.17;3547\
    9 B13056.18;36198 B13056.19;36432 B13056.20;39342 B13056.21;41530 B13056.22;42202 B13056.23;42\
    432 B13056.24;39342 B13056.25;41530 B13056.26;42202 B13056.27;42432 B13056.28;40582 B13056.29;\
    42910 B13056.30;43014 B13056.31;43062 B13056.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11047 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-895289) 16777216, degreeTerms% "11047 1;11050 \
    -1;20951 -1;21211 -1;21222 -1;21411 -1;33145 -2;33626 -2;33647 -2;34448 -2;40355 -1;40439 -1;4\
    0453 -1;40611 -1;35898 -1;36182 -1;36198 -1;36432 -1;42071 -2;42178 -2;42202 -2;42432 -2;4294\
    8 -1;43005 -1;43014 -1;43062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11050 B13056.0;20951 B13056.33;21211 B13056.34;21222 B13056.3;21411 B13056.4;33145 B13056\
      .35;33626 B13056.36;33647 B13056.7;34448 B13056.8;33145 B13056.37;33626 B13056.38;33647 \
      B13056.11;34448 B13056.12;40355 B13056.39;40439 B13056.40;40453 B13056.15;40611 B13056.1\
      6;35898 B13056.41;36182 B13056.42;36198 B13056.19;36432 B13056.20;42071 B13056.43;42178 \
      B13056.44;42202 B13056.23;42432 B13056.24;42071 B13056.68;42178 B13056.46;42202 B13056.2\
      7;42432 B13056.28;42948 B13056.47;43005 B13056.48;43014 B13056.31;43062 B13056.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11047 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (530065) 67108864, degreeTerms% "11047 1;11049 -\
    1;22841 -1;27898 -1;27931 -1;29977 -1;33145 -1;33626 -1;33647 -1;34448 -1;23930 -1;33871 -1;33\
    876 -1;37535 -1;40355 -1;40439 -1;40453 -1;40611 -1;31530 -1;39330 -1;39342 -1;41530 -1;42071 \
    -1;42178 -1;42202 -1;42432 -1;34415 -1;40575 -1;40582 -1;42910 -1;42948 -1;43005 -1;43014 -1;4\
    3062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11049 B13056.69;22841 B13056.49;27898 B13056.50;27931 B13056.5;29977 B13056.6;33145 B13056.35;\
    33626 B13056.36;33647 B13056.7;34448 B13056.8;23930 B13056.51;33871 B13056.52;33876 B13056.13;\
    37535 B13056.14;40355 B13056.39;40439 B13056.40;40453 B13056.15;40611 B13056.16;31530 B13056.5\
    3;39330 B13056.54;39342 B13056.21;41530 B13056.22;42071 B13056.43;42178 B13056.44;42202 B13056\
    .23;42432 B13056.24;34415 B13056.55;40575 B13056.56;40582 B13056.29;42910 B13056.30;42948 B130\
    56.47;43005 B13056.48;43014 B13056.31;43062 B13056.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (530065) 67108864, degreeTerms% "11047 1;11049 -\
    1;22841 -1;27898 -1;27931 -1;29977 -1;33145 -1;33626 -1;33647 -1;34448 -1;23930 -1;33871 -1;33\
    876 -1;37535 -1;40355 -1;40439 -1;40453 -1;40611 -1;31530 -1;39330 -1;39342 -1;41530 -1;42071 \
    -1;42178 -1;42202 -1;42432 -1;34415 -1;40575 -1;40582 -1;42910 -1;42948 -1;43005 -1;43014 -1;4\
    3062 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13072


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11047 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-314595) 67108864, degreeTerms% "11047 1;11048 -\
    1;30302 -1;35011 -1;35032 -1;35479 -1;35898 -1;36182 -1;36198 -1;36432 -1;31530 -2;39330 -2;39\
    342 -2;41530 -2;42071 -2;42178 -2;42202 -2;42432 -2;34415 -1;40575 -1;40582 -1;42910 -1;42948 \
    -1;43005 -1;43014 -1;43062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11048 B13056.0;30302 B13056.61;35011 B13056.62;35032 B13056.17;35479 B13056.18;35898 B130\
      56.41;36182 B13056.42;36198 B13056.19;36432 B13056.20;31530 B13056.53;39330 B13056.54;39\
      342 B13056.21;41530 B13056.22;42071 B13056.43;42178 B13056.44;42202 B13056.23;42432 B130\
      56.24;31530 B13056.67;39330 B13056.60;39342 B13056.25;41530 B13056.26;42071 B13056.68;42\
      178 B13056.46;42202 B13056.27;42432 B13056.28;34415 B13056.55;40575 B13056.56;40582 B130\
      56.29;42910 B13056.30;42948 B13056.47;43005 B13056.48;43014 B13056.31;43062 B13056.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11053 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1284343) 67108864, degreeTerms% "11053 1;11057 \
    -1;19244 -1;20685 -1;21213 -1;21412 -1;27904 -2;29978 -2;33629 -2;34449 -2;33873 -1;37536 -1;4\
    0441 -1;40612 -1;35014 -1;35482 -1;36184 -1;36434 -1;39333 -2;41531 -2;42181 -2;42433 -2;4057\
    7 -1;42911 -1;43007 -1;43063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11057 B13056.70;19244 B13056.63;20685 B13056.2;21213 B13056.34;21412 B13056.4;27904 B13056.50;\
    29978 B13056.6;33629 B13056.36;34449 B13056.8;27904 B13056.58;29978 B13056.10;33629 B13056.38;\
    34449 B13056.12;33873 B13056.52;37536 B13056.14;40441 B13056.40;40612 B13056.16;35014 B13056.6\
    2;35482 B13056.18;36184 B13056.42;36434 B13056.20;39333 B13056.54;41531 B13056.22;42181 B13056\
    .44;42433 B13056.24;39333 B13056.60;41531 B13056.26;42181 B13056.46;42433 B13056.28;40577 B130\
    56.56;42911 B13056.30;43007 B13056.48;43063 B13056.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1284343) 67108864, degreeTerms% "11053 1;11057 \
    -1;19244 -1;20685 -1;21213 -1;21412 -1;27904 -2;29978 -2;33629 -2;34449 -2;33873 -1;37536 -1;4\
    0441 -1;40612 -1;35014 -1;35482 -1;36184 -1;36434 -1;39333 -2;41531 -2;42181 -2;42433 -2;4057\
    7 -1;42911 -1;43007 -1;43063 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11053 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-987233) 33554432, degreeTerms% "11053 1;11056 -\
    1;20952 -1;21213 -2;21412 -1;33146 -2;33629 -4;34449 -2;40356 -1;40441 -2;40612 -1;35900 -1;36\
    184 -2;36434 -1;42073 -2;42181 -4;42433 -2;42949 -1;43007 -2;43063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11056 B13056.0;20952 B13056.33;21213 B13056.34;21213 B13056.3;21412 B13056.4;33146 B13056\
      .35;33629 B13056.36;33629 B13056.7;34449 B13056.8;33146 B13056.37;33629 B13056.38;33629 \
      B13056.11;34449 B13056.12;40356 B13056.39;40441 B13056.40;40441 B13056.15;40612 B13056.1\
      6;35900 B13056.41;36184 B13056.42;36184 B13056.19;36434 B13056.20;42073 B13056.43;42181 \
      B13056.44;42181 B13056.23;42433 B13056.24;42073 B13056.68;42181 B13056.46;42181 B13056.2\
      7;42433 B13056.28;42949 B13056.47;43007 B13056.48;43007 B13056.31;43063 B13056.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11053 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1391641) 67108864, degreeTerms% "11053 1;11055 \
    -1;22842 -1;27904 -2;29978 -1;33146 -1;33629 -2;34449 -1;23931 -1;33873 -2;37536 -1;40356 -1;4\
    0441 -2;40612 -1;31531 -1;39333 -2;41531 -1;42073 -1;42181 -2;42433 -1;34416 -1;40577 -2;4291\
    1 -1;42949 -1;43007 -2;43063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11055 B13056.69;22842 B13056.49;27904 B13056.50;27904 B13056.5;29978 B13056.6;33146 B13056.35;\
    33629 B13056.36;33629 B13056.7;34449 B13056.8;23931 B13056.51;33873 B13056.52;33873 B13056.13;\
    37536 B13056.14;40356 B13056.39;40441 B13056.40;40441 B13056.15;40612 B13056.16;31531 B13056.5\
    3;39333 B13056.54;39333 B13056.21;41531 B13056.22;42073 B13056.43;42181 B13056.44;42181 B13056\
    .23;42433 B13056.24;34416 B13056.55;40577 B13056.56;40577 B13056.29;42911 B13056.30;42949 B130\
    56.47;43007 B13056.48;43007 B13056.31;43063 B13056.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1391641) 67108864, degreeTerms% "11053 1;11055 \
    -1;22842 -1;27904 -2;29978 -1;33146 -1;33629 -2;34449 -1;23931 -1;33873 -2;37536 -1;40356 -1;4\
    0441 -2;40612 -1;31531 -1;39333 -2;41531 -1;42073 -1;42181 -2;42433 -1;34416 -1;40577 -2;4291\
    1 -1;42949 -1;43007 -2;43063 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11053 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2435205) 33554432, degreeTerms% "11053 1;11054 \
    -1;30303 -1;35014 -2;35482 -1;35900 -1;36184 -2;36434 -1;31531 -2;39333 -4;41531 -2;42073 -2;4\
    2181 -4;42433 -2;34416 -1;40577 -2;42911 -1;42949 -1;43007 -2;43063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11054 B13056.0;30303 B13056.61;35014 B13056.62;35014 B13056.17;35482 B13056.18;35900 B130\
      56.41;36184 B13056.42;36184 B13056.19;36434 B13056.20;31531 B13056.53;39333 B13056.54;39\
      333 B13056.21;41531 B13056.22;42073 B13056.43;42181 B13056.44;42181 B13056.23;42433 B130\
      56.24;31531 B13056.67;39333 B13056.60;39333 B13056.25;41531 B13056.26;42073 B13056.68;42\
      181 B13056.46;42181 B13056.27;42433 B13056.28;34416 B13056.55;40577 B13056.56;40577 B130\
      56.29;42911 B13056.30;42949 B13056.47;43007 B13056.48;43007 B13056.31;43063 B13056.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11058 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2509255) 67108864, degreeTerms% "11058 1;11\
    064 -1;19245 -1;20687 -1;21214 -1;21413 -1;27901 -1;29979 -1;33630 -1;34450 -1;27905 -1;29\
    981 -1;33632 -1;34451 -1;33864 -1;37538 -1;40444 -1;40615 -1;35016 -1;35485 -1;36187 -1;36\
    437 -1;39304 -1;41534 -1;42185 -1;42437 -1;39325 -1;41535 -1;42186 -1;42438 -1;40572 -1;42\
    912 -1;43008 -1;43064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11064 B13056.0;19245 B13056.63;20687 B13056.2;21214 B13056.34;21413 B13056.4;27901 B13056\
      .50;29979 B13056.6;33630 B13056.36;34450 B13056.8;27905 B13056.58;29981 B13056.10;33632 \
      B13056.38;34451 B13056.12;33864 B13056.52;37538 B13056.14;40444 B13056.40;40615 B13056.1\
      6;35016 B13056.62;35485 B13056.18;36187 B13056.42;36437 B13056.20;39304 B13056.54;41534 \
      B13056.22;42185 B13056.44;42437 B13056.24;39325 B13056.60;41535 B13056.26;42186 B13056.4\
      6;42438 B13056.28;40572 B13056.56;42912 B13056.30;43008 B13056.48;43064 B13056.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11058 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-15882341) 67108864, degreeTerms% "11058 1;1\
    1063 -1;19256 -1;20687 -1;21223 -1;21413 -1;27922 -1;29979 -1;33648 -1;34450 -1;27932 -1;2\
    9981 -1;33650 -1;34451 -1;33866 -1;37538 -1;40456 -1;40615 -1;35034 -1;35485 -1;36201 -1;3\
    6437 -1;39307 -1;41534 -1;42206 -1;42437 -1;39328 -1;41535 -1;42207 -1;42438 -1;40574 -1;4\
    2912 -1;43015 -1;43064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11063 B13056.0;19256 B13056.1;20687 B13056.2;21223 B13056.3;21413 B13056.4;27922 B13056.5;2997\
    9 B13056.6;33648 B13056.7;34450 B13056.8;27932 B13056.9;29981 B13056.10;33650 B13056.11;34451 \
    B13056.12;33866 B13056.13;37538 B13056.14;40456 B13056.15;40615 B13056.16;35034 B13056.17;3548\
    5 B13056.18;36201 B13056.19;36437 B13056.20;39307 B13056.21;41534 B13056.22;42206 B13056.23;42\
    437 B13056.24;39328 B13056.25;41535 B13056.26;42207 B13056.27;42438 B13056.28;40574 B13056.29;\
    42912 B13056.30;43015 B13056.31;43064 B13056.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11058 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (2196249) 67108864, degreeTerms% "11058 1;11062 -\
    1;20937 -1;21214 -1;21223 -1;21413 -1;33147 -1;33630 -1;33648 -1;34450 -1;33149 -1;33632 -1;33\
    650 -1;34451 -1;40358 -1;40444 -1;40456 -1;40615 -1;35890 -1;36187 -1;36201 -1;36437 -1;42076 \
    -1;42185 -1;42206 -1;42437 -1;42077 -1;42186 -1;42207 -1;42438 -1;42950 -1;43008 -1;43015 -1;4\
    3064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11062 B13056.0;20937 B13056.33;21214 B13056.34;21223 B13056.3;21413 B13056.4;33147 B13056\
      .35;33630 B13056.36;33648 B13056.7;34450 B13056.8;33149 B13056.37;33632 B13056.38;33650 \
      B13056.11;34451 B13056.12;40358 B13056.39;40444 B13056.40;40456 B13056.15;40615 B13056.1\
      6;35890 B13056.41;36187 B13056.42;36201 B13056.19;36437 B13056.20;42076 B13056.43;42185 \
      B13056.44;42206 B13056.23;42437 B13056.24;42077 B13056.68;42186 B13056.46;42207 B13056.2\
      7;42438 B13056.28;42950 B13056.47;43008 B13056.48;43015 B13056.31;43064 B13056.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11058 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1942339) 67108864, degreeTerms% "11058 1;11\
    061 -1;22824 -1;27901 -1;27922 -1;29979 -1;33147 -1;33630 -1;33648 -1;34450 -1;23927 -1;33\
    864 -1;33866 -1;37538 -1;40358 -1;40444 -1;40456 -1;40615 -1;31525 -1;39304 -1;39307 -1;41\
    534 -1;42076 -1;42185 -1;42206 -1;42437 -1;34412 -1;40572 -1;40574 -1;42912 -1;42950 -1;43\
    008 -1;43015 -1;43064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11061 B13056.0;22824 B13056.49;27901 B13056.50;27922 B13056.5;29979 B13056.6;33147 B13056\
      .35;33630 B13056.36;33648 B13056.7;34450 B13056.8;23927 B13056.51;33864 B13056.52;33866 \
      B13056.13;37538 B13056.14;40358 B13056.39;40444 B13056.40;40456 B13056.15;40615 B13056.1\
      6;31525 B13056.53;39304 B13056.54;39307 B13056.21;41534 B13056.22;42076 B13056.43;42185 \
      B13056.44;42206 B13056.23;42437 B13056.24;34412 B13056.55;40572 B13056.56;40574 B13056.2\
      9;42912 B13056.30;42950 B13056.47;43008 B13056.48;43015 B13056.31;43064 B13056.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11058 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (2705587) 67108864, degreeTerms% "11058 1;11\
    060 -1;22838 -1;27905 -1;27932 -1;29981 -1;33149 -1;33632 -1;33650 -1;34451 -1;23927 -1;33\
    864 -1;33866 -1;37538 -1;40358 -1;40444 -1;40456 -1;40615 -1;31535 -1;39325 -1;39328 -1;41\
    535 -1;42077 -1;42186 -1;42207 -1;42438 -1;34412 -1;40572 -1;40574 -1;42912 -1;42950 -1;43\
    008 -1;43015 -1;43064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11060 B13056.0;22838 B13056.57;27905 B13056.58;27932 B13056.9;29981 B13056.10;33149 B13056.37;\
    33632 B13056.38;33650 B13056.11;34451 B13056.12;23927 B13056.51;33864 B13056.52;33866 B13056.1\
    3;37538 B13056.14;40358 B13056.39;40444 B13056.40;40456 B13056.15;40615 B13056.16;31535 B13056\
    .67;39325 B13056.60;39328 B13056.25;41535 B13056.26;42077 B13056.68;42186 B13056.46;42207 B130\
    56.27;42438 B13056.28;34412 B13056.55;40572 B13056.56;40574 B13056.29;42912 B13056.30;42950 B1\
    3056.47;43008 B13056.48;43015 B13056.31;43064 B13056.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11058 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2823603) 67108864, degreeTerms% "11058 1;1\
    1059 -1;30307 -1;35016 -1;35034 -1;35485 -1;35890 -1;36187 -1;36201 -1;36437 -1;31525 -1;3\
    9304 -1;39307 -1;41534 -1;42076 -1;42185 -1;42206 -1;42437 -1;31535 -1;39325 -1;39328 -1;4\
    1535 -1;42077 -1;42186 -1;42207 -1;42438 -1;34412 -1;40572 -1;40574 -1;42912 -1;42950 -1;4\
    3008 -1;43015 -1;43064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11059 B13056.0;30307 B13056.61;35016 B13056.62;35034 B13056.17;35485 B13056.18;35890 B130\
      56.41;36187 B13056.42;36201 B13056.19;36437 B13056.20;31525 B13056.53;39304 B13056.54;39\
      307 B13056.21;41534 B13056.22;42076 B13056.43;42185 B13056.44;42206 B13056.23;42437 B130\
      56.24;31535 B13056.67;39325 B13056.60;39328 B13056.25;41535 B13056.26;42077 B13056.68;42\
      186 B13056.46;42207 B13056.27;42438 B13056.28;34412 B13056.55;40572 B13056.56;40574 B130\
      56.29;42912 B13056.30;42950 B13056.47;43008 B13056.48;43015 B13056.31;43064 B13056.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11065 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (75459) 4194304, degreeTerms% "11065 1;1107\
    0 -1;19257 -1;20688 -1;21225 -1;21414 -1;27919 -1;29982 -1;33652 -1;34453 -1;27933 -1;2998\
    7 -1;33659 -1;34457 -1;33861 -1;37543 -1;40464 -1;40623 -1;35041 -1;35494 -1;36212 -1;3645\
    0 -1;39300 -1;41543 -1;42220 -1;42451 -1;39324 -1;41545 -1;42222 -1;42453 -1;40570 -1;4291\
    3 -1;43016 -1;43065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11070 B13056.70;19257 B13056.63;20688 B13056.2;21225 B13056.34;21414 B13056.4;27919 B13056.50;\
    29982 B13056.6;33652 B13056.36;34453 B13056.8;27933 B13056.58;29987 B13056.10;33659 B13056.38;\
    34457 B13056.12;33861 B13056.52;37543 B13056.14;40464 B13056.40;40623 B13056.16;35041 B13056.6\
    2;35494 B13056.18;36212 B13056.42;36450 B13056.20;39300 B13056.54;41543 B13056.22;42220 B13056\
    .44;42451 B13056.24;39324 B13056.60;41545 B13056.26;42222 B13056.46;42453 B13056.28;40570 B130\
    56.56;42913 B13056.30;43016 B13056.48;43065 B13056.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (75459) 4194304, degreeTerms% "11065 1;1107\
    0 -1;19257 -1;20688 -1;21225 -1;21414 -1;27919 -1;29982 -1;33652 -1;34453 -1;27933 -1;2998\
    7 -1;33659 -1;34457 -1;33861 -1;37543 -1;40464 -1;40623 -1;35041 -1;35494 -1;36212 -1;3645\
    0 -1;39300 -1;41543 -1;42220 -1;42451 -1;39324 -1;41545 -1;42222 -1;42453 -1;40570 -1;4291\
    3 -1;43016 -1;43065 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11065 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (206119) 67108864, degreeTerms% "11065 1;11069 -\
    1;20931 -1;21225 -2;21414 -1;33151 -1;33652 -2;34453 -1;33158 -1;33659 -2;34457 -1;40361 -1;40\
    464 -2;40623 -1;35887 -1;36212 -2;36450 -1;42083 -1;42220 -2;42451 -1;42087 -1;42222 -2;42453 \
    -1;42951 -1;43016 -2;43065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11069 B13056.0;20931 B13056.33;21225 B13056.34;21225 B13056.3;21414 B13056.4;33151 B13056\
      .35;33652 B13056.36;33652 B13056.7;34453 B13056.8;33158 B13056.37;33659 B13056.38;33659 \
      B13056.11;34457 B13056.12;40361 B13056.39;40464 B13056.40;40464 B13056.15;40623 B13056.1\
      6;35887 B13056.41;36212 B13056.42;36212 B13056.19;36450 B13056.20;42083 B13056.43;42220 \
      B13056.44;42220 B13056.23;42451 B13056.24;42087 B13056.68;42222 B13056.46;42222 B13056.2\
      7;42453 B13056.28;42951 B13056.47;43016 B13056.48;43016 B13056.31;43065 B13056.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13088


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11065 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-178727) 67108864, degreeTerms% "11065 1;11068 -\
    1;22819 -1;27919 -2;29982 -1;33151 -1;33652 -2;34453 -1;23922 -1;33861 -2;37543 -1;40361 -1;40\
    464 -2;40623 -1;31523 -1;39300 -2;41543 -1;42083 -1;42220 -2;42451 -1;34410 -1;40570 -2;42913 \
    -1;42951 -1;43016 -2;43065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11068 B13056.0;22819 B13056.49;27919 B13056.50;27919 B13056.5;29982 B13056.6;33151 B13056\
      .35;33652 B13056.36;33652 B13056.7;34453 B13056.8;23922 B13056.51;33861 B13056.52;33861 \
      B13056.13;37543 B13056.14;40361 B13056.39;40464 B13056.40;40464 B13056.15;40623 B13056.1\
      6;31523 B13056.53;39300 B13056.54;39300 B13056.21;41543 B13056.22;42083 B13056.43;42220 \
      B13056.44;42220 B13056.23;42451 B13056.24;34410 B13056.55;40570 B13056.56;40570 B13056.2\
      9;42913 B13056.30;42951 B13056.47;43016 B13056.48;43016 B13056.31;43065 B13056.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11065 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (321989) 33554432, degreeTerms% "11065 1;1106\
    7 -1;22836 -1;27933 -2;29987 -1;33158 -1;33659 -2;34457 -1;23922 -1;33861 -2;37543 -1;4036\
    1 -1;40464 -2;40623 -1;31537 -1;39324 -2;41545 -1;42087 -1;42222 -2;42453 -1;34410 -1;4057\
    0 -2;42913 -1;42951 -1;43016 -2;43065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11067 B13056.0;22836 B13056.57;27933 B13056.58;27933 B13056.9;29987 B13056.10;33158 B13056.37;\
    33659 B13056.38;33659 B13056.11;34457 B13056.12;23922 B13056.51;33861 B13056.52;33861 B13056.1\
    3;37543 B13056.14;40361 B13056.39;40464 B13056.40;40464 B13056.15;40623 B13056.16;31537 B13056\
    .59;39324 B13056.60;39324 B13056.25;41545 B13056.26;42087 B13056.68;42222 B13056.46;42222 B130\
    56.27;42453 B13056.28;34410 B13056.55;40570 B13056.56;40570 B13056.29;42913 B13056.30;42951 B1\
    3056.47;43016 B13056.48;43016 B13056.31;43065 B13056.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11065 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5036379) 67108864, degreeTerms% "11065 1;11066 \
    -1;30320 -1;35041 -2;35494 -1;35887 -1;36212 -2;36450 -1;31523 -1;39300 -2;41543 -1;42083 -1;4\
    2220 -2;42451 -1;31537 -1;39324 -2;41545 -1;42087 -1;42222 -2;42453 -1;34410 -1;40570 -2;4291\
    3 -1;42951 -1;43016 -2;43065 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11066 B13056.0;30320 B13056.61;35041 B13056.62;35041 B13056.17;35494 B13056.18;35887 B130\
      56.41;36212 B13056.42;36212 B13056.19;36450 B13056.20;31523 B13056.53;39300 B13056.54;39\
      300 B13056.21;41543 B13056.22;42083 B13056.43;42220 B13056.44;42220 B13056.23;42451 B130\
      56.24;31537 B13056.59;39324 B13056.60;39324 B13056.25;41545 B13056.26;42087 B13056.68;42\
      222 B13056.46;42222 B13056.27;42453 B13056.28;34410 B13056.55;40570 B13056.56;40570 B130\
      56.29;42913 B13056.30;42951 B13056.47;43016 B13056.48;43016 B13056.31;43065 B13056.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11071 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-19785) 4194304, degreeTerms% "11071 1;1107\
    5 -1;19258 -1;20689 -1;21226 -1;21415 -1;27923 -2;29984 -2;33654 -2;34455 -2;33862 -1;3754\
    4 -1;40465 -1;40624 -1;35042 -1;35495 -1;36213 -1;36451 -1;39303 -2;41544 -2;42221 -2;4245\
    2 -2;40571 -1;42914 -1;43017 -1;43066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11075 B13056.70;19258 B13056.63;20689 B13056.2;21226 B13056.34;21415 B13056.4;27923 B13056.50;\
    29984 B13056.6;33654 B13056.36;34455 B13056.8;27923 B13056.58;29984 B13056.10;33654 B13056.38;\
    34455 B13056.12;33862 B13056.52;37544 B13056.14;40465 B13056.40;40624 B13056.16;35042 B13056.6\
    2;35495 B13056.18;36213 B13056.42;36451 B13056.20;39303 B13056.54;41544 B13056.22;42221 B13056\
    .44;42452 B13056.24;39303 B13056.60;41544 B13056.26;42221 B13056.46;42452 B13056.28;40571 B130\
    56.56;42914 B13056.30;43017 B13056.48;43066 B13056.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-19785) 4194304, degreeTerms% "11071 1;1107\
    5 -1;19258 -1;20689 -1;21226 -1;21415 -1;27923 -2;29984 -2;33654 -2;34455 -2;33862 -1;3754\
    4 -1;40465 -1;40624 -1;35042 -1;35495 -1;36213 -1;36451 -1;39303 -2;41544 -2;42221 -2;4245\
    2 -2;40571 -1;42914 -1;43017 -1;43066 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11071 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-305389) 16777216, degreeTerms% "11071 1;11074 -\
    1;20932 -1;21226 -2;21415 -1;33153 -2;33654 -4;34455 -2;40362 -1;40465 -2;40624 -1;35888 -1;36\
    213 -2;36451 -1;42084 -2;42221 -4;42452 -2;42952 -1;43017 -2;43066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11074 B13056.0;20932 B13056.33;21226 B13056.34;21226 B13056.3;21415 B13056.4;33153 B13056\
      .35;33654 B13056.36;33654 B13056.7;34455 B13056.8;33153 B13056.37;33654 B13056.38;33654 \
      B13056.11;34455 B13056.12;40362 B13056.39;40465 B13056.40;40465 B13056.15;40624 B13056.1\
      6;35888 B13056.41;36213 B13056.42;36213 B13056.19;36451 B13056.20;42084 B13056.43;42221 \
      B13056.44;42221 B13056.23;42452 B13056.24;42084 B13056.68;42221 B13056.46;42221 B13056.2\
      7;42452 B13056.28;42952 B13056.47;43017 B13056.48;43017 B13056.31;43066 B13056.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11071 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2276179) 67108864, degreeTerms% "11071 1;11073 \
    -1;22822 -1;27923 -2;29984 -1;33153 -1;33654 -2;34455 -1;23924 -1;33862 -2;37544 -1;40362 -1;4\
    0465 -2;40624 -1;31528 -1;39303 -2;41544 -1;42084 -1;42221 -2;42452 -1;34411 -1;40571 -2;4291\
    4 -1;42952 -1;43017 -2;43066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11073 B13056.69;22822 B13056.49;27923 B13056.50;27923 B13056.5;29984 B13056.6;33153 B13056.35;\
    33654 B13056.36;33654 B13056.7;34455 B13056.8;23924 B13056.51;33862 B13056.52;33862 B13056.13;\
    37544 B13056.14;40362 B13056.39;40465 B13056.40;40465 B13056.15;40624 B13056.16;31528 B13056.5\
    3;39303 B13056.54;39303 B13056.21;41544 B13056.22;42084 B13056.43;42221 B13056.44;42221 B13056\
    .23;42452 B13056.24;34411 B13056.55;40571 B13056.56;40571 B13056.29;42914 B13056.30;42952 B130\
    56.47;43017 B13056.48;43017 B13056.31;43066 B13056.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2276179) 67108864, degreeTerms% "11071 1;11073 \
    -1;22822 -1;27923 -2;29984 -1;33153 -1;33654 -2;34455 -1;23924 -1;33862 -2;37544 -1;40362 -1;4\
    0465 -2;40624 -1;31528 -1;39303 -2;41544 -1;42084 -1;42221 -2;42452 -1;34411 -1;40571 -2;4291\
    4 -1;42952 -1;43017 -2;43066 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11071 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1444325) 67108864, degreeTerms% "11071 1;11072 \
    -1;30321 -1;35042 -2;35495 -1;35888 -1;36213 -2;36451 -1;31528 -2;39303 -4;41544 -2;42084 -2;4\
    2221 -4;42452 -2;34411 -1;40571 -2;42914 -1;42952 -1;43017 -2;43066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11072 B13056.0;30321 B13056.61;35042 B13056.62;35042 B13056.17;35495 B13056.18;35888 B130\
      56.41;36213 B13056.42;36213 B13056.19;36451 B13056.20;31528 B13056.53;39303 B13056.54;39\
      303 B13056.21;41544 B13056.22;42084 B13056.43;42221 B13056.44;42221 B13056.23;42452 B130\
      56.24;31528 B13056.67;39303 B13056.60;39303 B13056.25;41544 B13056.26;42084 B13056.68;42\
      221 B13056.46;42221 B13056.27;42452 B13056.28;34411 B13056.55;40571 B13056.56;40571 B130\
      56.29;42914 B13056.30;42952 B13056.47;43017 B13056.48;43017 B13056.31;43066 B13056.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11076 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1212049) 67108864, degreeTerms% "11076 1;11081 -\
    1;19259 -1;20690 -1;21187 -1;21416 -1;27986 -2;30079 -2;33662 -2;34460 -2;35740 -1;37717 -1;40\
    466 -1;40703 -1;35045 -1;35498 -1;36165 -1;36454 -1;41174 -2;41650 -2;42223 -2;42574 -2;42383 \
    -1;42963 -1;43094 -1;43242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11081 B13056.71;19259 B13056.72;20690 B13056.73;21187 B13056.74;21416 B13056.75;27986 B13056.7\
    6;30079 B13056.77;33662 B13056.78;34460 B13056.79;27986 B13056.80;30079 B13056.81;33662 B13056\
    .82;34460 B13056.83;35740 B13056.84;37717 B13056.85;40466 B13056.86;40703 B13056.87;35045 B130\
    56.88;35498 B13056.89;36165 B13056.90;36454 B13056.91;41174 B13056.92;41650 B13056.93;42223 B1\
    3056.94;42574 B13056.95;41174 B13056.96;41650 B13056.97;42223 B13056.98;42574 B13056.99;42383 \
    B13056.100;42963 B13056.101;43094 B13056.102;43242 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11076 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-478887) 16777216, degreeTerms% "11076 1;11080 \
    -1;19747 -1;20690 -1;21289 -1;21416 -1;29248 -2;30079 -2;34068 -2;34460 -2;37557 -1;37717 -1;4\
    0625 -1;40703 -1;35274 -1;35498 -1;36267 -1;36454 -1;41546 -2;41650 -2;42454 -2;42574 -2;4291\
    5 -1;42963 -1;43166 -1;43242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11080 B13056.71;19747 B13056.104;20690 B13056.73;21289 B13056.105;21416 B13056.75;29248 B13056\
    .106;30079 B13056.77;34068 B13056.107;34460 B13056.79;29248 B13056.108;30079 B13056.81;34068 B\
    13056.109;34460 B13056.83;37557 B13056.110;37717 B13056.85;40625 B13056.111;40703 B13056.87;35\
    274 B13056.112;35498 B13056.89;36267 B13056.113;36454 B13056.91;41546 B13056.114;41650 B13056.\
    93;42454 B13056.115;42574 B13056.95;41546 B13056.116;41650 B13056.97;42454 B13056.117;42574 B1\
    3056.99;42915 B13056.118;42963 B13056.101;43166 B13056.119;43242 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11076 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1003701) 67108864, degreeTerms% "11076 1;11079 \
    -1;20823 -1;21187 -1;21289 -1;21416 -1;33161 -2;33662 -2;34068 -2;34460 -2;40365 -1;40466 -1;4\
    0625 -1;40703 -1;35684 -1;36165 -1;36267 -1;36454 -1;42089 -2;42223 -2;42454 -2;42574 -2;4306\
    7 -1;43094 -1;43166 -1;43242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11079 B13056.71;20823 B13056.120;21187 B13056.74;21289 B13056.105;21416 B13056.75;33161 B13056\
    .121;33662 B13056.78;34068 B13056.107;34460 B13056.79;33161 B13056.122;33662 B13056.82;34068 B\
    13056.109;34460 B13056.83;40365 B13056.123;40466 B13056.86;40625 B13056.111;40703 B13056.87;35\
    684 B13056.124;36165 B13056.90;36267 B13056.113;36454 B13056.91;42089 B13056.125;42223 B13056.\
    94;42454 B13056.115;42574 B13056.95;42089 B13056.126;42223 B13056.98;42454 B13056.117;42574 B1\
    3056.99;43067 B13056.127;43094 B13056.102;43166 B13056.119;43242 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11076 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-311383) 67108864, degreeTerms% "11076 1;11\
    078 -1;26151 -1;27986 -1;29248 -1;30079 -1;33161 -1;33662 -1;34068 -1;34460 -1;29939 -1;35\
    740 -1;37557 -1;37717 -1;40365 -1;40466 -1;40625 -1;40703 -1;33583 -1;41174 -1;41546 -1;41\
    650 -1;42089 -1;42223 -1;42454 -1;42574 -1;36415 -1;42383 -1;42915 -1;42963 -1;43067 -1;43\
    094 -1;43166 -1;43242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11078 B13056.128;26151 B13056.129;27986 B13056.76;29248 B13056.106;30079 B13056.77;33161 B1305\
    6.121;33662 B13056.78;34068 B13056.107;34460 B13056.79;29939 B13056.130;35740 B13056.84;37557 \
    B13056.110;37717 B13056.85;40365 B13056.123;40466 B13056.86;40625 B13056.111;40703 B13056.87;3\
    3583 B13056.131;41174 B13056.92;41546 B13056.114;41650 B13056.93;42089 B13056.125;42223 B13056\
    .94;42454 B13056.115;42574 B13056.95;36415 B13056.132;42383 B13056.100;42915 B13056.118;42963 \
    B13056.101;43067 B13056.127;43094 B13056.102;43166 B13056.119;43242 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-311383) 67108864, degreeTerms% "11076 1;11\
    078 -1;26151 -1;27986 -1;29248 -1;30079 -1;33161 -1;33662 -1;34068 -1;34460 -1;29939 -1;35\
    740 -1;37557 -1;37717 -1;40365 -1;40466 -1;40625 -1;40703 -1;33583 -1;41174 -1;41546 -1;41\
    650 -1;42089 -1;42223 -1;42454 -1;42574 -1;36415 -1;42383 -1;42915 -1;42963 -1;43067 -1;43\
    094 -1;43166 -1;43242 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11076 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2683281) 67108864, degreeTerms% "11076 1;1\
    1077 -1;30518 -1;35045 -1;35274 -1;35498 -1;35684 -1;36165 -1;36267 -1;36454 -1;33583 -2;4\
    1174 -2;41546 -2;41650 -2;42089 -2;42223 -2;42454 -2;42574 -2;36415 -1;42383 -1;42915 -1;4\
    2963 -1;43067 -1;43094 -1;43166 -1;43242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11077 B13056.71;30518 B13056.133;35045 B13056.88;35274 B13056.112;35498 B13056.89;35684 B13056\
    .124;36165 B13056.90;36267 B13056.113;36454 B13056.91;33583 B13056.131;41174 B13056.92;41546 B\
    13056.114;41650 B13056.93;42089 B13056.125;42223 B13056.94;42454 B13056.115;42574 B13056.95;33\
    583 B13056.134;41174 B13056.96;41546 B13056.116;41650 B13056.97;42089 B13056.126;42223 B13056.\
    98;42454 B13056.117;42574 B13056.99;36415 B13056.132;42383 B13056.100;42915 B13056.118;42963 B\
    13056.101;43067 B13056.127;43094 B13056.102;43166 B13056.119;43242 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11082 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-332963) 67108864, degreeTerms% "11082 1;11\
    088 -1;19260 -1;20691 -1;21188 -1;21417 -1;27967 -1;30068 -1;33663 -1;34461 -1;27977 -1;30\
    080 -1;33665 -1;34462 -1;35729 -1;37699 -1;40468 -1;40704 -1;35048 -1;35500 -1;36168 -1;36\
    457 -1;41147 -1;41651 -1;42225 -1;42575 -1;41169 -1;41652 -1;42227 -1;42576 -1;42344 -1;42\
    964 -1;43095 -1;43243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11088 B13056.71;19260 B13056.72;20691 B13056.73;21188 B13056.74;21417 B13056.75;27967 B13056.7\
    6;30068 B13056.77;33663 B13056.78;34461 B13056.79;27977 B13056.80;30080 B13056.81;33665 B13056\
    .82;34462 B13056.83;35729 B13056.84;37699 B13056.85;40468 B13056.86;40704 B13056.87;35048 B130\
    56.88;35500 B13056.89;36168 B13056.90;36457 B13056.91;41147 B13056.92;41651 B13056.93;42225 B1\
    3056.94;42575 B13056.95;41169 B13056.135;41652 B13056.97;42227 B13056.98;42576 B13056.99;4234\
    4 B13056.100;42964 B13056.101;43095 B13056.102;43243 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13104


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11082 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2310475) 67108864, degreeTerms% "11082 1;11\
    087 -1;19748 -1;20691 -1;21290 -1;21417 -1;29242 -1;30068 -1;34069 -1;34461 -1;29249 -1;30\
    080 -1;34070 -1;34462 -1;37547 -1;37699 -1;40626 -1;40704 -1;35276 -1;35500 -1;36269 -1;36\
    457 -1;41547 -1;41651 -1;42455 -1;42575 -1;41548 -1;41652 -1;42456 -1;42576 -1;42916 -1;42\
    964 -1;43167 -1;43243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11087 B13056.71;19748 B13056.104;20691 B13056.73;21290 B13056.105;21417 B13056.75;29242 B13056\
    .106;30068 B13056.77;34069 B13056.107;34461 B13056.79;29249 B13056.108;30080 B13056.81;34070 B\
    13056.109;34462 B13056.83;37547 B13056.110;37699 B13056.85;40626 B13056.111;40704 B13056.87;35\
    276 B13056.112;35500 B13056.89;36269 B13056.113;36457 B13056.91;41547 B13056.114;41651 B13056.\
    93;42455 B13056.115;42575 B13056.95;41548 B13056.116;41652 B13056.97;42456 B13056.117;42576 B1\
    3056.99;42916 B13056.118;42964 B13056.101;43167 B13056.119;43243 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11082 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (3123) 524288, degreeTerms% "11082 1;11086 -1;208\
    26 -1;21188 -1;21290 -1;21417 -1;33162 -1;33663 -1;34069 -1;34461 -1;33163 -1;33665 -1;34070 -\
    1;34462 -1;40366 -1;40468 -1;40626 -1;40704 -1;35688 -1;36168 -1;36269 -1;36457 -1;42090 -1;42\
    225 -1;42455 -1;42575 -1;42092 -1;42227 -1;42456 -1;42576 -1;43068 -1;43095 -1;43167 -1;43243 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11086 B13056.71;20826 B13056.120;21188 B13056.74;21290 B13056.105;21417 B13056.75;33162 B13056\
    .121;33663 B13056.78;34069 B13056.107;34461 B13056.79;33163 B13056.122;33665 B13056.82;34070 B\
    13056.109;34462 B13056.83;40366 B13056.123;40468 B13056.86;40626 B13056.111;40704 B13056.87;35\
    688 B13056.124;36168 B13056.90;36269 B13056.113;36457 B13056.91;42090 B13056.125;42225 B13056.\
    94;42455 B13056.115;42575 B13056.95;42092 B13056.126;42227 B13056.98;42456 B13056.117;42576 B1\
    3056.99;43068 B13056.127;43095 B13056.102;43167 B13056.119;43243 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11082 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-27735) 67108864, degreeTerms% "11082 1;1108\
    5 -1;26112 -1;27967 -1;29242 -1;30068 -1;33162 -1;33663 -1;34069 -1;34461 -1;29913 -1;3572\
    9 -1;37547 -1;37699 -1;40366 -1;40468 -1;40626 -1;40704 -1;33528 -1;41147 -1;41547 -1;4165\
    1 -1;42090 -1;42225 -1;42455 -1;42575 -1;36393 -1;42344 -1;42916 -1;42964 -1;43068 -1;4309\
    5 -1;43167 -1;43243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11085 B13056.71;26112 B13056.129;27967 B13056.76;29242 B13056.106;30068 B13056.77;33162 B13056\
    .121;33663 B13056.78;34069 B13056.107;34461 B13056.79;29913 B13056.130;35729 B13056.84;37547 B\
    13056.110;37699 B13056.85;40366 B13056.123;40468 B13056.86;40626 B13056.111;40704 B13056.87;33\
    528 B13056.131;41147 B13056.92;41547 B13056.114;41651 B13056.93;42090 B13056.125;42225 B13056.\
    94;42455 B13056.115;42575 B13056.95;36393 B13056.132;42344 B13056.100;42916 B13056.118;42964 B\
    13056.101;43068 B13056.127;43095 B13056.102;43167 B13056.119;43243 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11082 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (47617) 67108864, degreeTerms% "11082 1;1108\
    4 -1;26142 -1;27977 -1;29249 -1;30080 -1;33163 -1;33665 -1;34070 -1;34462 -1;29913 -1;3572\
    9 -1;37547 -1;37699 -1;40366 -1;40468 -1;40626 -1;40704 -1;33577 -1;41169 -1;41548 -1;4165\
    2 -1;42092 -1;42227 -1;42456 -1;42576 -1;36393 -1;42344 -1;42916 -1;42964 -1;43068 -1;4309\
    5 -1;43167 -1;43243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11084 B13056.71;26142 B13056.136;27977 B13056.80;29249 B13056.108;30080 B13056.81;33163 B13056\
    .122;33665 B13056.82;34070 B13056.109;34462 B13056.83;29913 B13056.130;35729 B13056.84;37547 B\
    13056.110;37699 B13056.85;40366 B13056.123;40468 B13056.86;40626 B13056.111;40704 B13056.87;33\
    577 B13056.134;41169 B13056.135;41548 B13056.116;41652 B13056.97;42092 B13056.126;42227 B13056\
    .98;42456 B13056.117;42576 B13056.99;36393 B13056.132;42344 B13056.100;42916 B13056.118;42964 \
    B13056.101;43068 B13056.127;43095 B13056.102;43167 B13056.119;43243 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11082 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (177359) 4194304, degreeTerms% "11082 1;1108\
    3 -1;30509 -1;35048 -1;35276 -1;35500 -1;35688 -1;36168 -1;36269 -1;36457 -1;33528 -1;4114\
    7 -1;41547 -1;41651 -1;42090 -1;42225 -1;42455 -1;42575 -1;33577 -1;41169 -1;41548 -1;4165\
    2 -1;42092 -1;42227 -1;42456 -1;42576 -1;36393 -1;42344 -1;42916 -1;42964 -1;43068 -1;4309\
    5 -1;43167 -1;43243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11083 B13056.71;30509 B13056.133;35048 B13056.88;35276 B13056.112;35500 B13056.89;35688 B13056\
    .124;36168 B13056.90;36269 B13056.113;36457 B13056.91;33528 B13056.131;41147 B13056.92;41547 B\
    13056.114;41651 B13056.93;42090 B13056.125;42225 B13056.94;42455 B13056.115;42575 B13056.95;33\
    577 B13056.134;41169 B13056.135;41548 B13056.116;41652 B13056.97;42092 B13056.126;42227 B13056\
    .98;42456 B13056.117;42576 B13056.99;36393 B13056.132;42344 B13056.100;42916 B13056.118;42964 \
    B13056.101;43068 B13056.127;43095 B13056.102;43167 B13056.119;43243 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11089 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (462863) 67108864, degreeTerms% "11089 1;1109\
    4 -1;19261 -1;20692 -1;21189 -1;21418 -1;27987 -2;30082 -2;33666 -2;34463 -2;35736 -1;3771\
    8 -1;40469 -1;40705 -1;35046 -1;35499 -1;36166 -1;36456 -1;41168 -2;41653 -2;42226 -2;4257\
    7 -2;42376 -1;42965 -1;43096 -1;43244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11094 B13056.71;19261 B13056.72;20692 B13056.73;21189 B13056.74;21418 B13056.75;27987 B13056.7\
    6;30082 B13056.77;33666 B13056.78;34463 B13056.79;27987 B13056.80;30082 B13056.81;33666 B13056\
    .82;34463 B13056.83;35736 B13056.84;37718 B13056.85;40469 B13056.86;40705 B13056.87;35046 B130\
    56.88;35499 B13056.89;36166 B13056.90;36456 B13056.91;41168 B13056.92;41653 B13056.93;42226 B1\
    3056.94;42577 B13056.95;41168 B13056.96;41653 B13056.97;42226 B13056.98;42577 B13056.99;42376 \
    B13056.100;42965 B13056.101;43096 B13056.102;43244 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11089 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (756361) 67108864, degreeTerms% "11089 1;1109\
    3 -1;19749 -1;20692 -1;21291 -1;21418 -1;29250 -2;30082 -2;34071 -2;34463 -2;37558 -1;3771\
    8 -1;40627 -1;40705 -1;35275 -1;35499 -1;36268 -1;36456 -1;41549 -2;41653 -2;42457 -2;4257\
    7 -2;42917 -1;42965 -1;43168 -1;43244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11093 B13056.71;19749 B13056.104;20692 B13056.73;21291 B13056.105;21418 B13056.75;29250 B13056\
    .106;30082 B13056.77;34071 B13056.107;34463 B13056.79;29250 B13056.108;30082 B13056.81;34071 B\
    13056.109;34463 B13056.83;37558 B13056.110;37718 B13056.85;40627 B13056.111;40705 B13056.87;35\
    275 B13056.112;35499 B13056.89;36268 B13056.113;36456 B13056.91;41549 B13056.114;41653 B13056.\
    93;42457 B13056.115;42577 B13056.95;41549 B13056.116;41653 B13056.97;42457 B13056.117;42577 B1\
    3056.99;42917 B13056.118;42965 B13056.101;43168 B13056.119;43244 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11089 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-303567) 67108864, degreeTerms% "11089 1;11092 -\
    1;20827 -1;21189 -1;21291 -1;21418 -1;33164 -2;33666 -2;34071 -2;34463 -2;40367 -1;40469 -1;40\
    627 -1;40705 -1;35687 -1;36166 -1;36268 -1;36456 -1;42091 -2;42226 -2;42457 -2;42577 -2;43069 \
    -1;43096 -1;43168 -1;43244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11092 B13056.71;20827 B13056.120;21189 B13056.74;21291 B13056.105;21418 B13056.75;33164 B13056\
    .121;33666 B13056.78;34071 B13056.107;34463 B13056.79;33164 B13056.122;33666 B13056.82;34071 B\
    13056.109;34463 B13056.83;40367 B13056.123;40469 B13056.86;40627 B13056.111;40705 B13056.87;35\
    687 B13056.124;36166 B13056.90;36268 B13056.113;36456 B13056.91;42091 B13056.125;42226 B13056.\
    94;42457 B13056.115;42577 B13056.95;42091 B13056.126;42226 B13056.98;42457 B13056.117;42577 B1\
    3056.99;43069 B13056.127;43096 B13056.102;43168 B13056.119;43244 B13056.103"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11089 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (336145) 16777216, degreeTerms% "11089 1;1109\
    1 -1;26147 -1;27987 -1;29250 -1;30082 -1;33164 -1;33666 -1;34071 -1;34463 -1;29937 -1;3573\
    6 -1;37558 -1;37718 -1;40367 -1;40469 -1;40627 -1;40705 -1;33562 -1;41168 -1;41549 -1;4165\
    3 -1;42091 -1;42226 -1;42457 -1;42577 -1;36411 -1;42376 -1;42917 -1;42965 -1;43069 -1;4309\
    6 -1;43168 -1;43244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11091 B13056.128;26147 B13056.129;27987 B13056.76;29250 B13056.106;30082 B13056.77;33164 B1305\
    6.121;33666 B13056.78;34071 B13056.107;34463 B13056.79;29937 B13056.130;35736 B13056.84;37558 \
    B13056.110;37718 B13056.85;40367 B13056.123;40469 B13056.86;40627 B13056.111;40705 B13056.87;3\
    3562 B13056.131;41168 B13056.92;41549 B13056.114;41653 B13056.93;42091 B13056.125;42226 B13056\
    .94;42457 B13056.115;42577 B13056.95;36411 B13056.132;42376 B13056.100;42917 B13056.118;42965 \
    B13056.101;43069 B13056.127;43096 B13056.102;43168 B13056.119;43244 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (336145) 16777216, degreeTerms% "11089 1;1109\
    1 -1;26147 -1;27987 -1;29250 -1;30082 -1;33164 -1;33666 -1;34071 -1;34463 -1;29937 -1;3573\
    6 -1;37558 -1;37718 -1;40367 -1;40469 -1;40627 -1;40705 -1;33562 -1;41168 -1;41549 -1;4165\
    3 -1;42091 -1;42226 -1;42457 -1;42577 -1;36411 -1;42376 -1;42917 -1;42965 -1;43069 -1;4309\
    6 -1;43168 -1;43244 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11089 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-40713) 4194304, degreeTerms% "11089 1;1109\
    0 -1;30491 -1;35046 -1;35275 -1;35499 -1;35687 -1;36166 -1;36268 -1;36456 -1;33562 -2;4116\
    8 -2;41549 -2;41653 -2;42091 -2;42226 -2;42457 -2;42577 -2;36411 -1;42376 -1;42917 -1;4296\
    5 -1;43069 -1;43096 -1;43168 -1;43244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11090 B13056.71;30491 B13056.133;35046 B13056.88;35275 B13056.112;35499 B13056.89;35687 B13056\
    .124;36166 B13056.90;36268 B13056.113;36456 B13056.91;33562 B13056.131;41168 B13056.92;41549 B\
    13056.114;41653 B13056.93;42091 B13056.125;42226 B13056.94;42457 B13056.115;42577 B13056.95;33\
    562 B13056.134;41168 B13056.96;41549 B13056.116;41653 B13056.97;42091 B13056.126;42226 B13056.\
    98;42457 B13056.117;42577 B13056.99;36411 B13056.132;42376 B13056.100;42917 B13056.118;42965 B\
    13056.101;43069 B13056.127;43096 B13056.102;43168 B13056.119;43244 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11095 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-324851) 16777216, degreeTerms% "11095 1;11\
    101 -1;19263 -1;20693 -1;21193 -1;21419 -1;27989 -1;30083 -1;33667 -1;34464 -1;27992 -1;30\
    084 -1;33668 -1;34465 -1;35742 -1;37719 -1;40470 -1;40707 -1;35050 -1;35502 -1;36172 -1;36\
    460 -1;41153 -1;41655 -1;42228 -1;42579 -1;41178 -1;41656 -1;42230 -1;42580 -1;42364 -1;42\
    969 -1;43100 -1;43245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11101 B13056.71;19263 B13056.72;20693 B13056.73;21193 B13056.74;21419 B13056.75;27989 B13056.7\
    6;30083 B13056.77;33667 B13056.78;34464 B13056.79;27992 B13056.80;30084 B13056.81;33668 B13056\
    .82;34465 B13056.83;35742 B13056.84;37719 B13056.85;40470 B13056.86;40707 B13056.87;35050 B130\
    56.88;35502 B13056.89;36172 B13056.90;36460 B13056.91;41153 B13056.92;41655 B13056.93;42228 B1\
    3056.94;42579 B13056.95;41178 B13056.96;41656 B13056.97;42230 B13056.98;42580 B13056.99;42364 \
    B13056.100;42969 B13056.101;43100 B13056.102;43245 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11095 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-947305) 67108864, degreeTerms% "11095 1;11\
    100 -1;19730 -1;20693 -1;21278 -1;21419 -1;29208 -1;30083 -1;34030 -1;34464 -1;29218 -1;30\
    084 -1;34051 -1;34465 -1;37551 -1;37719 -1;40629 -1;40707 -1;35267 -1;35502 -1;36262 -1;36\
    460 -1;41551 -1;41655 -1;42459 -1;42579 -1;41552 -1;41656 -1;42460 -1;42580 -1;42919 -1;42\
    969 -1;43169 -1;43245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11100 B13056.71;19730 B13056.104;20693 B13056.73;21278 B13056.105;21419 B13056.75;29208 B13056\
    .106;30083 B13056.77;34030 B13056.107;34464 B13056.79;29218 B13056.108;30084 B13056.81;34051 B\
    13056.109;34465 B13056.83;37551 B13056.137;37719 B13056.85;40629 B13056.111;40707 B13056.87;35\
    267 B13056.112;35502 B13056.89;36262 B13056.113;36460 B13056.91;41551 B13056.114;41655 B13056.\
    93;42459 B13056.115;42579 B13056.95;41552 B13056.116;41656 B13056.97;42460 B13056.117;42580 B1\
    3056.99;42919 B13056.118;42969 B13056.101;43169 B13056.119;43245 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11095 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-617427) 33554432, degreeTerms% "11095 1;11\
    099 -1;20828 -1;21193 -1;21278 -1;21419 -1;33165 -1;33667 -1;34030 -1;34464 -1;33166 -1;33\
    668 -1;34051 -1;34465 -1;40368 -1;40470 -1;40629 -1;40707 -1;35690 -1;36172 -1;36262 -1;36\
    460 -1;42093 -1;42228 -1;42459 -1;42579 -1;42095 -1;42230 -1;42460 -1;42580 -1;43073 -1;43\
    100 -1;43169 -1;43245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11099 B13056.71;20828 B13056.120;21193 B13056.74;21278 B13056.105;21419 B13056.75;33165 B13056\
    .121;33667 B13056.78;34030 B13056.107;34464 B13056.79;33166 B13056.122;33668 B13056.82;34051 B\
    13056.109;34465 B13056.83;40368 B13056.123;40470 B13056.86;40629 B13056.111;40707 B13056.87;35\
    690 B13056.124;36172 B13056.90;36262 B13056.113;36460 B13056.91;42093 B13056.125;42228 B13056.\
    94;42459 B13056.115;42579 B13056.95;42095 B13056.126;42230 B13056.98;42460 B13056.117;42580 B1\
    3056.99;43073 B13056.127;43100 B13056.102;43169 B13056.119;43245 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11095 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1463181) 67108864, degreeTerms% "11095 1;1\
    1098 -1;26121 -1;27989 -1;29208 -1;30083 -1;33165 -1;33667 -1;34030 -1;34464 -1;29922 -1;3\
    5742 -1;37551 -1;37719 -1;40368 -1;40470 -1;40629 -1;40707 -1;33547 -1;41153 -1;41551 -1;4\
    1655 -1;42093 -1;42228 -1;42459 -1;42579 -1;36408 -1;42364 -1;42919 -1;42969 -1;43073 -1;4\
    3100 -1;43169 -1;43245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11098 B13056.71;26121 B13056.129;27989 B13056.76;29208 B13056.106;30083 B13056.77;33165 B13056\
    .121;33667 B13056.78;34030 B13056.107;34464 B13056.79;29922 B13056.130;35742 B13056.84;37551 B\
    13056.137;37719 B13056.85;40368 B13056.123;40470 B13056.86;40629 B13056.111;40707 B13056.87;33\
    547 B13056.131;41153 B13056.92;41551 B13056.114;41655 B13056.93;42093 B13056.125;42228 B13056.\
    94;42459 B13056.115;42579 B13056.95;36408 B13056.132;42364 B13056.100;42919 B13056.118;42969 B\
    13056.101;43073 B13056.127;43100 B13056.102;43169 B13056.119;43245 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11095 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1428119) 67108864, degreeTerms% "11095 1;1\
    1097 -1;26152 -1;27992 -1;29218 -1;30084 -1;33166 -1;33668 -1;34051 -1;34465 -1;29922 -1;3\
    5742 -1;37551 -1;37719 -1;40368 -1;40470 -1;40629 -1;40707 -1;33582 -1;41178 -1;41552 -1;4\
    1656 -1;42095 -1;42230 -1;42460 -1;42580 -1;36408 -1;42364 -1;42919 -1;42969 -1;43073 -1;4\
    3100 -1;43169 -1;43245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11097 B13056.71;26152 B13056.136;27992 B13056.80;29218 B13056.108;30084 B13056.81;33166 B13056\
    .122;33668 B13056.82;34051 B13056.109;34465 B13056.83;29922 B13056.130;35742 B13056.84;37551 B\
    13056.137;37719 B13056.85;40368 B13056.123;40470 B13056.86;40629 B13056.111;40707 B13056.87;33\
    582 B13056.134;41178 B13056.96;41552 B13056.116;41656 B13056.97;42095 B13056.126;42230 B13056.\
    98;42460 B13056.117;42580 B13056.99;36408 B13056.132;42364 B13056.100;42919 B13056.118;42969 B\
    13056.101;43073 B13056.127;43100 B13056.102;43169 B13056.119;43245 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13104
end
end

/- ENReplay.Batches.Degree.B0205 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13120


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11095 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-122733) 2097152, degreeTerms% "11095 1;1109\
    6 -1;30517 -1;35050 -1;35267 -1;35502 -1;35690 -1;36172 -1;36262 -1;36460 -1;33547 -1;4115\
    3 -1;41551 -1;41655 -1;42093 -1;42228 -1;42459 -1;42579 -1;33582 -1;41178 -1;41552 -1;4165\
    6 -1;42095 -1;42230 -1;42460 -1;42580 -1;36408 -1;42364 -1;42919 -1;42969 -1;43073 -1;4310\
    0 -1;43169 -1;43245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11096 B13056.71;30517 B13056.133;35050 B13056.88;35267 B13056.112;35502 B13056.89;35690 B13056\
    .124;36172 B13056.90;36262 B13056.113;36460 B13056.91;33547 B13056.131;41153 B13056.92;41551 B\
    13056.114;41655 B13056.93;42093 B13056.125;42228 B13056.94;42459 B13056.115;42579 B13056.95;33\
    582 B13056.134;41178 B13056.96;41552 B13056.116;41656 B13056.97;42095 B13056.126;42230 B13056.\
    98;42460 B13056.117;42580 B13056.99;36408 B13056.132;42364 B13056.100;42919 B13056.118;42969 B\
    13056.101;43073 B13056.127;43100 B13056.102;43169 B13056.119;43245 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11102 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-236855) 33554432, degreeTerms% "11102 1;11107 -\
    1;19264 -1;20694 -1;21194 -1;21420 -1;27993 -2;30086 -2;33669 -2;34466 -2;35745 -1;37721 -1;40\
    471 -1;40708 -1;35049 -1;35501 -1;36171 -1;36459 -1;41176 -2;41657 -2;42229 -2;42581 -2;42385 \
    -1;42970 -1;43101 -1;43246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11107 B13056.71;19264 B13056.72;20694 B13056.73;21194 B13056.74;21420 B13056.75;27993 B13056.7\
    6;30086 B13056.77;33669 B13056.78;34466 B13056.79;27993 B13056.80;30086 B13056.81;33669 B13056\
    .82;34466 B13056.83;35745 B13056.84;37721 B13056.85;40471 B13056.86;40708 B13056.87;35049 B130\
    56.88;35501 B13056.89;36171 B13056.90;36459 B13056.91;41176 B13056.92;41657 B13056.93;42229 B1\
    3056.94;42581 B13056.95;41176 B13056.96;41657 B13056.97;42229 B13056.98;42581 B13056.99;42385 \
    B13056.100;42970 B13056.101;43101 B13056.102;43246 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11102 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2409343) 67108864, degreeTerms% "11102 1;11106 \
    -1;19738 -1;20694 -1;21284 -1;21420 -1;29235 -2;30086 -2;34060 -2;34466 -2;37560 -1;37721 -1;4\
    0630 -1;40708 -1;35253 -1;35501 -1;36254 -1;36459 -1;41553 -2;41657 -2;42461 -2;42581 -2;4292\
    0 -1;42970 -1;43170 -1;43246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11106 B13056.71;19738 B13056.104;20694 B13056.73;21284 B13056.138;21420 B13056.75;29235 B13056\
    .106;30086 B13056.77;34060 B13056.107;34466 B13056.79;29235 B13056.108;30086 B13056.81;34060 B\
    13056.109;34466 B13056.83;37560 B13056.110;37721 B13056.85;40630 B13056.111;40708 B13056.87;35\
    253 B13056.112;35501 B13056.89;36254 B13056.139;36459 B13056.91;41553 B13056.114;41657 B13056.\
    93;42461 B13056.115;42581 B13056.95;41553 B13056.116;41657 B13056.97;42461 B13056.117;42581 B1\
    3056.99;42920 B13056.118;42970 B13056.101;43170 B13056.119;43246 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11102 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-628237) 67108864, degreeTerms% "11102 1;11105 -\
    1;20829 -1;21194 -1;21284 -1;21420 -1;33167 -2;33669 -2;34060 -2;34466 -2;40369 -1;40471 -1;40\
    630 -1;40708 -1;35689 -1;36171 -1;36254 -1;36459 -1;42094 -2;42229 -2;42461 -2;42581 -2;43074 \
    -1;43101 -1;43170 -1;43246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11105 B13056.71;20829 B13056.120;21194 B13056.74;21284 B13056.138;21420 B13056.75;33167 B13056\
    .121;33669 B13056.78;34060 B13056.107;34466 B13056.79;33167 B13056.122;33669 B13056.82;34060 B\
    13056.109;34466 B13056.83;40369 B13056.123;40471 B13056.86;40630 B13056.111;40708 B13056.87;35\
    689 B13056.124;36171 B13056.90;36254 B13056.139;36459 B13056.91;42094 B13056.125;42229 B13056.\
    94;42461 B13056.115;42581 B13056.95;42094 B13056.126;42229 B13056.98;42461 B13056.117;42581 B1\
    3056.99;43074 B13056.127;43101 B13056.102;43170 B13056.119;43246 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11102 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-513471) 33554432, degreeTerms% "11102 1;11104 -\
    1;26154 -1;27993 -1;29235 -1;30086 -1;33167 -1;33669 -1;34060 -1;34466 -1;29940 -1;35745 -1;37\
    560 -1;37721 -1;40369 -1;40471 -1;40630 -1;40708 -1;33568 -1;41176 -1;41553 -1;41657 -1;42094 \
    -1;42229 -1;42461 -1;42581 -1;36414 -1;42385 -1;42920 -1;42970 -1;43074 -1;43101 -1;43170 -1;4\
    3246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11104 B13056.128;26154 B13056.129;27993 B13056.76;29235 B13056.106;30086 B13056.77;33167 B1305\
    6.121;33669 B13056.78;34060 B13056.107;34466 B13056.79;29940 B13056.130;35745 B13056.84;37560 \
    B13056.110;37721 B13056.85;40369 B13056.123;40471 B13056.86;40630 B13056.111;40708 B13056.87;3\
    3568 B13056.131;41176 B13056.92;41553 B13056.114;41657 B13056.93;42094 B13056.125;42229 B13056\
    .94;42461 B13056.115;42581 B13056.95;36414 B13056.132;42385 B13056.100;42920 B13056.118;42970 \
    B13056.101;43074 B13056.127;43101 B13056.102;43170 B13056.119;43246 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-513471) 33554432, degreeTerms% "11102 1;11104 -\
    1;26154 -1;27993 -1;29235 -1;30086 -1;33167 -1;33669 -1;34060 -1;34466 -1;29940 -1;35745 -1;37\
    560 -1;37721 -1;40369 -1;40471 -1;40630 -1;40708 -1;33568 -1;41176 -1;41553 -1;41657 -1;42094 \
    -1;42229 -1;42461 -1;42581 -1;36414 -1;42385 -1;42920 -1;42970 -1;43074 -1;43101 -1;43170 -1;4\
    3246 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11102 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-899) 67108864, degreeTerms% "11102 1;11103 \
    -1;30497 -1;35049 -1;35253 -1;35501 -1;35689 -1;36171 -1;36254 -1;36459 -1;33568 -2;41176 \
    -2;41553 -2;41657 -2;42094 -2;42229 -2;42461 -2;42581 -2;36414 -1;42385 -1;42920 -1;42970 \
    -1;43074 -1;43101 -1;43170 -1;43246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11103 B13056.71;30497 B13056.133;35049 B13056.88;35253 B13056.112;35501 B13056.89;35689 B13056\
    .124;36171 B13056.90;36254 B13056.139;36459 B13056.91;33568 B13056.131;41176 B13056.92;41553 B\
    13056.114;41657 B13056.93;42094 B13056.125;42229 B13056.94;42461 B13056.115;42581 B13056.95;33\
    568 B13056.134;41176 B13056.96;41553 B13056.116;41657 B13056.97;42094 B13056.126;42229 B13056.\
    98;42461 B13056.117;42581 B13056.99;36414 B13056.132;42385 B13056.100;42920 B13056.118;42970 B\
    13056.101;43074 B13056.127;43101 B13056.102;43170 B13056.119;43246 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11108 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (15145) 2097152, degreeTerms% "11108 1;11114 \
    -1;19265 -1;20695 -1;21191 -1;21421 -1;27990 -1;30087 -1;33670 -1;34467 -1;27994 -1;30089 \
    -1;33672 -1;34468 -1;35743 -1;37723 -1;40473 -1;40711 -1;35051 -1;35503 -1;36170 -1;36462 \
    -1;41160 -1;41660 -1;42232 -1;42585 -1;41179 -1;41661 -1;42233 -1;42586 -1;42371 -1;42971 \
    -1;43102 -1;43247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11114 B13056.71;19265 B13056.72;20695 B13056.73;21191 B13056.74;21421 B13056.75;27990 B13056.7\
    6;30087 B13056.77;33670 B13056.78;34467 B13056.79;27994 B13056.80;30089 B13056.81;33672 B13056\
    .82;34468 B13056.83;35743 B13056.84;37723 B13056.85;40473 B13056.86;40711 B13056.87;35051 B130\
    56.88;35503 B13056.89;36170 B13056.90;36462 B13056.91;41160 B13056.92;41660 B13056.93;42232 B1\
    3056.94;42585 B13056.95;41179 B13056.96;41661 B13056.97;42233 B13056.98;42586 B13056.99;42371 \
    B13056.100;42971 B13056.101;43102 B13056.102;43247 B13056.103"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11108 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-72201) 4194304, degreeTerms% "11108 1;1111\
    3 -1;19750 -1;20695 -1;21290 -1;21421 -1;29251 -1;30087 -1;34072 -1;34467 -1;29253 -1;3008\
    9 -1;34074 -1;34468 -1;37562 -1;37723 -1;40633 -1;40711 -1;35277 -1;35503 -1;36269 -1;3646\
    2 -1;41556 -1;41660 -1;42465 -1;42585 -1;41557 -1;41661 -1;42466 -1;42586 -1;42921 -1;4297\
    1 -1;43171 -1;43247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11113 B13056.71;19750 B13056.104;20695 B13056.73;21290 B13056.138;21421 B13056.75;29251 B13056\
    .106;30087 B13056.77;34072 B13056.107;34467 B13056.79;29253 B13056.108;30089 B13056.81;34074 B\
    13056.109;34468 B13056.83;37562 B13056.110;37723 B13056.85;40633 B13056.111;40711 B13056.87;35\
    277 B13056.112;35503 B13056.89;36269 B13056.139;36462 B13056.91;41556 B13056.114;41660 B13056.\
    93;42465 B13056.115;42585 B13056.95;41557 B13056.116;41661 B13056.97;42466 B13056.117;42586 B1\
    3056.99;42921 B13056.118;42971 B13056.101;43171 B13056.119;43247 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11108 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1233973) 67108864, degreeTerms% "11108 1;11\
    112 -1;20824 -1;21191 -1;21290 -1;21421 -1;33168 -1;33670 -1;34072 -1;34467 -1;33170 -1;33\
    672 -1;34074 -1;34468 -1;40371 -1;40473 -1;40633 -1;40711 -1;35686 -1;36170 -1;36269 -1;36\
    462 -1;42097 -1;42232 -1;42465 -1;42585 -1;42098 -1;42233 -1;42466 -1;42586 -1;43075 -1;43\
    102 -1;43171 -1;43247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11112 B13056.71;20824 B13056.120;21191 B13056.74;21290 B13056.138;21421 B13056.75;33168 B13056\
    .121;33670 B13056.78;34072 B13056.107;34467 B13056.79;33170 B13056.122;33672 B13056.82;34074 B\
    13056.109;34468 B13056.83;40371 B13056.123;40473 B13056.86;40633 B13056.111;40711 B13056.87;35\
    686 B13056.124;36170 B13056.90;36269 B13056.139;36462 B13056.91;42097 B13056.125;42232 B13056.\
    94;42465 B13056.115;42585 B13056.95;42098 B13056.126;42233 B13056.98;42466 B13056.117;42586 B1\
    3056.99;43075 B13056.140;43102 B13056.102;43171 B13056.119;43247 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11108 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (692895) 33554432, degreeTerms% "11108 1;11111 -\
    1;26129 -1;27990 -1;29251 -1;30087 -1;33168 -1;33670 -1;34072 -1;34467 -1;29929 -1;35743 -1;37\
    562 -1;37723 -1;40371 -1;40473 -1;40633 -1;40711 -1;33538 -1;41160 -1;41556 -1;41660 -1;42097 \
    -1;42232 -1;42465 -1;42585 -1;36400 -1;42371 -1;42921 -1;42971 -1;43075 -1;43102 -1;43171 -1;4\
    3247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11111 B13056.71;26129 B13056.129;27990 B13056.76;29251 B13056.106;30087 B13056.77;33168 B13056\
    .121;33670 B13056.78;34072 B13056.107;34467 B13056.79;29929 B13056.130;35743 B13056.84;37562 B\
    13056.110;37723 B13056.85;40371 B13056.123;40473 B13056.86;40633 B13056.111;40711 B13056.87;33\
    538 B13056.131;41160 B13056.92;41556 B13056.114;41660 B13056.93;42097 B13056.125;42232 B13056.\
    94;42465 B13056.115;42585 B13056.95;36400 B13056.132;42371 B13056.100;42921 B13056.118;42971 B\
    13056.101;43075 B13056.140;43102 B13056.102;43171 B13056.119;43247 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11108 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3931) 1048576, degreeTerms% "11108 1;1111\
    0 -1;26153 -1;27994 -1;29253 -1;30089 -1;33170 -1;33672 -1;34074 -1;34468 -1;29929 -1;3574\
    3 -1;37562 -1;37723 -1;40371 -1;40473 -1;40633 -1;40711 -1;33580 -1;41179 -1;41557 -1;4166\
    1 -1;42098 -1;42233 -1;42466 -1;42586 -1;36400 -1;42371 -1;42921 -1;42971 -1;43075 -1;4310\
    2 -1;43171 -1;43247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11110 B13056.71;26153 B13056.136;27994 B13056.80;29253 B13056.108;30089 B13056.81;33170 B13056\
    .122;33672 B13056.82;34074 B13056.109;34468 B13056.83;29929 B13056.130;35743 B13056.84;37562 B\
    13056.110;37723 B13056.85;40371 B13056.123;40473 B13056.86;40633 B13056.111;40711 B13056.87;33\
    580 B13056.134;41179 B13056.96;41557 B13056.116;41661 B13056.97;42098 B13056.126;42233 B13056.\
    98;42466 B13056.117;42586 B13056.99;36400 B13056.132;42371 B13056.100;42921 B13056.118;42971 B\
    13056.101;43075 B13056.140;43102 B13056.102;43171 B13056.119;43247 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11108 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (989471) 67108864, degreeTerms% "11108 1;11109 -\
    1;30514 -1;35051 -1;35277 -1;35503 -1;35686 -1;36170 -1;36269 -1;36462 -1;33538 -1;41160 -1;41\
    556 -1;41660 -1;42097 -1;42232 -1;42465 -1;42585 -1;33580 -1;41179 -1;41557 -1;41661 -1;42098 \
    -1;42233 -1;42466 -1;42586 -1;36400 -1;42371 -1;42921 -1;42971 -1;43075 -1;43102 -1;43171 -1;4\
    3247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11109 B13056.71;30514 B13056.133;35051 B13056.88;35277 B13056.112;35503 B13056.89;35686 B13056\
    .124;36170 B13056.90;36269 B13056.139;36462 B13056.91;33538 B13056.131;41160 B13056.92;41556 B\
    13056.114;41660 B13056.93;42097 B13056.125;42232 B13056.94;42465 B13056.115;42585 B13056.95;33\
    580 B13056.134;41179 B13056.96;41557 B13056.116;41661 B13056.97;42098 B13056.126;42233 B13056.\
    98;42466 B13056.117;42586 B13056.99;36400 B13056.132;42371 B13056.100;42921 B13056.118;42971 B\
    13056.101;43075 B13056.140;43102 B13056.102;43171 B13056.119;43247 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11115 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1093821) 67108864, degreeTerms% "11115 1;11\
    121 -1;19266 -1;20696 -1;21195 -1;21422 -1;27965 -1;30067 -1;33674 -1;34470 -1;27976 -1;30\
    090 -1;33695 -1;34482 -1;35726 -1;37696 -1;40475 -1;40712 -1;35066 -1;35513 -1;36189 -1;36\
    481 -1;41143 -1;41662 -1;42236 -1;42587 -1;41166 -1;41673 -1;42243 -1;42599 -1;42334 -1;42\
    972 -1;43103 -1;43248 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11121 B13056.71;19266 B13056.72;20696 B13056.73;21195 B13056.74;21422 B13056.75;27965 B13056.7\
    6;30067 B13056.77;33674 B13056.78;34470 B13056.79;27976 B13056.80;30090 B13056.81;33695 B13056\
    .82;34482 B13056.83;35726 B13056.84;37696 B13056.85;40475 B13056.86;40712 B13056.87;35066 B130\
    56.88;35513 B13056.89;36189 B13056.90;36481 B13056.91;41143 B13056.141;41662 B13056.93;42236 B\
    13056.94;42587 B13056.95;41166 B13056.135;41673 B13056.97;42243 B13056.142;42599 B13056.99;423\
    34 B13056.100;42972 B13056.101;43103 B13056.102;43248 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11115 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1141829) 67108864, degreeTerms% "11115 1;1\
    1120 -1;19751 -1;20696 -1;21292 -1;21422 -1;29241 -1;30067 -1;34076 -1;34470 -1;29254 -1;3\
    0090 -1;34083 -1;34482 -1;37545 -1;37696 -1;40634 -1;40712 -1;35283 -1;35513 -1;36276 -1;3\
    6481 -1;41558 -1;41662 -1;42467 -1;42587 -1;41568 -1;41673 -1;42478 -1;42599 -1;42922 -1;4\
    2972 -1;43172 -1;43248 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11120 B13056.71;19751 B13056.104;20696 B13056.73;21292 B13056.105;21422 B13056.75;29241 B13056\
    .106;30067 B13056.77;34076 B13056.107;34470 B13056.79;29254 B13056.108;30090 B13056.81;34083 B\
    13056.109;34482 B13056.83;37545 B13056.110;37696 B13056.85;40634 B13056.111;40712 B13056.87;35\
    283 B13056.112;35513 B13056.89;36276 B13056.113;36481 B13056.91;41558 B13056.114;41662 B13056.\
    93;42467 B13056.115;42587 B13056.95;41568 B13056.116;41673 B13056.97;42478 B13056.117;42599 B1\
    3056.99;42922 B13056.118;42972 B13056.101;43172 B13056.119;43248 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11115 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (116329) 16777216, degreeTerms% "11115 1;11119 -\
    1;20844 -1;21195 -1;21292 -1;21422 -1;33172 -1;33674 -1;34076 -1;34470 -1;33182 -1;33695 -1;34\
    083 -1;34482 -1;40373 -1;40475 -1;40634 -1;40712 -1;35713 -1;36189 -1;36276 -1;36481 -1;42101 \
    -1;42236 -1;42467 -1;42587 -1;42116 -1;42243 -1;42478 -1;42599 -1;43076 -1;43103 -1;43172 -1;4\
    3248 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11119 B13056.71;20844 B13056.120;21195 B13056.74;21292 B13056.105;21422 B13056.75;33172 B13056\
    .121;33674 B13056.78;34076 B13056.107;34470 B13056.79;33182 B13056.122;33695 B13056.82;34083 B\
    13056.109;34482 B13056.83;40373 B13056.123;40475 B13056.86;40634 B13056.111;40712 B13056.87;35\
    713 B13056.124;36189 B13056.90;36276 B13056.113;36481 B13056.91;42101 B13056.125;42236 B13056.\
    94;42467 B13056.115;42587 B13056.95;42116 B13056.126;42243 B13056.142;42478 B13056.117;42599 B\
    13056.99;43076 B13056.140;43103 B13056.102;43172 B13056.119;43248 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13136


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11115 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1160609) 67108864, degreeTerms% "11115 1;11118 -\
    1;26106 -1;27965 -1;29241 -1;30067 -1;33172 -1;33674 -1;34076 -1;34470 -1;29904 -1;35726 -1;37\
    545 -1;37696 -1;40373 -1;40475 -1;40634 -1;40712 -1;33518 -1;41143 -1;41558 -1;41662 -1;42101 \
    -1;42236 -1;42467 -1;42587 -1;36385 -1;42334 -1;42922 -1;42972 -1;43076 -1;43103 -1;43172 -1;4\
    3248 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11118 B13056.71;26106 B13056.129;27965 B13056.76;29241 B13056.106;30067 B13056.77;33172 B13056\
    .121;33674 B13056.78;34076 B13056.107;34470 B13056.79;29904 B13056.130;35726 B13056.84;37545 B\
    13056.110;37696 B13056.85;40373 B13056.123;40475 B13056.86;40634 B13056.111;40712 B13056.87;33\
    518 B13056.131;41143 B13056.141;41558 B13056.114;41662 B13056.93;42101 B13056.125;42236 B13056\
    .94;42467 B13056.115;42587 B13056.95;36385 B13056.132;42334 B13056.100;42922 B13056.118;42972 \
    B13056.101;43076 B13056.140;43103 B13056.102;43172 B13056.119;43248 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11115 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (242665) 33554432, degreeTerms% "11115 1;1111\
    7 -1;26140 -1;27976 -1;29254 -1;30090 -1;33182 -1;33695 -1;34083 -1;34482 -1;29904 -1;3572\
    6 -1;37545 -1;37696 -1;40373 -1;40475 -1;40634 -1;40712 -1;33574 -1;41166 -1;41568 -1;4167\
    3 -1;42116 -1;42243 -1;42478 -1;42599 -1;36385 -1;42334 -1;42922 -1;42972 -1;43076 -1;4310\
    3 -1;43172 -1;43248 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11117 B13056.71;26140 B13056.136;27976 B13056.80;29254 B13056.108;30090 B13056.81;33182 B13056\
    .122;33695 B13056.82;34083 B13056.109;34482 B13056.83;29904 B13056.130;35726 B13056.84;37545 B\
    13056.110;37696 B13056.85;40373 B13056.123;40475 B13056.86;40634 B13056.111;40712 B13056.87;33\
    574 B13056.134;41166 B13056.135;41568 B13056.116;41673 B13056.97;42116 B13056.126;42243 B13056\
    .142;42478 B13056.117;42599 B13056.99;36385 B13056.132;42334 B13056.100;42922 B13056.118;4297\
    2 B13056.101;43076 B13056.140;43103 B13056.102;43172 B13056.119;43248 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11115 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1244301) 67108864, degreeTerms% "11115 1;11116 -\
    1;30503 -1;35066 -1;35283 -1;35513 -1;35713 -1;36189 -1;36276 -1;36481 -1;33518 -1;41143 -1;41\
    558 -1;41662 -1;42101 -1;42236 -1;42467 -1;42587 -1;33574 -1;41166 -1;41568 -1;41673 -1;42116 \
    -1;42243 -1;42478 -1;42599 -1;36385 -1;42334 -1;42922 -1;42972 -1;43076 -1;43103 -1;43172 -1;4\
    3248 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11116 B13056.71;30503 B13056.133;35066 B13056.88;35283 B13056.112;35513 B13056.89;35713 B13056\
    .124;36189 B13056.90;36276 B13056.113;36481 B13056.91;33518 B13056.131;41143 B13056.141;41558 \
    B13056.114;41662 B13056.93;42101 B13056.125;42236 B13056.94;42467 B13056.115;42587 B13056.95;3\
    3574 B13056.134;41166 B13056.135;41568 B13056.116;41673 B13056.97;42116 B13056.126;42243 B1305\
    6.142;42478 B13056.117;42599 B13056.99;36385 B13056.132;42334 B13056.100;42922 B13056.118;4297\
    2 B13056.101;43076 B13056.140;43103 B13056.102;43172 B13056.119;43248 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11122 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (196835) 8388608, degreeTerms% "11122 1;1112\
    7 -1;19267 -1;20697 -1;21196 -1;21423 -1;27966 -2;30069 -2;33676 -2;34472 -2;35727 -1;3769\
    7 -1;40476 -1;40713 -1;35067 -1;35514 -1;36190 -1;36482 -1;41146 -2;41663 -2;42237 -2;4258\
    8 -2;42338 -1;42973 -1;43104 -1;43249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11127 B13056.71;19267 B13056.72;20697 B13056.73;21196 B13056.74;21423 B13056.75;27966 B13056.7\
    6;30069 B13056.77;33676 B13056.78;34472 B13056.79;27966 B13056.80;30069 B13056.81;33676 B13056\
    .82;34472 B13056.83;35727 B13056.84;37697 B13056.85;40476 B13056.86;40713 B13056.87;35067 B130\
    56.88;35514 B13056.89;36190 B13056.90;36482 B13056.91;41146 B13056.141;41663 B13056.93;42237 B\
    13056.143;42588 B13056.95;41146 B13056.135;41663 B13056.97;42237 B13056.142;42588 B13056.99;42\
    338 B13056.100;42973 B13056.101;43104 B13056.102;43249 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11122 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3241) 33554432, degreeTerms% "11122 1;1112\
    6 -1;19752 -1;20697 -1;21293 -1;21423 -1;29243 -2;30069 -2;34077 -2;34472 -2;37546 -1;3769\
    7 -1;40635 -1;40713 -1;35284 -1;35514 -1;36277 -1;36482 -1;41559 -2;41663 -2;42468 -2;4258\
    8 -2;42923 -1;42973 -1;43173 -1;43249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11126 B13056.71;19752 B13056.104;20697 B13056.73;21293 B13056.105;21423 B13056.75;29243 B13056\
    .106;30069 B13056.77;34077 B13056.107;34472 B13056.79;29243 B13056.108;30069 B13056.81;34077 B\
    13056.109;34472 B13056.83;37546 B13056.110;37697 B13056.85;40635 B13056.111;40713 B13056.87;35\
    284 B13056.112;35514 B13056.89;36277 B13056.113;36482 B13056.91;41559 B13056.114;41663 B13056.\
    93;42468 B13056.115;42588 B13056.95;41559 B13056.116;41663 B13056.97;42468 B13056.117;42588 B1\
    3056.99;42923 B13056.118;42973 B13056.101;43173 B13056.119;43249 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11122 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-794123) 33554432, degreeTerms% "11122 1;11125 -\
    1;20845 -1;21196 -1;21293 -1;21423 -1;33173 -2;33676 -2;34077 -2;34472 -2;40374 -1;40476 -1;40\
    635 -1;40713 -1;35714 -1;36190 -1;36277 -1;36482 -1;42103 -2;42237 -2;42468 -2;42588 -2;43077 \
    -1;43104 -1;43173 -1;43249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11125 B13056.71;20845 B13056.120;21196 B13056.74;21293 B13056.105;21423 B13056.75;33173 B13056\
    .121;33676 B13056.78;34077 B13056.107;34472 B13056.79;33173 B13056.122;33676 B13056.82;34077 B\
    13056.109;34472 B13056.83;40374 B13056.123;40476 B13056.86;40635 B13056.111;40713 B13056.87;35\
    714 B13056.124;36190 B13056.90;36277 B13056.113;36482 B13056.91;42103 B13056.125;42237 B13056.\
    143;42468 B13056.115;42588 B13056.95;42103 B13056.126;42237 B13056.142;42468 B13056.117;42588 \
    B13056.99;43077 B13056.127;43104 B13056.102;43173 B13056.119;43249 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11122 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-5071) 33554432, degreeTerms% "11122 1;1112\
    4 -1;26110 -1;27966 -1;29243 -1;30069 -1;33173 -1;33676 -1;34077 -1;34472 -1;29908 -1;3572\
    7 -1;37546 -1;37697 -1;40374 -1;40476 -1;40635 -1;40713 -1;33525 -1;41146 -1;41559 -1;4166\
    3 -1;42103 -1;42237 -1;42468 -1;42588 -1;36388 -1;42338 -1;42923 -1;42973 -1;43077 -1;4310\
    4 -1;43173 -1;43249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11124 B13056.128;26110 B13056.129;27966 B13056.76;29243 B13056.106;30069 B13056.77;33173 B1305\
    6.121;33676 B13056.78;34077 B13056.107;34472 B13056.79;29908 B13056.130;35727 B13056.84;37546 \
    B13056.110;37697 B13056.85;40374 B13056.123;40476 B13056.86;40635 B13056.111;40713 B13056.87;3\
    3525 B13056.131;41146 B13056.141;41559 B13056.114;41663 B13056.93;42103 B13056.125;42237 B1305\
    6.143;42468 B13056.115;42588 B13056.95;36388 B13056.132;42338 B13056.100;42923 B13056.118;4297\
    3 B13056.101;43077 B13056.127;43104 B13056.102;43173 B13056.119;43249 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5071) 33554432, degreeTerms% "11122 1;1112\
    4 -1;26110 -1;27966 -1;29243 -1;30069 -1;33173 -1;33676 -1;34077 -1;34472 -1;29908 -1;3572\
    7 -1;37546 -1;37697 -1;40374 -1;40476 -1;40635 -1;40713 -1;33525 -1;41146 -1;41559 -1;4166\
    3 -1;42103 -1;42237 -1;42468 -1;42588 -1;36388 -1;42338 -1;42923 -1;42973 -1;43077 -1;4310\
    4 -1;43173 -1;43249 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11122 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1194813) 33554432, degreeTerms% "11122 1;11123 \
    -1;30506 -1;35067 -1;35284 -1;35514 -1;35714 -1;36190 -1;36277 -1;36482 -1;33525 -2;41146 -2;4\
    1559 -2;41663 -2;42103 -2;42237 -2;42468 -2;42588 -2;36388 -1;42338 -1;42923 -1;42973 -1;4307\
    7 -1;43104 -1;43173 -1;43249 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11123 B13056.71;30506 B13056.133;35067 B13056.88;35284 B13056.112;35514 B13056.89;35714 B13056\
    .124;36190 B13056.90;36277 B13056.113;36482 B13056.91;33525 B13056.131;41146 B13056.141;41559 \
    B13056.114;41663 B13056.93;42103 B13056.125;42237 B13056.143;42468 B13056.115;42588 B13056.95;\
    33525 B13056.134;41146 B13056.135;41559 B13056.116;41663 B13056.97;42103 B13056.126;42237 B130\
    56.142;42468 B13056.117;42588 B13056.99;36388 B13056.132;42338 B13056.100;42923 B13056.118;429\
    73 B13056.101;43077 B13056.127;43104 B13056.102;43173 B13056.119;43249 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11128 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (2969959) 67108864, degreeTerms% "11128 1;11134 -\
    1;19268 -1;20698 -1;21197 -1;21424 -1;27968 -1;30071 -1;33677 -1;34473 -1;27978 -1;30092 -1;33\
    696 -1;34483 -1;35728 -1;37700 -1;40477 -1;40714 -1;35055 -1;35507 -1;36176 -1;36474 -1;41146 \
    -1;41664 -1;42237 -1;42589 -1;41167 -1;41674 -1;42244 -1;42600 -1;42342 -1;42974 -1;43105 -1;4\
    3250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11134 B13056.71;19268 B13056.72;20698 B13056.73;21197 B13056.74;21424 B13056.75;27968 B13056.7\
    6;30071 B13056.77;33677 B13056.78;34473 B13056.79;27978 B13056.80;30092 B13056.81;33696 B13056\
    .82;34483 B13056.83;35728 B13056.84;37700 B13056.85;40477 B13056.86;40714 B13056.87;35055 B130\
    56.88;35507 B13056.89;36176 B13056.90;36474 B13056.91;41146 B13056.92;41664 B13056.93;42237 B1\
    3056.94;42589 B13056.95;41167 B13056.135;41674 B13056.97;42244 B13056.98;42600 B13056.99;4234\
    2 B13056.100;42974 B13056.101;43105 B13056.102;43250 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11128 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (198421) 8388608, degreeTerms% "11128 1;1113\
    3 -1;19753 -1;20698 -1;21294 -1;21424 -1;29244 -1;30071 -1;34078 -1;34473 -1;29255 -1;3009\
    2 -1;34084 -1;34483 -1;37548 -1;37700 -1;40636 -1;40714 -1;35280 -1;35507 -1;36272 -1;3647\
    4 -1;41560 -1;41664 -1;42469 -1;42589 -1;41569 -1;41674 -1;42479 -1;42600 -1;42924 -1;4297\
    4 -1;43174 -1;43250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11133 B13056.71;19753 B13056.104;20698 B13056.73;21294 B13056.105;21424 B13056.75;29244 B13056\
    .106;30071 B13056.77;34078 B13056.107;34473 B13056.79;29255 B13056.108;30092 B13056.81;34084 B\
    13056.109;34483 B13056.83;37548 B13056.110;37700 B13056.85;40636 B13056.111;40714 B13056.87;35\
    280 B13056.112;35507 B13056.89;36272 B13056.113;36474 B13056.91;41560 B13056.114;41664 B13056.\
    93;42469 B13056.115;42589 B13056.95;41569 B13056.116;41674 B13056.97;42479 B13056.117;42600 B1\
    3056.99;42924 B13056.118;42974 B13056.101;43174 B13056.119;43250 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11128 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1950875) 67108864, degreeTerms% "11128 1;1\
    1132 -1;20846 -1;21197 -1;21294 -1;21424 -1;33174 -1;33677 -1;34078 -1;34473 -1;33183 -1;3\
    3696 -1;34084 -1;34483 -1;40375 -1;40477 -1;40636 -1;40714 -1;35709 -1;36176 -1;36272 -1;3\
    6474 -1;42102 -1;42237 -1;42469 -1;42589 -1;42108 -1;42244 -1;42479 -1;42600 -1;43078 -1;4\
    3105 -1;43174 -1;43250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11132 B13056.71;20846 B13056.120;21197 B13056.74;21294 B13056.105;21424 B13056.75;33174 B13056\
    .121;33677 B13056.78;34078 B13056.107;34473 B13056.79;33183 B13056.122;33696 B13056.82;34084 B\
    13056.109;34483 B13056.83;40375 B13056.123;40477 B13056.86;40636 B13056.111;40714 B13056.87;35\
    709 B13056.124;36176 B13056.90;36272 B13056.113;36474 B13056.91;42102 B13056.125;42237 B13056.\
    94;42469 B13056.115;42589 B13056.95;42108 B13056.126;42244 B13056.98;42479 B13056.117;42600 B1\
    3056.99;43078 B13056.127;43105 B13056.102;43174 B13056.119;43250 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11128 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (791103) 33554432, degreeTerms% "11128 1;11131 -\
    1;26111 -1;27968 -1;29244 -1;30071 -1;33174 -1;33677 -1;34078 -1;34473 -1;29912 -1;35728 -1;37\
    548 -1;37700 -1;40375 -1;40477 -1;40636 -1;40714 -1;33522 -1;41146 -1;41560 -1;41664 -1;42102 \
    -1;42237 -1;42469 -1;42589 -1;36391 -1;42342 -1;42924 -1;42974 -1;43078 -1;43105 -1;43174 -1;4\
    3250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11131 B13056.71;26111 B13056.129;27968 B13056.76;29244 B13056.106;30071 B13056.77;33174 B13056\
    .121;33677 B13056.78;34078 B13056.107;34473 B13056.79;29912 B13056.130;35728 B13056.84;37548 B\
    13056.110;37700 B13056.85;40375 B13056.123;40477 B13056.86;40636 B13056.111;40714 B13056.87;33\
    522 B13056.131;41146 B13056.92;41560 B13056.114;41664 B13056.93;42102 B13056.125;42237 B13056.\
    94;42469 B13056.115;42589 B13056.95;36391 B13056.132;42342 B13056.100;42924 B13056.118;42974 B\
    13056.101;43078 B13056.127;43105 B13056.102;43174 B13056.119;43250 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11128 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (180645) 33554432, degreeTerms% "11128 1;11130 -\
    1;26141 -1;27978 -1;29255 -1;30092 -1;33183 -1;33696 -1;34084 -1;34483 -1;29912 -1;35728 -1;37\
    548 -1;37700 -1;40375 -1;40477 -1;40636 -1;40714 -1;33559 -1;41167 -1;41569 -1;41674 -1;42108 \
    -1;42244 -1;42479 -1;42600 -1;36391 -1;42342 -1;42924 -1;42974 -1;43078 -1;43105 -1;43174 -1;4\
    3250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11130 B13056.71;26141 B13056.136;27978 B13056.80;29255 B13056.108;30092 B13056.81;33183 B13056\
    .122;33696 B13056.82;34084 B13056.109;34483 B13056.83;29912 B13056.130;35728 B13056.84;37548 B\
    13056.110;37700 B13056.85;40375 B13056.123;40477 B13056.86;40636 B13056.111;40714 B13056.87;33\
    559 B13056.134;41167 B13056.135;41569 B13056.116;41674 B13056.97;42108 B13056.126;42244 B13056\
    .98;42479 B13056.117;42600 B13056.99;36391 B13056.132;42342 B13056.100;42924 B13056.118;42974 \
    B13056.101;43078 B13056.127;43105 B13056.102;43174 B13056.119;43250 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11128 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (15003) 1048576, degreeTerms% "11128 1;1112\
    9 -1;30488 -1;35055 -1;35280 -1;35507 -1;35709 -1;36176 -1;36272 -1;36474 -1;33522 -1;4114\
    6 -1;41560 -1;41664 -1;42102 -1;42237 -1;42469 -1;42589 -1;33559 -1;41167 -1;41569 -1;4167\
    4 -1;42108 -1;42244 -1;42479 -1;42600 -1;36391 -1;42342 -1;42924 -1;42974 -1;43078 -1;4310\
    5 -1;43174 -1;43250 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11129 B13056.71;30488 B13056.133;35055 B13056.88;35280 B13056.112;35507 B13056.89;35709 B13056\
    .124;36176 B13056.90;36272 B13056.113;36474 B13056.91;33522 B13056.131;41146 B13056.92;41560 B\
    13056.114;41664 B13056.93;42102 B13056.125;42237 B13056.94;42469 B13056.115;42589 B13056.95;33\
    559 B13056.134;41167 B13056.135;41569 B13056.116;41674 B13056.97;42108 B13056.126;42244 B13056\
    .98;42479 B13056.117;42600 B13056.99;36391 B13056.132;42342 B13056.100;42924 B13056.118;42974 \
    B13056.101;43078 B13056.127;43105 B13056.102;43174 B13056.119;43250 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11135 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (52637) 2097152, degreeTerms% "11135 1;1114\
    1 -1;19270 -1;20699 -1;21202 -1;21425 -1;27970 -1;30072 -1;33678 -1;34474 -1;27983 -1;3009\
    4 -1;33698 -1;34485 -1;35730 -1;37701 -1;40478 -1;40716 -1;35069 -1;35516 -1;36195 -1;3648\
    5 -1;41144 -1;41666 -1;42238 -1;42591 -1;41170 -1;41677 -1;42246 -1;42603 -1;42336 -1;4297\
    9 -1;43109 -1;43251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11141 B13056.71;19270 B13056.72;20699 B13056.73;21202 B13056.74;21425 B13056.75;27970 B13056.7\
    6;30072 B13056.77;33678 B13056.78;34474 B13056.79;27983 B13056.80;30094 B13056.81;33698 B13056\
    .82;34485 B13056.83;35730 B13056.84;37701 B13056.85;40478 B13056.86;40716 B13056.87;35069 B130\
    56.88;35516 B13056.89;36195 B13056.90;36485 B13056.91;41144 B13056.141;41666 B13056.93;42238 B\
    13056.94;42591 B13056.95;41170 B13056.135;41677 B13056.97;42246 B13056.142;42603 B13056.99;423\
    36 B13056.100;42979 B13056.101;43109 B13056.102;43251 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13152


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11135 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-154265) 33554432, degreeTerms% "11135 1;11140 -\
    1;19731 -1;20699 -1;21279 -1;21425 -1;29207 -1;30072 -1;34031 -1;34474 -1;29219 -1;30094 -1;34\
    053 -1;34485 -1;37549 -1;37701 -1;40637 -1;40716 -1;35269 -1;35516 -1;36264 -1;36485 -1;41561 \
    -1;41666 -1;42470 -1;42591 -1;41570 -1;41677 -1;42480 -1;42603 -1;42926 -1;42979 -1;43175 -1;4\
    3251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11140 B13056.71;19731 B13056.104;20699 B13056.73;21279 B13056.105;21425 B13056.75;29207 B13056\
    .106;30072 B13056.77;34031 B13056.107;34474 B13056.79;29219 B13056.108;30094 B13056.81;34053 B\
    13056.109;34485 B13056.83;37549 B13056.110;37701 B13056.85;40637 B13056.111;40716 B13056.87;35\
    269 B13056.112;35516 B13056.89;36264 B13056.113;36485 B13056.91;41561 B13056.114;41666 B13056.\
    93;42470 B13056.115;42591 B13056.95;41570 B13056.116;41677 B13056.97;42480 B13056.117;42603 B1\
    3056.99;42926 B13056.118;42979 B13056.101;43175 B13056.119;43251 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11135 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-141877) 16777216, degreeTerms% "11135 1;11139 -\
    1;20847 -1;21202 -1;21279 -1;21425 -1;33175 -1;33678 -1;34031 -1;34474 -1;33185 -1;33698 -1;34\
    053 -1;34485 -1;40376 -1;40478 -1;40637 -1;40716 -1;35716 -1;36195 -1;36264 -1;36485 -1;42102 \
    -1;42238 -1;42470 -1;42591 -1;42118 -1;42246 -1;42480 -1;42603 -1;43078 -1;43109 -1;43175 -1;4\
    3251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11139 B13056.71;20847 B13056.120;21202 B13056.74;21279 B13056.105;21425 B13056.75;33175 B13056\
    .121;33678 B13056.78;34031 B13056.107;34474 B13056.79;33185 B13056.122;33698 B13056.82;34053 B\
    13056.109;34485 B13056.83;40376 B13056.123;40478 B13056.86;40637 B13056.111;40716 B13056.87;35\
    716 B13056.124;36195 B13056.90;36264 B13056.113;36485 B13056.91;42102 B13056.144;42238 B13056.\
    94;42470 B13056.115;42591 B13056.95;42118 B13056.126;42246 B13056.142;42480 B13056.117;42603 B\
    13056.99;43078 B13056.140;43109 B13056.102;43175 B13056.119;43251 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11135 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (81235) 16777216, degreeTerms% "11135 1;1113\
    8 -1;26107 -1;27970 -1;29207 -1;30072 -1;33175 -1;33678 -1;34031 -1;34474 -1;29905 -1;3573\
    0 -1;37549 -1;37701 -1;40376 -1;40478 -1;40637 -1;40716 -1;33520 -1;41144 -1;41561 -1;4166\
    6 -1;42102 -1;42238 -1;42470 -1;42591 -1;36387 -1;42336 -1;42926 -1;42979 -1;43078 -1;4310\
    9 -1;43175 -1;43251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11138 B13056.71;26107 B13056.129;27970 B13056.76;29207 B13056.106;30072 B13056.77;33175 B13056\
    .121;33678 B13056.78;34031 B13056.107;34474 B13056.79;29905 B13056.130;35730 B13056.84;37549 B\
    13056.110;37701 B13056.85;40376 B13056.123;40478 B13056.86;40637 B13056.111;40716 B13056.87;33\
    520 B13056.131;41144 B13056.141;41561 B13056.114;41666 B13056.93;42102 B13056.144;42238 B13056\
    .94;42470 B13056.115;42591 B13056.95;36387 B13056.132;42336 B13056.100;42926 B13056.118;42979 \
    B13056.101;43078 B13056.140;43109 B13056.102;43175 B13056.119;43251 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11135 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-64459) 4194304, degreeTerms% "11135 1;1113\
    7 -1;26143 -1;27983 -1;29219 -1;30094 -1;33185 -1;33698 -1;34053 -1;34485 -1;29905 -1;3573\
    0 -1;37549 -1;37701 -1;40376 -1;40478 -1;40637 -1;40716 -1;33576 -1;41170 -1;41570 -1;4167\
    7 -1;42118 -1;42246 -1;42480 -1;42603 -1;36387 -1;42336 -1;42926 -1;42979 -1;43078 -1;4310\
    9 -1;43175 -1;43251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11137 B13056.71;26143 B13056.136;27983 B13056.80;29219 B13056.108;30094 B13056.81;33185 B13056\
    .122;33698 B13056.82;34053 B13056.109;34485 B13056.83;29905 B13056.130;35730 B13056.84;37549 B\
    13056.110;37701 B13056.85;40376 B13056.123;40478 B13056.86;40637 B13056.111;40716 B13056.87;33\
    576 B13056.134;41170 B13056.135;41570 B13056.116;41677 B13056.97;42118 B13056.126;42246 B13056\
    .142;42480 B13056.117;42603 B13056.99;36387 B13056.132;42336 B13056.100;42926 B13056.118;4297\
    9 B13056.101;43078 B13056.140;43109 B13056.102;43175 B13056.119;43251 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11135 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (213691) 8388608, degreeTerms% "11135 1;1113\
    6 -1;30505 -1;35069 -1;35269 -1;35516 -1;35716 -1;36195 -1;36264 -1;36485 -1;33520 -1;4114\
    4 -1;41561 -1;41666 -1;42102 -1;42238 -1;42470 -1;42591 -1;33576 -1;41170 -1;41570 -1;4167\
    7 -1;42118 -1;42246 -1;42480 -1;42603 -1;36387 -1;42336 -1;42926 -1;42979 -1;43078 -1;4310\
    9 -1;43175 -1;43251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11136 B13056.71;30505 B13056.133;35069 B13056.88;35269 B13056.112;35516 B13056.89;35716 B13056\
    .124;36195 B13056.90;36264 B13056.113;36485 B13056.91;33520 B13056.131;41144 B13056.141;41561 \
    B13056.114;41666 B13056.93;42102 B13056.144;42238 B13056.94;42470 B13056.115;42591 B13056.95;3\
    3576 B13056.134;41170 B13056.135;41570 B13056.116;41677 B13056.97;42118 B13056.126;42246 B1305\
    6.142;42480 B13056.117;42603 B13056.99;36387 B13056.132;42336 B13056.100;42926 B13056.118;4297\
    9 B13056.101;43078 B13056.140;43109 B13056.102;43175 B13056.119;43251 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11142 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (57813) 33554432, degreeTerms% "11142 1;1114\
    8 -1;19271 -1;20700 -1;21203 -1;21426 -1;27973 -1;30073 -1;33679 -1;34476 -1;27980 -1;3009\
    3 -1;33697 -1;34484 -1;35732 -1;37702 -1;40479 -1;40717 -1;35070 -1;35517 -1;36196 -1;3648\
    6 -1;41148 -1;41667 -1;42239 -1;42592 -1;41152 -1;41676 -1;42245 -1;42602 -1;42340 -1;4298\
    0 -1;43110 -1;43252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11148 B13056.71;19271 B13056.72;20700 B13056.73;21203 B13056.74;21426 B13056.75;27973 B13056.7\
    6;30073 B13056.77;33679 B13056.78;34476 B13056.79;27980 B13056.80;30093 B13056.81;33697 B13056\
    .82;34484 B13056.83;35732 B13056.84;37702 B13056.85;40479 B13056.86;40717 B13056.87;35070 B130\
    56.88;35517 B13056.89;36196 B13056.90;36486 B13056.91;41148 B13056.141;41667 B13056.93;42239 B\
    13056.143;42592 B13056.95;41152 B13056.135;41676 B13056.97;42245 B13056.142;42602 B13056.99;42\
    340 B13056.100;42980 B13056.101;43110 B13056.102;43252 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11142 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1798373) 67108864, degreeTerms% "11142 1;11\
    147 -1;19732 -1;20700 -1;21280 -1;21426 -1;29217 -1;30073 -1;34052 -1;34476 -1;29209 -1;30\
    093 -1;34032 -1;34484 -1;37550 -1;37702 -1;40638 -1;40717 -1;35270 -1;35517 -1;36265 -1;36\
    486 -1;41562 -1;41667 -1;42471 -1;42592 -1;41563 -1;41676 -1;42472 -1;42602 -1;42927 -1;42\
    980 -1;43176 -1;43252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11147 B13056.71;19732 B13056.145;20700 B13056.73;21280 B13056.146;21426 B13056.75;29217 B13056\
    .106;30073 B13056.77;34052 B13056.107;34476 B13056.79;29209 B13056.108;30093 B13056.81;34032 B\
    13056.109;34484 B13056.83;37550 B13056.110;37702 B13056.85;40638 B13056.111;40717 B13056.87;35\
    270 B13056.147;35517 B13056.89;36265 B13056.148;36486 B13056.91;41562 B13056.114;41667 B13056.\
    93;42471 B13056.115;42592 B13056.95;41563 B13056.149;41676 B13056.97;42472 B13056.150;42602 B1\
    3056.99;42927 B13056.118;42980 B13056.101;43176 B13056.119;43252 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11142 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2434215) 67108864, degreeTerms% "11142 1;11\
    146 -1;20848 -1;21203 -1;21280 -1;21426 -1;33176 -1;33679 -1;34052 -1;34476 -1;33184 -1;33\
    697 -1;34032 -1;34484 -1;40377 -1;40479 -1;40638 -1;40717 -1;35717 -1;36196 -1;36265 -1;36\
    486 -1;42105 -1;42239 -1;42471 -1;42592 -1;42114 -1;42245 -1;42472 -1;42602 -1;43080 -1;43\
    110 -1;43176 -1;43252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11146 B13056.71;20848 B13056.120;21203 B13056.74;21280 B13056.146;21426 B13056.75;33176 B13056\
    .121;33679 B13056.78;34052 B13056.107;34476 B13056.79;33184 B13056.122;33697 B13056.82;34032 B\
    13056.109;34484 B13056.83;40377 B13056.123;40479 B13056.86;40638 B13056.111;40717 B13056.87;35\
    717 B13056.124;36196 B13056.90;36265 B13056.148;36486 B13056.91;42105 B13056.125;42239 B13056.\
    143;42471 B13056.115;42592 B13056.95;42114 B13056.151;42245 B13056.142;42472 B13056.150;42602 \
    B13056.99;43080 B13056.140;43110 B13056.102;43176 B13056.119;43252 B13056.103"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11142 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-583041) 33554432, degreeTerms% "11142 1;11145 -\
    1;26113 -1;27973 -1;29217 -1;30073 -1;33176 -1;33679 -1;34052 -1;34476 -1;29909 -1;35732 -1;37\
    550 -1;37702 -1;40377 -1;40479 -1;40638 -1;40717 -1;33527 -1;41148 -1;41562 -1;41667 -1;42105 \
    -1;42239 -1;42471 -1;42592 -1;36390 -1;42340 -1;42927 -1;42980 -1;43080 -1;43110 -1;43176 -1;4\
    3252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11145 B13056.71;26113 B13056.129;27973 B13056.76;29217 B13056.106;30073 B13056.77;33176 B13056\
    .121;33679 B13056.78;34052 B13056.107;34476 B13056.79;29909 B13056.130;35732 B13056.84;37550 B\
    13056.110;37702 B13056.85;40377 B13056.123;40479 B13056.86;40638 B13056.111;40717 B13056.87;33\
    527 B13056.131;41148 B13056.141;41562 B13056.114;41667 B13056.93;42105 B13056.125;42239 B13056\
    .143;42471 B13056.115;42592 B13056.95;36390 B13056.132;42340 B13056.100;42927 B13056.118;4298\
    0 B13056.101;43080 B13056.140;43110 B13056.102;43176 B13056.119;43252 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11142 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (2106973) 67108864, degreeTerms% "11142 1;11144 -\
    1;26119 -1;27980 -1;29209 -1;30093 -1;33184 -1;33697 -1;34032 -1;34484 -1;29909 -1;35732 -1;37\
    550 -1;37702 -1;40377 -1;40479 -1;40638 -1;40717 -1;33544 -1;41152 -1;41563 -1;41676 -1;42114 \
    -1;42245 -1;42472 -1;42602 -1;36390 -1;42340 -1;42927 -1;42980 -1;43080 -1;43110 -1;43176 -1;4\
    3252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11144 B13056.71;26119 B13056.136;27980 B13056.80;29209 B13056.108;30093 B13056.81;33184 B13056\
    .122;33697 B13056.82;34032 B13056.109;34484 B13056.83;29909 B13056.130;35732 B13056.84;37550 B\
    13056.110;37702 B13056.85;40377 B13056.123;40479 B13056.86;40638 B13056.111;40717 B13056.87;33\
    544 B13056.134;41152 B13056.135;41563 B13056.149;41676 B13056.97;42114 B13056.151;42245 B13056\
    .142;42472 B13056.150;42602 B13056.99;36390 B13056.132;42340 B13056.100;42927 B13056.118;4298\
    0 B13056.101;43080 B13056.140;43110 B13056.102;43176 B13056.119;43252 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11142 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-76965) 4194304, degreeTerms% "11142 1;1114\
    3 -1;30508 -1;35070 -1;35270 -1;35517 -1;35717 -1;36196 -1;36265 -1;36486 -1;33527 -1;4114\
    8 -1;41562 -1;41667 -1;42105 -1;42239 -1;42471 -1;42592 -1;33544 -1;41152 -1;41563 -1;4167\
    6 -1;42114 -1;42245 -1;42472 -1;42602 -1;36390 -1;42340 -1;42927 -1;42980 -1;43080 -1;4311\
    0 -1;43176 -1;43252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11143 B13056.71;30508 B13056.133;35070 B13056.88;35270 B13056.147;35517 B13056.89;35717 B13056\
    .124;36196 B13056.90;36265 B13056.148;36486 B13056.91;33527 B13056.131;41148 B13056.141;41562 \
    B13056.114;41667 B13056.93;42105 B13056.125;42239 B13056.143;42471 B13056.115;42592 B13056.95;\
    33544 B13056.134;41152 B13056.135;41563 B13056.149;41676 B13056.97;42114 B13056.151;42245 B130\
    56.142;42472 B13056.150;42602 B13056.99;36390 B13056.132;42340 B13056.100;42927 B13056.118;429\
    80 B13056.101;43080 B13056.140;43110 B13056.102;43176 B13056.119;43252 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11149 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1504691) 67108864, degreeTerms% "11149 1;1\
    1155 -1;19272 -1;20701 -1;21204 -1;21427 -1;27974 -1;30075 -1;33680 -1;34477 -1;27984 -1;3\
    0096 -1;33699 -1;34486 -1;35734 -1;37704 -1;40480 -1;40718 -1;35068 -1;35515 -1;36194 -1;3\
    6484 -1;41148 -1;41668 -1;42239 -1;42593 -1;41172 -1;41678 -1;42247 -1;42604 -1;42346 -1;4\
    2981 -1;43111 -1;43253 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11155 B13056.71;19272 B13056.72;20701 B13056.73;21204 B13056.74;21427 B13056.75;27974 B13056.7\
    6;30075 B13056.77;33680 B13056.78;34477 B13056.79;27984 B13056.80;30096 B13056.81;33699 B13056\
    .82;34486 B13056.83;35734 B13056.84;37704 B13056.85;40480 B13056.86;40718 B13056.87;35068 B130\
    56.88;35515 B13056.89;36194 B13056.90;36484 B13056.91;41148 B13056.92;41668 B13056.93;42239 B1\
    3056.94;42593 B13056.95;41172 B13056.135;41678 B13056.97;42247 B13056.142;42604 B13056.99;4234\
    6 B13056.100;42981 B13056.101;43111 B13056.102;43253 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11149 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (864575) 33554432, degreeTerms% "11149 1;11154 -\
    1;19739 -1;20701 -1;21287 -1;21427 -1;29234 -1;30075 -1;34061 -1;34477 -1;29236 -1;30096 -1;34\
    062 -1;34486 -1;37552 -1;37704 -1;40639 -1;40718 -1;35255 -1;35515 -1;36258 -1;36484 -1;41563 \
    -1;41668 -1;42472 -1;42593 -1;41571 -1;41678 -1;42481 -1;42604 -1;42928 -1;42981 -1;43177 -1;4\
    3253 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11154 B13056.71;19739 B13056.104;20701 B13056.73;21287 B13056.138;21427 B13056.75;29234 B13056\
    .106;30075 B13056.77;34061 B13056.107;34477 B13056.79;29236 B13056.108;30096 B13056.81;34062 B\
    13056.109;34486 B13056.83;37552 B13056.110;37704 B13056.85;40639 B13056.111;40718 B13056.87;35\
    255 B13056.112;35515 B13056.89;36258 B13056.139;36484 B13056.91;41563 B13056.114;41668 B13056.\
    93;42472 B13056.115;42593 B13056.95;41571 B13056.116;41678 B13056.97;42481 B13056.117;42604 B1\
    3056.99;42928 B13056.118;42981 B13056.101;43177 B13056.119;43253 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11149 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-560967) 33554432, degreeTerms% "11149 1;11\
    153 -1;20849 -1;21204 -1;21287 -1;21427 -1;33177 -1;33680 -1;34061 -1;34477 -1;33186 -1;33\
    699 -1;34062 -1;34486 -1;40378 -1;40480 -1;40639 -1;40718 -1;35715 -1;36194 -1;36258 -1;36\
    484 -1;42104 -1;42239 -1;42472 -1;42593 -1;42117 -1;42247 -1;42481 -1;42604 -1;43081 -1;43\
    111 -1;43177 -1;43253 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11153 B13056.71;20849 B13056.120;21204 B13056.74;21287 B13056.138;21427 B13056.75;33177 B13056\
    .121;33680 B13056.78;34061 B13056.107;34477 B13056.79;33186 B13056.122;33699 B13056.82;34062 B\
    13056.109;34486 B13056.83;40378 B13056.123;40480 B13056.86;40639 B13056.111;40718 B13056.87;35\
    715 B13056.124;36194 B13056.90;36258 B13056.139;36484 B13056.91;42104 B13056.125;42239 B13056.\
    94;42472 B13056.115;42593 B13056.95;42117 B13056.126;42247 B13056.142;42481 B13056.117;42604 B\
    13056.99;43081 B13056.140;43111 B13056.102;43177 B13056.119;43253 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11149 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (30011) 16777216, degreeTerms% "11149 1;1115\
    2 -1;26115 -1;27974 -1;29234 -1;30075 -1;33177 -1;33680 -1;34061 -1;34477 -1;29914 -1;3573\
    4 -1;37552 -1;37704 -1;40378 -1;40480 -1;40639 -1;40718 -1;33523 -1;41148 -1;41563 -1;4166\
    8 -1;42104 -1;42239 -1;42472 -1;42593 -1;36392 -1;42346 -1;42928 -1;42981 -1;43081 -1;4311\
    1 -1;43177 -1;43253 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11152 B13056.71;26115 B13056.129;27974 B13056.76;29234 B13056.106;30075 B13056.77;33177 B13056\
    .121;33680 B13056.78;34061 B13056.107;34477 B13056.79;29914 B13056.130;35734 B13056.84;37552 B\
    13056.110;37704 B13056.85;40378 B13056.123;40480 B13056.86;40639 B13056.111;40718 B13056.87;33\
    523 B13056.131;41148 B13056.92;41563 B13056.114;41668 B13056.93;42104 B13056.125;42239 B13056.\
    94;42472 B13056.115;42593 B13056.95;36392 B13056.132;42346 B13056.100;42928 B13056.118;42981 B\
    13056.101;43081 B13056.140;43111 B13056.102;43177 B13056.119;43253 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11149 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-154953) 33554432, degreeTerms% "11149 1;11\
    151 -1;26145 -1;27984 -1;29236 -1;30096 -1;33186 -1;33699 -1;34062 -1;34486 -1;29914 -1;35\
    734 -1;37552 -1;37704 -1;40378 -1;40480 -1;40639 -1;40718 -1;33565 -1;41172 -1;41571 -1;41\
    678 -1;42117 -1;42247 -1;42481 -1;42604 -1;36392 -1;42346 -1;42928 -1;42981 -1;43081 -1;43\
    111 -1;43177 -1;43253 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11151 B13056.71;26145 B13056.136;27984 B13056.80;29236 B13056.108;30096 B13056.81;33186 B13056\
    .122;33699 B13056.82;34062 B13056.109;34486 B13056.83;29914 B13056.130;35734 B13056.84;37552 B\
    13056.110;37704 B13056.85;40378 B13056.123;40480 B13056.86;40639 B13056.111;40718 B13056.87;33\
    565 B13056.134;41172 B13056.135;41571 B13056.116;41678 B13056.97;42117 B13056.126;42247 B13056\
    .142;42481 B13056.117;42604 B13056.99;36392 B13056.132;42346 B13056.100;42928 B13056.118;4298\
    1 B13056.101;43081 B13056.140;43111 B13056.102;43177 B13056.119;43253 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13168


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11149 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-400587) 67108864, degreeTerms% "11149 1;11150 -\
    1;30494 -1;35068 -1;35255 -1;35515 -1;35715 -1;36194 -1;36258 -1;36484 -1;33523 -1;41148 -1;41\
    563 -1;41668 -1;42104 -1;42239 -1;42472 -1;42593 -1;33565 -1;41172 -1;41571 -1;41678 -1;42117 \
    -1;42247 -1;42481 -1;42604 -1;36392 -1;42346 -1;42928 -1;42981 -1;43081 -1;43111 -1;43177 -1;4\
    3253 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11150 B13056.71;30494 B13056.133;35068 B13056.88;35255 B13056.112;35515 B13056.89;35715 B13056\
    .124;36194 B13056.90;36258 B13056.139;36484 B13056.91;33523 B13056.131;41148 B13056.92;41563 B\
    13056.114;41668 B13056.93;42104 B13056.125;42239 B13056.94;42472 B13056.115;42593 B13056.95;33\
    565 B13056.134;41172 B13056.135;41571 B13056.116;41678 B13056.97;42117 B13056.126;42247 B13056\
    .142;42481 B13056.117;42604 B13056.99;36392 B13056.132;42346 B13056.100;42928 B13056.118;4298\
    1 B13056.101;43081 B13056.140;43111 B13056.102;43177 B13056.119;43253 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11156 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-283243) 33554432, degreeTerms% "11156 1;11162 -\
    1;19273 -1;20702 -1;21199 -1;21428 -1;27971 -1;30076 -1;33681 -1;34478 -1;27985 -1;30099 -1;33\
    702 -1;34488 -1;35731 -1;37706 -1;40482 -1;40722 -1;35071 -1;35518 -1;36192 -1;36488 -1;41145 \
    -1;41671 -1;42241 -1;42597 -1;41171 -1;41682 -1;42252 -1;42609 -1;42337 -1;42982 -1;43112 -1;4\
    3254 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11162 B13056.71;19273 B13056.72;20702 B13056.73;21199 B13056.74;21428 B13056.75;27971 B13056.7\
    6;30076 B13056.77;33681 B13056.78;34478 B13056.79;27985 B13056.80;30099 B13056.81;33702 B13056\
    .82;34488 B13056.83;35731 B13056.84;37706 B13056.85;40482 B13056.86;40722 B13056.87;35071 B130\
    56.88;35518 B13056.89;36192 B13056.90;36488 B13056.91;41145 B13056.92;41671 B13056.93;42241 B1\
    3056.94;42597 B13056.95;41171 B13056.135;41682 B13056.97;42252 B13056.142;42609 B13056.99;4233\
    7 B13056.100;42982 B13056.101;43112 B13056.102;43254 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11156 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-717405) 33554432, degreeTerms% "11156 1;11161 -\
    1;19754 -1;20702 -1;21295 -1;21428 -1;29245 -1;30076 -1;34079 -1;34478 -1;29258 -1;30099 -1;34\
    087 -1;34488 -1;37554 -1;37706 -1;40643 -1;40722 -1;35285 -1;35518 -1;36278 -1;36488 -1;41566 \
    -1;41671 -1;42476 -1;42597 -1;41575 -1;41682 -1;42486 -1;42609 -1;42929 -1;42982 -1;43178 -1;4\
    3254 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11161 B13056.71;19754 B13056.104;20702 B13056.73;21295 B13056.105;21428 B13056.75;29245 B13056\
    .106;30076 B13056.77;34079 B13056.107;34478 B13056.79;29258 B13056.108;30099 B13056.81;34087 B\
    13056.109;34488 B13056.83;37554 B13056.110;37706 B13056.85;40643 B13056.111;40722 B13056.87;35\
    285 B13056.112;35518 B13056.89;36278 B13056.113;36488 B13056.91;41566 B13056.114;41671 B13056.\
    93;42476 B13056.115;42597 B13056.95;41575 B13056.116;41682 B13056.97;42486 B13056.117;42609 B1\
    3056.99;42929 B13056.118;42982 B13056.101;43178 B13056.119;43254 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11156 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1344007) 67108864, degreeTerms% "11156 1;11\
    160 -1;20833 -1;21199 -1;21295 -1;21428 -1;33178 -1;33681 -1;34079 -1;34478 -1;33189 -1;33\
    702 -1;34087 -1;34488 -1;40380 -1;40482 -1;40643 -1;40722 -1;35702 -1;36192 -1;36278 -1;36\
    488 -1;42090 -1;42241 -1;42476 -1;42597 -1;42120 -1;42252 -1;42486 -1;42609 -1;43068 -1;43\
    112 -1;43178 -1;43254 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11160 B13056.71;20833 B13056.120;21199 B13056.74;21295 B13056.105;21428 B13056.75;33178 B13056\
    .121;33681 B13056.78;34079 B13056.107;34478 B13056.79;33189 B13056.122;33702 B13056.82;34087 B\
    13056.109;34488 B13056.83;40380 B13056.123;40482 B13056.86;40643 B13056.111;40722 B13056.87;35\
    702 B13056.124;36192 B13056.90;36278 B13056.113;36488 B13056.91;42090 B13056.144;42241 B13056.\
    94;42476 B13056.115;42597 B13056.95;42120 B13056.126;42252 B13056.142;42486 B13056.117;42609 B\
    13056.99;43068 B13056.140;43112 B13056.102;43178 B13056.119;43254 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11156 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (920863) 67108864, degreeTerms% "11156 1;1115\
    9 -1;26108 -1;27971 -1;29245 -1;30076 -1;33178 -1;33681 -1;34079 -1;34478 -1;29906 -1;3573\
    1 -1;37554 -1;37706 -1;40380 -1;40482 -1;40643 -1;40722 -1;33519 -1;41145 -1;41566 -1;4167\
    1 -1;42090 -1;42241 -1;42476 -1;42597 -1;36386 -1;42337 -1;42929 -1;42982 -1;43068 -1;4311\
    2 -1;43178 -1;43254 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11159 B13056.71;26108 B13056.129;27971 B13056.76;29245 B13056.106;30076 B13056.77;33178 B13056\
    .121;33681 B13056.78;34079 B13056.107;34478 B13056.79;29906 B13056.130;35731 B13056.84;37554 B\
    13056.110;37706 B13056.85;40380 B13056.123;40482 B13056.86;40643 B13056.111;40722 B13056.87;33\
    519 B13056.131;41145 B13056.92;41566 B13056.114;41671 B13056.93;42090 B13056.144;42241 B13056.\
    94;42476 B13056.115;42597 B13056.95;36386 B13056.132;42337 B13056.100;42929 B13056.118;42982 B\
    13056.101;43068 B13056.140;43112 B13056.102;43178 B13056.119;43254 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11156 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (424765) 16777216, degreeTerms% "11156 1;1115\
    8 -1;26144 -1;27985 -1;29258 -1;30099 -1;33189 -1;33702 -1;34087 -1;34488 -1;29906 -1;3573\
    1 -1;37554 -1;37706 -1;40380 -1;40482 -1;40643 -1;40722 -1;33575 -1;41171 -1;41575 -1;4168\
    2 -1;42120 -1;42252 -1;42486 -1;42609 -1;36386 -1;42337 -1;42929 -1;42982 -1;43068 -1;4311\
    2 -1;43178 -1;43254 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11158 B13056.71;26144 B13056.136;27985 B13056.80;29258 B13056.108;30099 B13056.81;33189 B13056\
    .122;33702 B13056.82;34087 B13056.109;34488 B13056.83;29906 B13056.130;35731 B13056.84;37554 B\
    13056.110;37706 B13056.85;40380 B13056.123;40482 B13056.86;40643 B13056.111;40722 B13056.87;33\
    575 B13056.134;41171 B13056.135;41575 B13056.116;41682 B13056.97;42120 B13056.126;42252 B13056\
    .142;42486 B13056.117;42609 B13056.99;36386 B13056.132;42337 B13056.100;42929 B13056.118;4298\
    2 B13056.101;43068 B13056.140;43112 B13056.102;43178 B13056.119;43254 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11156 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4370689) 67108864, degreeTerms% "11156 1;11\
    157 -1;30504 -1;35071 -1;35285 -1;35518 -1;35702 -1;36192 -1;36278 -1;36488 -1;33519 -1;41\
    145 -1;41566 -1;41671 -1;42090 -1;42241 -1;42476 -1;42597 -1;33575 -1;41171 -1;41575 -1;41\
    682 -1;42120 -1;42252 -1;42486 -1;42609 -1;36386 -1;42337 -1;42929 -1;42982 -1;43068 -1;43\
    112 -1;43178 -1;43254 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11157 B13056.71;30504 B13056.133;35071 B13056.88;35285 B13056.112;35518 B13056.89;35702 B13056\
    .124;36192 B13056.90;36278 B13056.113;36488 B13056.91;33519 B13056.131;41145 B13056.92;41566 B\
    13056.114;41671 B13056.93;42090 B13056.144;42241 B13056.94;42476 B13056.115;42597 B13056.95;33\
    575 B13056.134;41171 B13056.135;41575 B13056.116;41682 B13056.97;42120 B13056.126;42252 B13056\
    .142;42486 B13056.117;42609 B13056.99;36386 B13056.132;42337 B13056.100;42929 B13056.118;4298\
    2 B13056.101;43068 B13056.140;43112 B13056.102;43178 B13056.119;43254 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11163 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2562503) 67108864, degreeTerms% "11163 1;11\
    169 -1;19274 -1;20703 -1;21200 -1;21429 -1;27975 -1;30078 -1;33683 -1;34480 -1;27981 -1;30\
    097 -1;33700 -1;34487 -1;35733 -1;37708 -1;40483 -1;40723 -1;35072 -1;35519 -1;36193 -1;36\
    489 -1;41149 -1;41672 -1;42242 -1;42598 -1;41159 -1;41681 -1;42251 -1;42608 -1;42341 -1;42\
    983 -1;43113 -1;43255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11169 B13056.71;19274 B13056.72;20703 B13056.73;21200 B13056.74;21429 B13056.75;27975 B13056.7\
    6;30078 B13056.77;33683 B13056.78;34480 B13056.79;27981 B13056.80;30097 B13056.81;33700 B13056\
    .82;34487 B13056.83;35733 B13056.84;37708 B13056.85;40483 B13056.86;40723 B13056.87;35072 B130\
    56.88;35519 B13056.89;36193 B13056.90;36489 B13056.91;41149 B13056.141;41672 B13056.93;42242 B\
    13056.94;42598 B13056.95;41159 B13056.96;41681 B13056.97;42251 B13056.142;42608 B13056.99;4234\
    1 B13056.100;42983 B13056.101;43113 B13056.102;43255 B13056.103"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11163 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1234611) 33554432, degreeTerms% "11163 1;11\
    168 -1;19755 -1;20703 -1;21296 -1;21429 -1;29247 -1;30078 -1;34081 -1;34480 -1;29256 -1;30\
    097 -1;34085 -1;34487 -1;37556 -1;37708 -1;40644 -1;40723 -1;35286 -1;35519 -1;36279 -1;36\
    489 -1;41567 -1;41672 -1;42477 -1;42598 -1;41574 -1;41681 -1;42485 -1;42608 -1;42930 -1;42\
    983 -1;43179 -1;43255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11168 B13056.71;19755 B13056.104;20703 B13056.73;21296 B13056.105;21429 B13056.75;29247 B13056\
    .106;30078 B13056.77;34081 B13056.107;34480 B13056.79;29256 B13056.108;30097 B13056.81;34085 B\
    13056.109;34487 B13056.83;37556 B13056.110;37708 B13056.85;40644 B13056.111;40723 B13056.87;35\
    286 B13056.112;35519 B13056.89;36279 B13056.113;36489 B13056.91;41567 B13056.114;41672 B13056.\
    93;42477 B13056.115;42598 B13056.95;41574 B13056.116;41681 B13056.97;42485 B13056.117;42608 B1\
    3056.99;42930 B13056.118;42983 B13056.101;43179 B13056.119;43255 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11163 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (7657) 16777216, degreeTerms% "11163 1;11167 \
    -1;20834 -1;21200 -1;21296 -1;21429 -1;33180 -1;33683 -1;34081 -1;34480 -1;33187 -1;33700 \
    -1;34085 -1;34487 -1;40381 -1;40483 -1;40644 -1;40723 -1;35703 -1;36193 -1;36279 -1;36489 \
    -1;42106 -1;42242 -1;42477 -1;42598 -1;42099 -1;42251 -1;42485 -1;42608 -1;43071 -1;43113 \
    -1;43179 -1;43255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11167 B13056.71;20834 B13056.152;21200 B13056.74;21296 B13056.105;21429 B13056.75;33180 B13056\
    .121;33683 B13056.78;34081 B13056.107;34480 B13056.79;33187 B13056.122;33700 B13056.82;34085 B\
    13056.109;34487 B13056.83;40381 B13056.123;40483 B13056.86;40644 B13056.111;40723 B13056.87;35\
    703 B13056.153;36193 B13056.90;36279 B13056.113;36489 B13056.91;42106 B13056.144;42242 B13056.\
    94;42477 B13056.115;42598 B13056.95;42099 B13056.151;42251 B13056.142;42485 B13056.117;42608 B\
    13056.99;43071 B13056.154;43113 B13056.102;43179 B13056.119;43255 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11163 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (617455) 67108864, degreeTerms% "11163 1;11166 -\
    1;26114 -1;27975 -1;29247 -1;30078 -1;33180 -1;33683 -1;34081 -1;34480 -1;29910 -1;35733 -1;37\
    556 -1;37708 -1;40381 -1;40483 -1;40644 -1;40723 -1;33526 -1;41149 -1;41567 -1;41672 -1;42106 \
    -1;42242 -1;42477 -1;42598 -1;36389 -1;42341 -1;42930 -1;42983 -1;43071 -1;43113 -1;43179 -1;4\
    3255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11166 B13056.71;26114 B13056.129;27975 B13056.76;29247 B13056.106;30078 B13056.77;33180 B13056\
    .121;33683 B13056.78;34081 B13056.107;34480 B13056.79;29910 B13056.130;35733 B13056.84;37556 B\
    13056.110;37708 B13056.85;40381 B13056.123;40483 B13056.86;40644 B13056.111;40723 B13056.87;33\
    526 B13056.131;41149 B13056.141;41567 B13056.114;41672 B13056.93;42106 B13056.144;42242 B13056\
    .94;42477 B13056.115;42598 B13056.95;36389 B13056.132;42341 B13056.100;42930 B13056.118;42983 \
    B13056.101;43071 B13056.154;43113 B13056.102;43179 B13056.119;43255 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11163 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1972207) 67108864, degreeTerms% "11163 1;11\
    165 -1;26127 -1;27981 -1;29256 -1;30097 -1;33187 -1;33700 -1;34085 -1;34487 -1;29910 -1;35\
    733 -1;37556 -1;37708 -1;40381 -1;40483 -1;40644 -1;40723 -1;33535 -1;41159 -1;41574 -1;41\
    681 -1;42099 -1;42251 -1;42485 -1;42608 -1;36389 -1;42341 -1;42930 -1;42983 -1;43071 -1;43\
    113 -1;43179 -1;43255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11165 B13056.71;26127 B13056.136;27981 B13056.80;29256 B13056.108;30097 B13056.81;33187 B13056\
    .122;33700 B13056.82;34085 B13056.109;34487 B13056.83;29910 B13056.130;35733 B13056.84;37556 B\
    13056.110;37708 B13056.85;40381 B13056.123;40483 B13056.86;40644 B13056.111;40723 B13056.87;33\
    535 B13056.134;41159 B13056.96;41574 B13056.116;41681 B13056.97;42099 B13056.151;42251 B13056.\
    142;42485 B13056.117;42608 B13056.99;36389 B13056.132;42341 B13056.100;42930 B13056.118;42983 \
    B13056.101;43071 B13056.154;43113 B13056.102;43179 B13056.119;43255 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11163 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1653213) 67108864, degreeTerms% "11163 1;1\
    1164 -1;30507 -1;35072 -1;35286 -1;35519 -1;35703 -1;36193 -1;36279 -1;36489 -1;33526 -1;4\
    1149 -1;41567 -1;41672 -1;42106 -1;42242 -1;42477 -1;42598 -1;33535 -1;41159 -1;41574 -1;4\
    1681 -1;42099 -1;42251 -1;42485 -1;42608 -1;36389 -1;42341 -1;42930 -1;42983 -1;43071 -1;4\
    3113 -1;43179 -1;43255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11164 B13056.71;30507 B13056.133;35072 B13056.88;35286 B13056.112;35519 B13056.89;35703 B13056\
    .153;36193 B13056.90;36279 B13056.113;36489 B13056.91;33526 B13056.131;41149 B13056.141;41567 \
    B13056.114;41672 B13056.93;42106 B13056.144;42242 B13056.94;42477 B13056.115;42598 B13056.95;3\
    3535 B13056.134;41159 B13056.96;41574 B13056.116;41681 B13056.97;42099 B13056.151;42251 B13056\
    .142;42485 B13056.117;42608 B13056.99;36389 B13056.132;42341 B13056.100;42930 B13056.118;4298\
    3 B13056.101;43071 B13056.154;43113 B13056.102;43179 B13056.119;43255 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11170 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (3991349) 67108864, degreeTerms% "11170 1;11175 \
    -1;19275 -1;20704 -1;21205 -1;21430 -1;27995 -2;30109 -2;33704 -2;34490 -2;35735 -1;37724 -1;4\
    0484 -1;40724 -1;35053 -1;35505 -1;36174 -1;36473 -1;41166 -2;41683 -2;42243 -2;42610 -2;4237\
    4 -1;42984 -1;43114 -1;43256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11175 B13056.71;19275 B13056.72;20704 B13056.73;21205 B13056.74;21430 B13056.75;27995 B13056.7\
    6;30109 B13056.77;33704 B13056.78;34490 B13056.79;27995 B13056.80;30109 B13056.81;33704 B13056\
    .82;34490 B13056.83;35735 B13056.84;37724 B13056.85;40484 B13056.86;40724 B13056.87;35053 B130\
    56.88;35505 B13056.89;36174 B13056.90;36473 B13056.91;41166 B13056.92;41683 B13056.93;42243 B1\
    3056.94;42610 B13056.95;41166 B13056.96;41683 B13056.97;42243 B13056.98;42610 B13056.99;42374 \
    B13056.100;42984 B13056.101;43114 B13056.102;43256 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11170 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2154239) 67108864, degreeTerms% "11170 1;1\
    1174 -1;19756 -1;20704 -1;21298 -1;21430 -1;29259 -2;30109 -2;34089 -2;34490 -2;37563 -1;3\
    7724 -1;40645 -1;40724 -1;35279 -1;35505 -1;36271 -1;36473 -1;41576 -2;41683 -2;42487 -2;4\
    2610 -2;42931 -1;42984 -1;43180 -1;43256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11174 B13056.71;19756 B13056.104;20704 B13056.73;21298 B13056.105;21430 B13056.75;29259 B13056\
    .106;30109 B13056.77;34089 B13056.107;34490 B13056.79;29259 B13056.108;30109 B13056.81;34089 B\
    13056.109;34490 B13056.83;37563 B13056.110;37724 B13056.85;40645 B13056.111;40724 B13056.87;35\
    279 B13056.112;35505 B13056.89;36271 B13056.113;36473 B13056.91;41576 B13056.114;41683 B13056.\
    93;42487 B13056.115;42610 B13056.95;41576 B13056.116;41683 B13056.97;42487 B13056.117;42610 B1\
    3056.99;42931 B13056.118;42984 B13056.101;43180 B13056.119;43256 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11170 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-923625) 67108864, degreeTerms% "11170 1;11173 \
    -1;20850 -1;21205 -1;21298 -1;21430 -1;33191 -2;33704 -2;34089 -2;34490 -2;40384 -1;40484 -1;4\
    0645 -1;40724 -1;35708 -1;36174 -1;36271 -1;36473 -1;42107 -2;42243 -2;42487 -2;42610 -2;4308\
    2 -1;43114 -1;43180 -1;43256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11173 B13056.71;20850 B13056.120;21205 B13056.74;21298 B13056.105;21430 B13056.75;33191 B13056\
    .121;33704 B13056.78;34089 B13056.107;34490 B13056.79;33191 B13056.122;33704 B13056.82;34089 B\
    13056.109;34490 B13056.83;40384 B13056.123;40484 B13056.86;40645 B13056.111;40724 B13056.87;35\
    708 B13056.124;36174 B13056.90;36271 B13056.113;36473 B13056.91;42107 B13056.125;42243 B13056.\
    94;42487 B13056.115;42610 B13056.95;42107 B13056.126;42243 B13056.98;42487 B13056.117;42610 B1\
    3056.99;43082 B13056.127;43114 B13056.102;43180 B13056.119;43256 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13168
end
end

/- ENReplay.Batches.Degree.B0206 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13184


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11170 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-481763) 33554432, degreeTerms% "11170 1;11172 -\
    1;26146 -1;27995 -1;29259 -1;30109 -1;33191 -1;33704 -1;34089 -1;34490 -1;29936 -1;35735 -1;37\
    563 -1;37724 -1;40384 -1;40484 -1;40645 -1;40724 -1;33556 -1;41166 -1;41576 -1;41683 -1;42107 \
    -1;42243 -1;42487 -1;42610 -1;36409 -1;42374 -1;42931 -1;42984 -1;43082 -1;43114 -1;43180 -1;4\
    3256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11172 B13056.128;26146 B13056.129;27995 B13056.76;29259 B13056.106;30109 B13056.77;33191 B1305\
    6.121;33704 B13056.78;34089 B13056.107;34490 B13056.79;29936 B13056.130;35735 B13056.84;37563 \
    B13056.110;37724 B13056.85;40384 B13056.123;40484 B13056.86;40645 B13056.111;40724 B13056.87;3\
    3556 B13056.131;41166 B13056.92;41576 B13056.114;41683 B13056.93;42107 B13056.125;42243 B13056\
    .94;42487 B13056.115;42610 B13056.95;36409 B13056.132;42374 B13056.100;42931 B13056.118;42984 \
    B13056.101;43082 B13056.127;43114 B13056.102;43180 B13056.119;43256 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-481763) 33554432, degreeTerms% "11170 1;11172 -\
    1;26146 -1;27995 -1;29259 -1;30109 -1;33191 -1;33704 -1;34089 -1;34490 -1;29936 -1;35735 -1;37\
    563 -1;37724 -1;40384 -1;40484 -1;40645 -1;40724 -1;33556 -1;41166 -1;41576 -1;41683 -1;42107 \
    -1;42243 -1;42487 -1;42610 -1;36409 -1;42374 -1;42931 -1;42984 -1;43082 -1;43114 -1;43180 -1;4\
    3256 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11170 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (991761) 67108864, degreeTerms% "11170 1;1117\
    1 -1;30485 -1;35053 -1;35279 -1;35505 -1;35708 -1;36174 -1;36271 -1;36473 -1;33556 -2;4116\
    6 -2;41576 -2;41683 -2;42107 -2;42243 -2;42487 -2;42610 -2;36409 -1;42374 -1;42931 -1;4298\
    4 -1;43082 -1;43114 -1;43180 -1;43256 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11171 B13056.71;30485 B13056.133;35053 B13056.88;35279 B13056.112;35505 B13056.89;35708 B13056\
    .124;36174 B13056.90;36271 B13056.113;36473 B13056.91;33556 B13056.131;41166 B13056.92;41576 B\
    13056.114;41683 B13056.93;42107 B13056.125;42243 B13056.94;42487 B13056.115;42610 B13056.95;33\
    556 B13056.134;41166 B13056.96;41576 B13056.116;41683 B13056.97;42107 B13056.126;42243 B13056.\
    98;42487 B13056.117;42610 B13056.99;36409 B13056.132;42374 B13056.100;42931 B13056.118;42984 B\
    13056.101;43082 B13056.127;43114 B13056.102;43180 B13056.119;43256 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11176 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (127965) 8388608, degreeTerms% "11176 1;1118\
    2 -1;19277 -1;20706 -1;21209 -1;21431 -1;27997 -1;30110 -1;33705 -1;34491 -1;28000 -1;3011\
    1 -1;33706 -1;34492 -1;35737 -1;37725 -1;40485 -1;40726 -1;35057 -1;35510 -1;36180 -1;3647\
    7 -1;41152 -1;41685 -1;42245 -1;42612 -1;41172 -1;41686 -1;42247 -1;42613 -1;42362 -1;4298\
    8 -1;43116 -1;43257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11182 B13056.71;19277 B13056.72;20706 B13056.73;21209 B13056.74;21431 B13056.75;27997 B13056.7\
    6;30110 B13056.77;33705 B13056.78;34491 B13056.79;28000 B13056.80;30111 B13056.81;33706 B13056\
    .82;34492 B13056.83;35737 B13056.84;37725 B13056.85;40485 B13056.86;40726 B13056.87;35057 B130\
    56.88;35510 B13056.89;36180 B13056.90;36477 B13056.91;41152 B13056.92;41685 B13056.93;42245 B1\
    3056.94;42612 B13056.95;41172 B13056.96;41686 B13056.97;42247 B13056.98;42613 B13056.99;42362 \
    B13056.100;42988 B13056.101;43116 B13056.102;43257 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11176 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5847185) 67108864, degreeTerms% "11176 1;11\
    181 -1;19733 -1;20706 -1;21281 -1;21431 -1;29210 -1;30110 -1;34033 -1;34491 -1;29220 -1;30\
    111 -1;34054 -1;34492 -1;37552 -1;37725 -1;40639 -1;40726 -1;35268 -1;35510 -1;36263 -1;36\
    477 -1;41562 -1;41685 -1;42471 -1;42612 -1;41577 -1;41686 -1;42488 -1;42613 -1;42933 -1;42\
    988 -1;43181 -1;43257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11181 B13056.71;19733 B13056.104;20706 B13056.73;21281 B13056.105;21431 B13056.75;29210 B13056\
    .106;30110 B13056.77;34033 B13056.107;34491 B13056.79;29220 B13056.108;30111 B13056.81;34054 B\
    13056.109;34492 B13056.83;37552 B13056.137;37725 B13056.85;40639 B13056.155;40726 B13056.87;35\
    268 B13056.112;35510 B13056.89;36263 B13056.113;36477 B13056.91;41562 B13056.156;41685 B13056.\
    93;42471 B13056.157;42612 B13056.95;41577 B13056.116;41686 B13056.97;42488 B13056.117;42613 B1\
    3056.99;42933 B13056.118;42988 B13056.101;43181 B13056.119;43257 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11176 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1887753) 67108864, degreeTerms% "11176 1;11\
    180 -1;20851 -1;21209 -1;21281 -1;21431 -1;33192 -1;33705 -1;34033 -1;34491 -1;33193 -1;33\
    706 -1;34054 -1;34492 -1;40385 -1;40485 -1;40639 -1;40726 -1;35711 -1;36180 -1;36263 -1;36\
    477 -1;42109 -1;42245 -1;42471 -1;42612 -1;42111 -1;42247 -1;42488 -1;42613 -1;43084 -1;43\
    116 -1;43181 -1;43257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11180 B13056.71;20851 B13056.120;21209 B13056.74;21281 B13056.105;21431 B13056.75;33192 B13056\
    .121;33705 B13056.78;34033 B13056.107;34491 B13056.79;33193 B13056.122;33706 B13056.82;34054 B\
    13056.109;34492 B13056.83;40385 B13056.123;40485 B13056.86;40639 B13056.155;40726 B13056.87;35\
    711 B13056.124;36180 B13056.90;36263 B13056.113;36477 B13056.91;42109 B13056.125;42245 B13056.\
    94;42471 B13056.157;42612 B13056.95;42111 B13056.126;42247 B13056.98;42488 B13056.117;42613 B1\
    3056.99;43084 B13056.140;43116 B13056.102;43181 B13056.119;43257 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11176 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1798605) 67108864, degreeTerms% "11176 1;11\
    179 -1;26120 -1;27997 -1;29210 -1;30110 -1;33192 -1;33705 -1;34033 -1;34491 -1;29921 -1;35\
    737 -1;37552 -1;37725 -1;40385 -1;40485 -1;40639 -1;40726 -1;33541 -1;41152 -1;41562 -1;41\
    685 -1;42109 -1;42245 -1;42471 -1;42612 -1;36405 -1;42362 -1;42933 -1;42988 -1;43084 -1;43\
    116 -1;43181 -1;43257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11179 B13056.71;26120 B13056.129;27997 B13056.76;29210 B13056.106;30110 B13056.77;33192 B13056\
    .121;33705 B13056.78;34033 B13056.107;34491 B13056.79;29921 B13056.130;35737 B13056.84;37552 B\
    13056.137;37725 B13056.85;40385 B13056.123;40485 B13056.86;40639 B13056.155;40726 B13056.87;33\
    541 B13056.131;41152 B13056.92;41562 B13056.156;41685 B13056.93;42109 B13056.125;42245 B13056.\
    94;42471 B13056.157;42612 B13056.95;36405 B13056.132;42362 B13056.100;42933 B13056.118;42988 B\
    13056.101;43084 B13056.140;43116 B13056.102;43181 B13056.119;43257 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11176 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (2680515) 67108864, degreeTerms% "11176 1;11178 -\
    1;26148 -1;28000 -1;29220 -1;30111 -1;33193 -1;33706 -1;34054 -1;34492 -1;29921 -1;35737 -1;37\
    552 -1;37725 -1;40385 -1;40485 -1;40639 -1;40726 -1;33561 -1;41172 -1;41577 -1;41686 -1;42111 \
    -1;42247 -1;42488 -1;42613 -1;36405 -1;42362 -1;42933 -1;42988 -1;43084 -1;43116 -1;43181 -1;4\
    3257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11178 B13056.71;26148 B13056.136;28000 B13056.80;29220 B13056.108;30111 B13056.81;33193 B13056\
    .122;33706 B13056.82;34054 B13056.109;34492 B13056.83;29921 B13056.130;35737 B13056.84;37552 B\
    13056.137;37725 B13056.85;40385 B13056.123;40485 B13056.86;40639 B13056.155;40726 B13056.87;33\
    561 B13056.134;41172 B13056.96;41577 B13056.116;41686 B13056.97;42111 B13056.126;42247 B13056.\
    98;42488 B13056.117;42613 B13056.99;36405 B13056.132;42362 B13056.100;42933 B13056.118;42988 B\
    13056.101;43084 B13056.140;43116 B13056.102;43181 B13056.119;43257 B13056.103"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11176 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1850669) 67108864, degreeTerms% "11176 1;11177 -\
    1;30490 -1;35057 -1;35268 -1;35510 -1;35711 -1;36180 -1;36263 -1;36477 -1;33541 -1;41152 -1;41\
    562 -1;41685 -1;42109 -1;42245 -1;42471 -1;42612 -1;33561 -1;41172 -1;41577 -1;41686 -1;42111 \
    -1;42247 -1;42488 -1;42613 -1;36405 -1;42362 -1;42933 -1;42988 -1;43084 -1;43116 -1;43181 -1;4\
    3257 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11177 B13056.71;30490 B13056.133;35057 B13056.88;35268 B13056.112;35510 B13056.89;35711 B13056\
    .124;36180 B13056.90;36263 B13056.113;36477 B13056.91;33541 B13056.131;41152 B13056.92;41562 B\
    13056.156;41685 B13056.93;42109 B13056.125;42245 B13056.94;42471 B13056.157;42612 B13056.95;33\
    561 B13056.134;41172 B13056.96;41577 B13056.116;41686 B13056.97;42111 B13056.126;42247 B13056.\
    98;42488 B13056.117;42613 B13056.99;36405 B13056.132;42362 B13056.100;42933 B13056.118;42988 B\
    13056.101;43084 B13056.140;43116 B13056.102;43181 B13056.119;43257 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11183 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (341925) 16777216, degreeTerms% "11183 1;1118\
    8 -1;19278 -1;20707 -1;21210 -1;21432 -1;28001 -2;30113 -2;33707 -2;34493 -2;35739 -1;3772\
    7 -1;40486 -1;40727 -1;35056 -1;35508 -1;36179 -1;36476 -1;41170 -2;41687 -2;42246 -2;4261\
    4 -2;42378 -1;42989 -1;43117 -1;43258 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11188 B13056.71;19278 B13056.72;20707 B13056.73;21210 B13056.74;21432 B13056.75;28001 B13056.7\
    6;30113 B13056.77;33707 B13056.78;34493 B13056.79;28001 B13056.80;30113 B13056.81;33707 B13056\
    .82;34493 B13056.83;35739 B13056.84;37727 B13056.85;40486 B13056.86;40727 B13056.87;35056 B130\
    56.88;35508 B13056.89;36179 B13056.90;36476 B13056.91;41170 B13056.92;41687 B13056.93;42246 B1\
    3056.94;42614 B13056.95;41170 B13056.96;41687 B13056.97;42246 B13056.98;42614 B13056.99;42378 \
    B13056.100;42989 B13056.101;43117 B13056.102;43258 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11183 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (296377) 33554432, degreeTerms% "11183 1;11187 -\
    1;19740 -1;20707 -1;21288 -1;21432 -1;29237 -2;30113 -2;34063 -2;34493 -2;37564 -1;37727 -1;40\
    646 -1;40727 -1;35254 -1;35508 -1;36257 -1;36476 -1;41570 -2;41687 -2;42480 -2;42614 -2;42934 \
    -1;42989 -1;43182 -1;43258 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11187 B13056.71;19740 B13056.104;20707 B13056.73;21288 B13056.138;21432 B13056.75;29237 B13056\
    .106;30113 B13056.77;34063 B13056.107;34493 B13056.79;29237 B13056.108;30113 B13056.81;34063 B\
    13056.109;34493 B13056.83;37564 B13056.110;37727 B13056.85;40646 B13056.111;40727 B13056.87;35\
    254 B13056.112;35508 B13056.89;36257 B13056.139;36476 B13056.91;41570 B13056.156;41687 B13056.\
    93;42480 B13056.157;42614 B13056.95;41570 B13056.149;41687 B13056.97;42480 B13056.150;42614 B1\
    3056.99;42934 B13056.118;42989 B13056.101;43182 B13056.119;43258 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11183 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1829893) 67108864, degreeTerms% "11183 1;1\
    1186 -1;20852 -1;21210 -1;21288 -1;21432 -1;33194 -2;33707 -2;34063 -2;34493 -2;40386 -1;4\
    0486 -1;40646 -1;40727 -1;35710 -1;36179 -1;36257 -1;36476 -1;42110 -2;42246 -2;42480 -2;4\
    2614 -2;43085 -1;43117 -1;43182 -1;43258 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11186 B13056.71;20852 B13056.120;21210 B13056.74;21288 B13056.138;21432 B13056.75;33194 B13056\
    .121;33707 B13056.78;34063 B13056.107;34493 B13056.79;33194 B13056.122;33707 B13056.82;34063 B\
    13056.109;34493 B13056.83;40386 B13056.123;40486 B13056.86;40646 B13056.111;40727 B13056.87;35\
    710 B13056.124;36179 B13056.90;36257 B13056.139;36476 B13056.91;42110 B13056.125;42246 B13056.\
    94;42480 B13056.157;42614 B13056.95;42110 B13056.126;42246 B13056.98;42480 B13056.150;42614 B1\
    3056.99;43085 B13056.127;43117 B13056.102;43182 B13056.119;43258 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11183 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (2909857) 67108864, degreeTerms% "11183 1;11\
    185 -1;26150 -1;28001 -1;29237 -1;30113 -1;33194 -1;33707 -1;34063 -1;34493 -1;29938 -1;35\
    739 -1;37564 -1;37727 -1;40386 -1;40486 -1;40646 -1;40727 -1;33557 -1;41170 -1;41570 -1;41\
    687 -1;42110 -1;42246 -1;42480 -1;42614 -1;36410 -1;42378 -1;42934 -1;42989 -1;43085 -1;43\
    117 -1;43182 -1;43258 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11185 B13056.128;26150 B13056.129;28001 B13056.76;29237 B13056.106;30113 B13056.77;33194 B1305\
    6.121;33707 B13056.78;34063 B13056.107;34493 B13056.79;29938 B13056.130;35739 B13056.84;37564 \
    B13056.110;37727 B13056.85;40386 B13056.123;40486 B13056.86;40646 B13056.111;40727 B13056.87;3\
    3557 B13056.131;41170 B13056.92;41570 B13056.156;41687 B13056.93;42110 B13056.125;42246 B13056\
    .94;42480 B13056.157;42614 B13056.95;36410 B13056.132;42378 B13056.100;42934 B13056.118;42989 \
    B13056.101;43085 B13056.127;43117 B13056.102;43182 B13056.119;43258 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (2909857) 67108864, degreeTerms% "11183 1;11\
    185 -1;26150 -1;28001 -1;29237 -1;30113 -1;33194 -1;33707 -1;34063 -1;34493 -1;29938 -1;35\
    739 -1;37564 -1;37727 -1;40386 -1;40486 -1;40646 -1;40727 -1;33557 -1;41170 -1;41570 -1;41\
    687 -1;42110 -1;42246 -1;42480 -1;42614 -1;36410 -1;42378 -1;42934 -1;42989 -1;43085 -1;43\
    117 -1;43182 -1;43258 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11183 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (266479) 67108864, degreeTerms% "11183 1;11184 -\
    1;30486 -1;35056 -1;35254 -1;35508 -1;35710 -1;36179 -1;36257 -1;36476 -1;33557 -2;41170 -2;41\
    570 -2;41687 -2;42110 -2;42246 -2;42480 -2;42614 -2;36410 -1;42378 -1;42934 -1;42989 -1;43085 \
    -1;43117 -1;43182 -1;43258 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11184 B13056.71;30486 B13056.133;35056 B13056.88;35254 B13056.112;35508 B13056.89;35710 B13056\
    .124;36179 B13056.90;36257 B13056.139;36476 B13056.91;33557 B13056.131;41170 B13056.92;41570 B\
    13056.156;41687 B13056.93;42110 B13056.125;42246 B13056.94;42480 B13056.157;42614 B13056.95;33\
    557 B13056.134;41170 B13056.96;41570 B13056.149;41687 B13056.97;42110 B13056.126;42246 B13056.\
    98;42480 B13056.150;42614 B13056.99;36410 B13056.132;42378 B13056.100;42934 B13056.118;42989 B\
    13056.101;43085 B13056.127;43117 B13056.102;43182 B13056.119;43258 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11189 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (27845) 524288, degreeTerms% "11189 1;11195 \
    -1;19279 -1;20709 -1;21207 -1;21433 -1;27998 -1;30114 -1;33708 -1;34494 -1;28002 -1;30116 \
    -1;33710 -1;34495 -1;35738 -1;37729 -1;40488 -1;40730 -1;35058 -1;35511 -1;36178 -1;36479 \
    -1;41158 -1;41690 -1;42249 -1;42618 -1;41173 -1;41691 -1;42250 -1;42619 -1;42369 -1;42990 \
    -1;43118 -1;43259 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11195 B13056.71;19279 B13056.72;20709 B13056.73;21207 B13056.74;21433 B13056.75;27998 B13056.7\
    6;30114 B13056.77;33708 B13056.78;34494 B13056.79;28002 B13056.80;30116 B13056.81;33710 B13056\
    .82;34495 B13056.83;35738 B13056.84;37729 B13056.85;40488 B13056.86;40730 B13056.87;35058 B130\
    56.88;35511 B13056.89;36178 B13056.90;36479 B13056.91;41158 B13056.92;41690 B13056.93;42249 B1\
    3056.94;42618 B13056.95;41173 B13056.96;41691 B13056.97;42250 B13056.98;42619 B13056.99;42369 \
    B13056.100;42990 B13056.101;43118 B13056.102;43259 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13200


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11189 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-9684771) 67108864, degreeTerms% "11189 1;11\
    194 -1;19757 -1;20709 -1;21297 -1;21433 -1;29260 -1;30114 -1;34090 -1;34494 -1;29262 -1;30\
    116 -1;34092 -1;34495 -1;37566 -1;37729 -1;40649 -1;40730 -1;35281 -1;35511 -1;36274 -1;36\
    479 -1;41580 -1;41690 -1;42492 -1;42618 -1;41581 -1;41691 -1;42493 -1;42619 -1;42935 -1;42\
    990 -1;43183 -1;43259 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11194 B13056.71;19757 B13056.104;20709 B13056.73;21297 B13056.138;21433 B13056.75;29260 B13056\
    .106;30114 B13056.77;34090 B13056.107;34494 B13056.79;29262 B13056.108;30116 B13056.81;34092 B\
    13056.109;34495 B13056.83;37566 B13056.110;37729 B13056.85;40649 B13056.111;40730 B13056.87;35\
    281 B13056.112;35511 B13056.89;36274 B13056.113;36479 B13056.91;41580 B13056.114;41690 B13056.\
    93;42492 B13056.115;42618 B13056.95;41581 B13056.116;41691 B13056.97;42493 B13056.117;42619 B1\
    3056.99;42935 B13056.118;42990 B13056.101;43183 B13056.119;43259 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11189 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (4750517) 67108864, degreeTerms% "11189 1;11193 -\
    1;20835 -1;21207 -1;21297 -1;21433 -1;33195 -1;33708 -1;34090 -1;34494 -1;33197 -1;33710 -1;34\
    092 -1;34495 -1;40388 -1;40488 -1;40649 -1;40730 -1;35701 -1;36178 -1;36274 -1;36479 -1;42093 \
    -1;42249 -1;42492 -1;42618 -1;42113 -1;42250 -1;42493 -1;42619 -1;43073 -1;43118 -1;43183 -1;4\
    3259 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11193 B13056.71;20835 B13056.120;21207 B13056.74;21297 B13056.138;21433 B13056.75;33195 B13056\
    .121;33708 B13056.78;34090 B13056.107;34494 B13056.79;33197 B13056.122;33710 B13056.82;34092 B\
    13056.109;34495 B13056.83;40388 B13056.123;40488 B13056.86;40649 B13056.111;40730 B13056.87;35\
    701 B13056.124;36178 B13056.90;36274 B13056.113;36479 B13056.91;42093 B13056.144;42249 B13056.\
    94;42492 B13056.115;42618 B13056.95;42113 B13056.126;42250 B13056.98;42493 B13056.117;42619 B1\
    3056.99;43073 B13056.140;43118 B13056.102;43183 B13056.119;43259 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11189 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (3992973) 67108864, degreeTerms% "11189 1;11192 -\
    1;26128 -1;27998 -1;29260 -1;30114 -1;33195 -1;33708 -1;34090 -1;34494 -1;29928 -1;35738 -1;37\
    566 -1;37729 -1;40388 -1;40488 -1;40649 -1;40730 -1;33532 -1;41158 -1;41580 -1;41690 -1;42093 \
    -1;42249 -1;42492 -1;42618 -1;36398 -1;42369 -1;42935 -1;42990 -1;43073 -1;43118 -1;43183 -1;4\
    3259 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11192 B13056.71;26128 B13056.129;27998 B13056.76;29260 B13056.106;30114 B13056.77;33195 B13056\
    .121;33708 B13056.78;34090 B13056.107;34494 B13056.79;29928 B13056.130;35738 B13056.84;37566 B\
    13056.110;37729 B13056.85;40388 B13056.123;40488 B13056.86;40649 B13056.111;40730 B13056.87;33\
    532 B13056.131;41158 B13056.92;41580 B13056.114;41690 B13056.93;42093 B13056.144;42249 B13056.\
    94;42492 B13056.115;42618 B13056.95;36398 B13056.132;42369 B13056.100;42935 B13056.118;42990 B\
    13056.101;43073 B13056.140;43118 B13056.102;43183 B13056.119;43259 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11189 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-812403) 16777216, degreeTerms% "11189 1;11191 -\
    1;26149 -1;28002 -1;29262 -1;30116 -1;33197 -1;33710 -1;34092 -1;34495 -1;29928 -1;35738 -1;37\
    566 -1;37729 -1;40388 -1;40488 -1;40649 -1;40730 -1;33560 -1;41173 -1;41581 -1;41691 -1;42113 \
    -1;42250 -1;42493 -1;42619 -1;36398 -1;42369 -1;42935 -1;42990 -1;43073 -1;43118 -1;43183 -1;4\
    3259 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11191 B13056.71;26149 B13056.136;28002 B13056.80;29262 B13056.108;30116 B13056.81;33197 B13056\
    .122;33710 B13056.82;34092 B13056.109;34495 B13056.83;29928 B13056.130;35738 B13056.84;37566 B\
    13056.110;37729 B13056.85;40388 B13056.123;40488 B13056.86;40649 B13056.111;40730 B13056.87;33\
    560 B13056.134;41173 B13056.96;41581 B13056.116;41691 B13056.97;42113 B13056.126;42250 B13056.\
    98;42493 B13056.117;42619 B13056.99;36398 B13056.132;42369 B13056.100;42935 B13056.118;42990 B\
    13056.101;43073 B13056.140;43118 B13056.102;43183 B13056.119;43259 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11189 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (737923) 16777216, degreeTerms% "11189 1;1119\
    0 -1;30489 -1;35058 -1;35281 -1;35511 -1;35701 -1;36178 -1;36274 -1;36479 -1;33532 -1;4115\
    8 -1;41580 -1;41690 -1;42093 -1;42249 -1;42492 -1;42618 -1;33560 -1;41173 -1;41581 -1;4169\
    1 -1;42113 -1;42250 -1;42493 -1;42619 -1;36398 -1;42369 -1;42935 -1;42990 -1;43073 -1;4311\
    8 -1;43183 -1;43259 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11190 B13056.71;30489 B13056.133;35058 B13056.88;35281 B13056.112;35511 B13056.89;35701 B13056\
    .124;36178 B13056.90;36274 B13056.113;36479 B13056.91;33532 B13056.131;41158 B13056.92;41580 B\
    13056.114;41690 B13056.93;42093 B13056.144;42249 B13056.94;42492 B13056.115;42618 B13056.95;33\
    560 B13056.134;41173 B13056.96;41581 B13056.116;41691 B13056.97;42113 B13056.126;42250 B13056.\
    98;42493 B13056.117;42619 B13056.99;36398 B13056.132;42369 B13056.100;42935 B13056.118;42990 B\
    13056.101;43073 B13056.140;43118 B13056.102;43183 B13056.119;43259 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11196 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-379811) 67108864, degreeTerms% "11196 1;11202 -\
    1;19284 -1;20710 -1;21225 -1;21434 -1;28010 -1;30117 -1;33712 -1;34497 -1;28025 -1;30124 -1;33\
    719 -1;34505 -1;35746 -1;37730 -1;40489 -1;40737 -1;35078 -1;35526 -1;36212 -1;36502 -1;41150 \
    -1;41700 -1;42253 -1;42629 -1;41180 -1;41707 -1;42258 -1;42637 -1;42358 -1;43009 -1;43119 -1;4\
    3260 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11202 B13056.71;19284 B13056.72;20710 B13056.73;21225 B13056.74;21434 B13056.75;28010 B13056.7\
    6;30117 B13056.77;33712 B13056.78;34497 B13056.79;28025 B13056.80;30124 B13056.81;33719 B13056\
    .82;34505 B13056.83;35746 B13056.84;37730 B13056.85;40489 B13056.86;40737 B13056.87;35078 B130\
    56.88;35526 B13056.89;36212 B13056.90;36502 B13056.91;41150 B13056.141;41700 B13056.93;42253 B\
    13056.94;42629 B13056.95;41180 B13056.135;41707 B13056.97;42258 B13056.142;42637 B13056.99;423\
    58 B13056.100;43009 B13056.101;43119 B13056.102;43260 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11196 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3511289) 67108864, degreeTerms% "11196 1;11\
    201 -1;19726 -1;20710 -1;21275 -1;21434 -1;29203 -1;30117 -1;34026 -1;34497 -1;29214 -1;30\
    124 -1;34049 -1;34505 -1;37545 -1;37730 -1;40634 -1;40737 -1;35265 -1;35526 -1;36260 -1;36\
    502 -1;41558 -1;41700 -1;42467 -1;42629 -1;41576 -1;41707 -1;42487 -1;42637 -1;42940 -1;43\
    009 -1;43184 -1;43260 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11201 B13056.71;19726 B13056.104;20710 B13056.73;21275 B13056.105;21434 B13056.75;29203 B13056\
    .106;30117 B13056.77;34026 B13056.107;34497 B13056.79;29214 B13056.108;30124 B13056.81;34049 B\
    13056.109;34505 B13056.83;37545 B13056.137;37730 B13056.85;40634 B13056.155;40737 B13056.87;35\
    265 B13056.112;35526 B13056.89;36260 B13056.113;36502 B13056.91;41558 B13056.156;41700 B13056.\
    93;42467 B13056.157;42629 B13056.95;41576 B13056.149;41707 B13056.97;42487 B13056.150;42637 B1\
    3056.99;42940 B13056.118;43009 B13056.101;43184 B13056.119;43260 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11196 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-511473) 8388608, degreeTerms% "11196 1;1120\
    0 -1;20853 -1;21225 -1;21275 -1;21434 -1;33199 -1;33712 -1;34026 -1;34497 -1;33206 -1;3371\
    9 -1;34049 -1;34505 -1;40390 -1;40489 -1;40634 -1;40737 -1;35722 -1;36212 -1;36260 -1;3650\
    2 -1;42107 -1;42253 -1;42467 -1;42629 -1;42126 -1;42258 -1;42487 -1;42637 -1;43082 -1;4311\
    9 -1;43184 -1;43260 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11200 B13056.71;20853 B13056.120;21225 B13056.74;21275 B13056.105;21434 B13056.75;33199 B13056\
    .121;33712 B13056.78;34026 B13056.107;34497 B13056.79;33206 B13056.122;33719 B13056.82;34049 B\
    13056.109;34505 B13056.83;40390 B13056.123;40489 B13056.86;40634 B13056.155;40737 B13056.87;35\
    722 B13056.124;36212 B13056.90;36260 B13056.113;36502 B13056.91;42107 B13056.144;42253 B13056.\
    94;42467 B13056.157;42629 B13056.95;42126 B13056.126;42258 B13056.142;42487 B13056.150;42637 B\
    13056.99;43082 B13056.140;43119 B13056.102;43184 B13056.119;43260 B13056.103"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11196 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-327453) 33554432, degreeTerms% "11196 1;11199 -\
    1;26116 -1;28010 -1;29203 -1;30117 -1;33199 -1;33712 -1;34026 -1;34497 -1;29915 -1;35746 -1;37\
    545 -1;37730 -1;40390 -1;40489 -1;40634 -1;40737 -1;33539 -1;41150 -1;41558 -1;41700 -1;42107 \
    -1;42253 -1;42467 -1;42629 -1;36401 -1;42358 -1;42940 -1;43009 -1;43082 -1;43119 -1;43184 -1;4\
    3260 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11199 B13056.71;26116 B13056.129;28010 B13056.76;29203 B13056.106;30117 B13056.77;33199 B13056\
    .121;33712 B13056.78;34026 B13056.107;34497 B13056.79;29915 B13056.130;35746 B13056.84;37545 B\
    13056.137;37730 B13056.85;40390 B13056.123;40489 B13056.86;40634 B13056.155;40737 B13056.87;33\
    539 B13056.131;41150 B13056.141;41558 B13056.156;41700 B13056.93;42107 B13056.144;42253 B13056\
    .94;42467 B13056.157;42629 B13056.95;36401 B13056.132;42358 B13056.100;42940 B13056.118;43009 \
    B13056.101;43082 B13056.140;43119 B13056.102;43184 B13056.119;43260 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11196 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-295011) 67108864, degreeTerms% "11196 1;11198 -\
    1;26155 -1;28025 -1;29214 -1;30124 -1;33206 -1;33719 -1;34049 -1;34505 -1;29915 -1;35746 -1;37\
    545 -1;37730 -1;40390 -1;40489 -1;40634 -1;40737 -1;33581 -1;41180 -1;41576 -1;41707 -1;42126 \
    -1;42258 -1;42487 -1;42637 -1;36401 -1;42358 -1;42940 -1;43009 -1;43082 -1;43119 -1;43184 -1;4\
    3260 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11198 B13056.71;26155 B13056.136;28025 B13056.80;29214 B13056.108;30124 B13056.81;33206 B13056\
    .122;33719 B13056.82;34049 B13056.109;34505 B13056.83;29915 B13056.130;35746 B13056.84;37545 B\
    13056.137;37730 B13056.85;40390 B13056.123;40489 B13056.86;40634 B13056.155;40737 B13056.87;33\
    581 B13056.134;41180 B13056.135;41576 B13056.149;41707 B13056.97;42126 B13056.126;42258 B13056\
    .142;42487 B13056.150;42637 B13056.99;36401 B13056.132;42358 B13056.100;42940 B13056.118;4300\
    9 B13056.101;43082 B13056.140;43119 B13056.102;43184 B13056.119;43260 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11196 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-211829) 16777216, degreeTerms% "11196 1;11\
    197 -1;30515 -1;35078 -1;35265 -1;35526 -1;35722 -1;36212 -1;36260 -1;36502 -1;33539 -1;41\
    150 -1;41558 -1;41700 -1;42107 -1;42253 -1;42467 -1;42629 -1;33581 -1;41180 -1;41576 -1;41\
    707 -1;42126 -1;42258 -1;42487 -1;42637 -1;36401 -1;42358 -1;42940 -1;43009 -1;43082 -1;43\
    119 -1;43184 -1;43260 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11197 B13056.71;30515 B13056.133;35078 B13056.88;35265 B13056.112;35526 B13056.89;35722 B13056\
    .124;36212 B13056.90;36260 B13056.113;36502 B13056.91;33539 B13056.131;41150 B13056.141;41558 \
    B13056.156;41700 B13056.93;42107 B13056.144;42253 B13056.94;42467 B13056.157;42629 B13056.95;3\
    3581 B13056.134;41180 B13056.135;41576 B13056.149;41707 B13056.97;42126 B13056.126;42258 B1305\
    6.142;42487 B13056.150;42637 B13056.99;36401 B13056.132;42358 B13056.100;42940 B13056.118;4300\
    9 B13056.101;43082 B13056.140;43119 B13056.102;43184 B13056.119;43260 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11203 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1618139) 16777216, degreeTerms% "11203 1;1\
    1208 -1;19285 -1;20711 -1;21226 -1;21435 -1;28013 -2;30118 -2;33713 -2;34499 -2;35748 -1;3\
    7731 -1;40490 -1;40738 -1;35079 -1;35527 -1;36213 -1;36503 -1;41154 -2;41701 -2;42254 -2;4\
    2630 -2;42360 -1;43010 -1;43120 -1;43261 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11208 B13056.71;19285 B13056.72;20711 B13056.73;21226 B13056.74;21435 B13056.75;28013 B13056.7\
    6;30118 B13056.77;33713 B13056.78;34499 B13056.79;28013 B13056.80;30118 B13056.81;33713 B13056\
    .82;34499 B13056.83;35748 B13056.84;37731 B13056.85;40490 B13056.86;40738 B13056.87;35079 B130\
    56.88;35527 B13056.89;36213 B13056.90;36503 B13056.91;41154 B13056.141;41701 B13056.93;42254 B\
    13056.143;42630 B13056.95;41154 B13056.135;41701 B13056.97;42254 B13056.142;42630 B13056.99;42\
    360 B13056.100;43010 B13056.101;43120 B13056.102;43261 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11203 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1636069) 33554432, degreeTerms% "11203 1;1\
    1207 -1;19727 -1;20711 -1;21276 -1;21435 -1;29204 -2;30118 -2;34028 -2;34499 -2;37546 -1;3\
    7731 -1;40635 -1;40738 -1;35266 -1;35527 -1;36261 -1;36503 -1;41560 -2;41701 -2;42469 -2;4\
    2630 -2;42941 -1;43010 -1;43185 -1;43261 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11207 B13056.71;19727 B13056.104;20711 B13056.73;21276 B13056.105;21435 B13056.75;29204 B13056\
    .106;30118 B13056.77;34028 B13056.107;34499 B13056.79;29204 B13056.108;30118 B13056.81;34028 B\
    13056.109;34499 B13056.83;37546 B13056.137;37731 B13056.85;40635 B13056.155;40738 B13056.87;35\
    266 B13056.112;35527 B13056.89;36261 B13056.113;36503 B13056.91;41560 B13056.156;41701 B13056.\
    93;42469 B13056.157;42630 B13056.95;41560 B13056.149;41701 B13056.97;42469 B13056.150;42630 B1\
    3056.99;42941 B13056.118;43010 B13056.101;43185 B13056.119;43261 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11203 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (224859) 67108864, degreeTerms% "11203 1;11206 -\
    1;20854 -1;21226 -1;21276 -1;21435 -1;33200 -2;33713 -2;34028 -2;34499 -2;40391 -1;40490 -1;40\
    635 -1;40738 -1;35723 -1;36213 -1;36261 -1;36503 -1;42115 -2;42254 -2;42469 -2;42630 -2;43083 \
    -1;43120 -1;43185 -1;43261 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11206 B13056.71;20854 B13056.120;21226 B13056.74;21276 B13056.105;21435 B13056.75;33200 B13056\
    .121;33713 B13056.78;34028 B13056.107;34499 B13056.79;33200 B13056.122;33713 B13056.82;34028 B\
    13056.109;34499 B13056.83;40391 B13056.123;40490 B13056.86;40635 B13056.155;40738 B13056.87;35\
    723 B13056.124;36213 B13056.90;36261 B13056.113;36503 B13056.91;42115 B13056.144;42254 B13056.\
    143;42469 B13056.157;42630 B13056.95;42115 B13056.151;42254 B13056.142;42469 B13056.150;42630 \
    B13056.99;43083 B13056.140;43120 B13056.102;43185 B13056.119;43261 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11203 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (477213) 67108864, degreeTerms% "11203 1;11205 -\
    1;26122 -1;28013 -1;29204 -1;30118 -1;33200 -1;33713 -1;34028 -1;34499 -1;29918 -1;35748 -1;37\
    546 -1;37731 -1;40391 -1;40490 -1;40635 -1;40738 -1;33546 -1;41154 -1;41560 -1;41701 -1;42115 \
    -1;42254 -1;42469 -1;42630 -1;36403 -1;42360 -1;42941 -1;43010 -1;43083 -1;43120 -1;43185 -1;4\
    3261 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11205 B13056.128;26122 B13056.129;28013 B13056.76;29204 B13056.106;30118 B13056.77;33200 B1305\
    6.121;33713 B13056.78;34028 B13056.107;34499 B13056.79;29918 B13056.130;35748 B13056.84;37546 \
    B13056.137;37731 B13056.85;40391 B13056.123;40490 B13056.86;40635 B13056.155;40738 B13056.87;3\
    3546 B13056.131;41154 B13056.141;41560 B13056.156;41701 B13056.93;42115 B13056.144;42254 B1305\
    6.143;42469 B13056.157;42630 B13056.95;36403 B13056.132;42360 B13056.100;42941 B13056.118;4301\
    0 B13056.101;43083 B13056.140;43120 B13056.102;43185 B13056.119;43261 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (477213) 67108864, degreeTerms% "11203 1;11205 -\
    1;26122 -1;28013 -1;29204 -1;30118 -1;33200 -1;33713 -1;34028 -1;34499 -1;29918 -1;35748 -1;37\
    546 -1;37731 -1;40391 -1;40490 -1;40635 -1;40738 -1;33546 -1;41154 -1;41560 -1;41701 -1;42115 \
    -1;42254 -1;42469 -1;42630 -1;36403 -1;42360 -1;42941 -1;43010 -1;43083 -1;43120 -1;43185 -1;4\
    3261 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13216


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11203 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5541) 67108864, degreeTerms% "11203 1;1120\
    4 -1;30516 -1;35079 -1;35266 -1;35527 -1;35723 -1;36213 -1;36261 -1;36503 -1;33546 -2;4115\
    4 -2;41560 -2;41701 -2;42115 -2;42254 -2;42469 -2;42630 -2;36403 -1;42360 -1;42941 -1;4301\
    0 -1;43083 -1;43120 -1;43185 -1;43261 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11204 B13056.71;30516 B13056.133;35079 B13056.88;35266 B13056.112;35527 B13056.89;35723 B13056\
    .124;36213 B13056.90;36261 B13056.113;36503 B13056.91;33546 B13056.131;41154 B13056.141;41560 \
    B13056.156;41701 B13056.93;42115 B13056.144;42254 B13056.143;42469 B13056.157;42630 B13056.95;\
    33546 B13056.134;41154 B13056.135;41560 B13056.149;41701 B13056.97;42115 B13056.151;42254 B130\
    56.142;42469 B13056.150;42630 B13056.99;36403 B13056.132;42360 B13056.100;42941 B13056.118;430\
    10 B13056.101;43083 B13056.140;43120 B13056.102;43185 B13056.119;43261 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11209 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1890977) 33554432, degreeTerms% "11209 1;11\
    215 -1;19286 -1;20712 -1;21227 -1;21436 -1;28014 -1;30120 -1;33714 -1;34500 -1;28026 -1;30\
    126 -1;33720 -1;34506 -1;35750 -1;37733 -1;40491 -1;40739 -1;35075 -1;35523 -1;36210 -1;36\
    498 -1;41154 -1;41702 -1;42254 -1;42631 -1;41182 -1;41708 -1;42259 -1;42638 -1;42366 -1;43\
    011 -1;43121 -1;43262 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11215 B13056.71;19286 B13056.72;20712 B13056.73;21227 B13056.74;21436 B13056.75;28014 B13056.7\
    6;30120 B13056.77;33714 B13056.78;34500 B13056.79;28026 B13056.80;30126 B13056.81;33720 B13056\
    .82;34506 B13056.83;35750 B13056.84;37733 B13056.85;40491 B13056.86;40739 B13056.87;35075 B130\
    56.88;35523 B13056.89;36210 B13056.90;36498 B13056.91;41154 B13056.92;41702 B13056.93;42254 B1\
    3056.94;42631 B13056.95;41182 B13056.135;41708 B13056.97;42259 B13056.98;42638 B13056.99;4236\
    6 B13056.100;43011 B13056.101;43121 B13056.102;43262 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11209 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-413789) 67108864, degreeTerms% "11209 1;11214 -\
    1;19728 -1;20712 -1;21277 -1;21436 -1;29206 -1;30120 -1;34029 -1;34500 -1;29216 -1;30126 -1;34\
    050 -1;34506 -1;37548 -1;37733 -1;40636 -1;40739 -1;35252 -1;35523 -1;36253 -1;36498 -1;41559 \
    -1;41702 -1;42468 -1;42631 -1;41569 -1;41708 -1;42479 -1;42638 -1;42942 -1;43011 -1;43186 -1;4\
    3262 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11214 B13056.71;19728 B13056.104;20712 B13056.73;21277 B13056.138;21436 B13056.75;29206 B13056\
    .106;30120 B13056.77;34029 B13056.107;34500 B13056.79;29216 B13056.108;30126 B13056.81;34050 B\
    13056.109;34506 B13056.83;37548 B13056.137;37733 B13056.85;40636 B13056.155;40739 B13056.87;35\
    252 B13056.112;35523 B13056.89;36253 B13056.139;36498 B13056.91;41559 B13056.156;41702 B13056.\
    93;42468 B13056.157;42631 B13056.95;41569 B13056.149;41708 B13056.97;42479 B13056.150;42638 B1\
    3056.99;42942 B13056.118;43011 B13056.101;43186 B13056.119;43262 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11209 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-236753) 8388608, degreeTerms% "11209 1;1121\
    3 -1;20855 -1;21227 -1;21277 -1;21436 -1;33201 -1;33714 -1;34029 -1;34500 -1;33207 -1;3372\
    0 -1;34050 -1;34506 -1;40392 -1;40491 -1;40636 -1;40739 -1;35720 -1;36210 -1;36253 -1;3649\
    8 -1;42110 -1;42254 -1;42468 -1;42631 -1;42124 -1;42259 -1;42479 -1;42638 -1;43085 -1;4312\
    1 -1;43186 -1;43262 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11213 B13056.71;20855 B13056.120;21227 B13056.74;21277 B13056.138;21436 B13056.75;33201 B13056\
    .121;33714 B13056.78;34029 B13056.107;34500 B13056.79;33207 B13056.122;33720 B13056.82;34050 B\
    13056.109;34506 B13056.83;40392 B13056.123;40491 B13056.86;40636 B13056.155;40739 B13056.87;35\
    720 B13056.124;36210 B13056.90;36253 B13056.139;36498 B13056.91;42110 B13056.144;42254 B13056.\
    94;42468 B13056.157;42631 B13056.95;42124 B13056.126;42259 B13056.98;42479 B13056.150;42638 B1\
    3056.99;43085 B13056.140;43121 B13056.102;43186 B13056.119;43262 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11209 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (150903) 33554432, degreeTerms% "11209 1;1121\
    2 -1;26124 -1;28014 -1;29206 -1;30120 -1;33201 -1;33714 -1;34029 -1;34500 -1;29923 -1;3575\
    0 -1;37548 -1;37733 -1;40392 -1;40491 -1;40636 -1;40739 -1;33542 -1;41154 -1;41559 -1;4170\
    2 -1;42110 -1;42254 -1;42468 -1;42631 -1;36406 -1;42366 -1;42942 -1;43011 -1;43085 -1;4312\
    1 -1;43186 -1;43262 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11212 B13056.71;26124 B13056.129;28014 B13056.76;29206 B13056.106;30120 B13056.77;33201 B13056\
    .121;33714 B13056.78;34029 B13056.107;34500 B13056.79;29923 B13056.130;35750 B13056.84;37548 B\
    13056.137;37733 B13056.85;40392 B13056.123;40491 B13056.86;40636 B13056.155;40739 B13056.87;33\
    542 B13056.131;41154 B13056.92;41559 B13056.156;41702 B13056.93;42110 B13056.144;42254 B13056.\
    94;42468 B13056.157;42631 B13056.95;36406 B13056.132;42366 B13056.100;42942 B13056.118;43011 B\
    13056.101;43085 B13056.140;43121 B13056.102;43186 B13056.119;43262 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11209 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-37361) 33554432, degreeTerms% "11209 1;1121\
    1 -1;26157 -1;28026 -1;29216 -1;30126 -1;33207 -1;33720 -1;34050 -1;34506 -1;29923 -1;3575\
    0 -1;37548 -1;37733 -1;40392 -1;40491 -1;40636 -1;40739 -1;33567 -1;41182 -1;41569 -1;4170\
    8 -1;42124 -1;42259 -1;42479 -1;42638 -1;36406 -1;42366 -1;42942 -1;43011 -1;43085 -1;4312\
    1 -1;43186 -1;43262 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11211 B13056.71;26157 B13056.136;28026 B13056.80;29216 B13056.108;30126 B13056.81;33207 B13056\
    .122;33720 B13056.82;34050 B13056.109;34506 B13056.83;29923 B13056.130;35750 B13056.84;37548 B\
    13056.137;37733 B13056.85;40392 B13056.123;40491 B13056.86;40636 B13056.155;40739 B13056.87;33\
    567 B13056.134;41182 B13056.135;41569 B13056.149;41708 B13056.97;42124 B13056.126;42259 B13056\
    .98;42479 B13056.150;42638 B13056.99;36406 B13056.132;42366 B13056.100;42942 B13056.118;43011 \
    B13056.101;43085 B13056.140;43121 B13056.102;43186 B13056.119;43262 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11209 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-128519) 67108864, degreeTerms% "11209 1;11210 -\
    1;30496 -1;35075 -1;35252 -1;35523 -1;35720 -1;36210 -1;36253 -1;36498 -1;33542 -1;41154 -1;41\
    559 -1;41702 -1;42110 -1;42254 -1;42468 -1;42631 -1;33567 -1;41182 -1;41569 -1;41708 -1;42124 \
    -1;42259 -1;42479 -1;42638 -1;36406 -1;42366 -1;42942 -1;43011 -1;43085 -1;43121 -1;43186 -1;4\
    3262 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11210 B13056.71;30496 B13056.133;35075 B13056.88;35252 B13056.112;35523 B13056.89;35720 B13056\
    .124;36210 B13056.90;36253 B13056.139;36498 B13056.91;33542 B13056.131;41154 B13056.92;41559 B\
    13056.156;41702 B13056.93;42110 B13056.144;42254 B13056.94;42468 B13056.157;42631 B13056.95;33\
    567 B13056.134;41182 B13056.135;41569 B13056.149;41708 B13056.97;42124 B13056.126;42259 B13056\
    .98;42479 B13056.150;42638 B13056.99;36406 B13056.132;42366 B13056.100;42942 B13056.118;43011 \
    B13056.101;43085 B13056.140;43121 B13056.102;43186 B13056.119;43262 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11216 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2555601) 67108864, degreeTerms% "11216 1;11\
    222 -1;19287 -1;20713 -1;21219 -1;21437 -1;28011 -1;30121 -1;33715 -1;34501 -1;28027 -1;30\
    129 -1;33723 -1;34508 -1;35747 -1;37735 -1;40493 -1;40743 -1;35080 -1;35528 -1;36206 -1;36\
    505 -1;41151 -1;41705 -1;42256 -1;42635 -1;41181 -1;41712 -1;42264 -1;42643 -1;42359 -1;43\
    012 -1;43122 -1;43263 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11222 B13056.71;19287 B13056.72;20713 B13056.73;21219 B13056.74;21437 B13056.75;28011 B13056.7\
    6;30121 B13056.77;33715 B13056.78;34501 B13056.79;28027 B13056.80;30129 B13056.81;33723 B13056\
    .82;34508 B13056.83;35747 B13056.84;37735 B13056.85;40493 B13056.86;40743 B13056.87;35080 B130\
    56.88;35528 B13056.89;36206 B13056.90;36505 B13056.91;41151 B13056.92;41705 B13056.93;42256 B1\
    3056.94;42635 B13056.95;41181 B13056.135;41712 B13056.97;42264 B13056.142;42643 B13056.99;4235\
    9 B13056.100;43012 B13056.101;43122 B13056.102;43263 B13056.103"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11216 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-134883) 33554432, degreeTerms% "11216 1;11221 -\
    1;19734 -1;20713 -1;21279 -1;21437 -1;29211 -1;30121 -1;34034 -1;34501 -1;29223 -1;30129 -1;34\
    057 -1;34508 -1;37553 -1;37735 -1;40641 -1;40743 -1;35271 -1;35528 -1;36264 -1;36505 -1;41564 \
    -1;41705 -1;42474 -1;42635 -1;41579 -1;41712 -1;42491 -1;42643 -1;42946 -1;43012 -1;43187 -1;4\
    3263 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11221 B13056.71;19734 B13056.104;20713 B13056.73;21279 B13056.138;21437 B13056.75;29211 B13056\
    .106;30121 B13056.77;34034 B13056.107;34501 B13056.79;29223 B13056.108;30129 B13056.81;34057 B\
    13056.109;34508 B13056.83;37553 B13056.137;37735 B13056.85;40641 B13056.155;40743 B13056.87;35\
    271 B13056.112;35528 B13056.89;36264 B13056.139;36505 B13056.91;41564 B13056.156;41705 B13056.\
    93;42474 B13056.157;42635 B13056.95;41579 B13056.149;41712 B13056.97;42491 B13056.150;42643 B1\
    3056.99;42946 B13056.118;43012 B13056.101;43187 B13056.119;43263 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11216 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-805259) 33554432, degreeTerms% "11216 1;11220 -\
    1;20836 -1;21219 -1;21279 -1;21437 -1;33202 -1;33715 -1;34034 -1;34501 -1;33210 -1;33723 -1;34\
    057 -1;34508 -1;40394 -1;40493 -1;40641 -1;40743 -1;35705 -1;36206 -1;36264 -1;36505 -1;42091 \
    -1;42256 -1;42474 -1;42635 -1;42128 -1;42264 -1;42491 -1;42643 -1;43069 -1;43122 -1;43187 -1;4\
    3263 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11220 B13056.71;20836 B13056.120;21219 B13056.74;21279 B13056.138;21437 B13056.75;33202 B13056\
    .121;33715 B13056.78;34034 B13056.107;34501 B13056.79;33210 B13056.122;33723 B13056.82;34057 B\
    13056.109;34508 B13056.83;40394 B13056.123;40493 B13056.86;40641 B13056.155;40743 B13056.87;35\
    705 B13056.124;36206 B13056.90;36264 B13056.139;36505 B13056.91;42091 B13056.144;42256 B13056.\
    94;42474 B13056.157;42635 B13056.95;42128 B13056.126;42264 B13056.142;42491 B13056.150;42643 B\
    13056.99;43069 B13056.140;43122 B13056.102;43187 B13056.119;43263 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11216 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-36113) 16777216, degreeTerms% "11216 1;11219 -\
    1;26117 -1;28011 -1;29211 -1;30121 -1;33202 -1;33715 -1;34034 -1;34501 -1;29916 -1;35747 -1;37\
    553 -1;37735 -1;40394 -1;40493 -1;40641 -1;40743 -1;33530 -1;41151 -1;41564 -1;41705 -1;42091 \
    -1;42256 -1;42474 -1;42635 -1;36395 -1;42359 -1;42946 -1;43012 -1;43069 -1;43122 -1;43187 -1;4\
    3263 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11219 B13056.71;26117 B13056.129;28011 B13056.76;29211 B13056.106;30121 B13056.77;33202 B13056\
    .121;33715 B13056.78;34034 B13056.107;34501 B13056.79;29916 B13056.130;35747 B13056.84;37553 B\
    13056.137;37735 B13056.85;40394 B13056.123;40493 B13056.86;40641 B13056.155;40743 B13056.87;33\
    530 B13056.131;41151 B13056.92;41564 B13056.156;41705 B13056.93;42091 B13056.144;42256 B13056.\
    94;42474 B13056.157;42635 B13056.95;36395 B13056.132;42359 B13056.100;42946 B13056.118;43012 B\
    13056.101;43069 B13056.140;43122 B13056.102;43187 B13056.119;43263 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11216 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (181051) 33554432, degreeTerms% "11216 1;11218 -\
    1;26156 -1;28027 -1;29223 -1;30129 -1;33210 -1;33723 -1;34057 -1;34508 -1;29916 -1;35747 -1;37\
    553 -1;37735 -1;40394 -1;40493 -1;40641 -1;40743 -1;33579 -1;41181 -1;41579 -1;41712 -1;42128 \
    -1;42264 -1;42491 -1;42643 -1;36395 -1;42359 -1;42946 -1;43012 -1;43069 -1;43122 -1;43187 -1;4\
    3263 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11218 B13056.71;26156 B13056.136;28027 B13056.80;29223 B13056.108;30129 B13056.81;33210 B13056\
    .122;33723 B13056.82;34057 B13056.109;34508 B13056.83;29916 B13056.130;35747 B13056.84;37553 B\
    13056.137;37735 B13056.85;40394 B13056.123;40493 B13056.86;40641 B13056.155;40743 B13056.87;33\
    579 B13056.134;41181 B13056.135;41579 B13056.149;41712 B13056.97;42128 B13056.126;42264 B13056\
    .142;42491 B13056.150;42643 B13056.99;36395 B13056.132;42359 B13056.100;42946 B13056.118;4301\
    2 B13056.101;43069 B13056.140;43122 B13056.102;43187 B13056.119;43263 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11216 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2050505) 33554432, degreeTerms% "11216 1;1\
    1217 -1;30511 -1;35080 -1;35271 -1;35528 -1;35705 -1;36206 -1;36264 -1;36505 -1;33530 -1;4\
    1151 -1;41564 -1;41705 -1;42091 -1;42256 -1;42474 -1;42635 -1;33579 -1;41181 -1;41579 -1;4\
    1712 -1;42128 -1;42264 -1;42491 -1;42643 -1;36395 -1;42359 -1;42946 -1;43012 -1;43069 -1;4\
    3122 -1;43187 -1;43263 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11217 B13056.71;30511 B13056.133;35080 B13056.88;35271 B13056.112;35528 B13056.89;35705 B13056\
    .124;36206 B13056.90;36264 B13056.139;36505 B13056.91;33530 B13056.131;41151 B13056.92;41564 B\
    13056.156;41705 B13056.93;42091 B13056.144;42256 B13056.94;42474 B13056.157;42635 B13056.95;33\
    579 B13056.134;41181 B13056.135;41579 B13056.149;41712 B13056.97;42128 B13056.126;42264 B13056\
    .142;42491 B13056.150;42643 B13056.99;36395 B13056.132;42359 B13056.100;42946 B13056.118;4301\
    2 B13056.101;43069 B13056.140;43122 B13056.102;43187 B13056.119;43263 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11223 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2569837) 33554432, degreeTerms% "11223 1;1\
    1229 -1;19288 -1;20714 -1;21220 -1;21438 -1;28015 -1;30123 -1;33717 -1;34503 -1;28018 -1;3\
    0127 -1;33721 -1;34507 -1;35749 -1;37737 -1;40494 -1;40744 -1;35081 -1;35529 -1;36207 -1;3\
    6506 -1;41155 -1;41706 -1;42257 -1;42636 -1;41164 -1;41711 -1;42263 -1;42642 -1;42361 -1;4\
    3013 -1;43123 -1;43264 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11229 B13056.71;19288 B13056.72;20714 B13056.73;21220 B13056.158;21438 B13056.75;28015 B13056.\
    76;30123 B13056.77;33717 B13056.78;34503 B13056.79;28018 B13056.80;30127 B13056.81;33721 B1305\
    6.82;34507 B13056.83;35749 B13056.84;37737 B13056.85;40494 B13056.86;40744 B13056.87;35081 B13\
    056.88;35529 B13056.89;36207 B13056.159;36506 B13056.91;41155 B13056.141;41706 B13056.93;4225\
    7 B13056.94;42636 B13056.95;41164 B13056.96;41711 B13056.97;42263 B13056.142;42642 B13056.99;4\
    2361 B13056.100;43013 B13056.101;43123 B13056.102;43264 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11223 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-5770809) 67108864, degreeTerms% "11223 1;1\
    1228 -1;19735 -1;20714 -1;21280 -1;21438 -1;29213 -1;30123 -1;34036 -1;34503 -1;29221 -1;3\
    0127 -1;34055 -1;34507 -1;37555 -1;37737 -1;40642 -1;40744 -1;35272 -1;35529 -1;36265 -1;3\
    6506 -1;41565 -1;41706 -1;42475 -1;42636 -1;41578 -1;41711 -1;42490 -1;42642 -1;42947 -1;4\
    3013 -1;43188 -1;43264 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11228 B13056.71;19735 B13056.104;20714 B13056.73;21280 B13056.138;21438 B13056.75;29213 B13056\
    .106;30123 B13056.77;34036 B13056.107;34503 B13056.79;29221 B13056.108;30127 B13056.81;34055 B\
    13056.109;34507 B13056.83;37555 B13056.137;37737 B13056.85;40642 B13056.155;40744 B13056.87;35\
    272 B13056.112;35529 B13056.89;36265 B13056.139;36506 B13056.91;41565 B13056.156;41706 B13056.\
    93;42475 B13056.157;42636 B13056.95;41578 B13056.149;41711 B13056.97;42490 B13056.150;42642 B1\
    3056.99;42947 B13056.118;43013 B13056.101;43188 B13056.119;43264 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11223 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-181295) 33554432, degreeTerms% "11223 1;11\
    227 -1;20837 -1;21220 -1;21280 -1;21438 -1;33204 -1;33717 -1;34036 -1;34503 -1;33208 -1;33\
    721 -1;34055 -1;34507 -1;40395 -1;40494 -1;40642 -1;40744 -1;35706 -1;36207 -1;36265 -1;36\
    506 -1;42112 -1;42257 -1;42475 -1;42636 -1;42100 -1;42263 -1;42490 -1;42642 -1;43072 -1;43\
    123 -1;43188 -1;43264 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11227 B13056.71;20837 B13056.152;21220 B13056.158;21280 B13056.138;21438 B13056.75;33204 B1305\
    6.121;33717 B13056.78;34036 B13056.107;34503 B13056.79;33208 B13056.122;33721 B13056.82;34055 \
    B13056.109;34507 B13056.83;40395 B13056.123;40494 B13056.86;40642 B13056.155;40744 B13056.87;3\
    5706 B13056.153;36207 B13056.159;36265 B13056.139;36506 B13056.91;42112 B13056.144;42257 B1305\
    6.94;42475 B13056.157;42636 B13056.95;42100 B13056.151;42263 B13056.142;42490 B13056.150;4264\
    2 B13056.99;43072 B13056.154;43123 B13056.102;43188 B13056.119;43264 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13232


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11223 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (971387) 67108864, degreeTerms% "11223 1;1122\
    6 -1;26123 -1;28015 -1;29213 -1;30123 -1;33204 -1;33717 -1;34036 -1;34503 -1;29919 -1;3574\
    9 -1;37555 -1;37737 -1;40395 -1;40494 -1;40642 -1;40744 -1;33545 -1;41155 -1;41565 -1;4170\
    6 -1;42112 -1;42257 -1;42475 -1;42636 -1;36397 -1;42361 -1;42947 -1;43013 -1;43072 -1;4312\
    3 -1;43188 -1;43264 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11226 B13056.71;26123 B13056.129;28015 B13056.76;29213 B13056.106;30123 B13056.77;33204 B13056\
    .121;33717 B13056.78;34036 B13056.107;34503 B13056.79;29919 B13056.130;35749 B13056.84;37555 B\
    13056.137;37737 B13056.85;40395 B13056.123;40494 B13056.86;40642 B13056.155;40744 B13056.87;33\
    545 B13056.131;41155 B13056.141;41565 B13056.156;41706 B13056.93;42112 B13056.144;42257 B13056\
    .94;42475 B13056.157;42636 B13056.95;36397 B13056.160;42361 B13056.100;42947 B13056.118;43013 \
    B13056.101;43072 B13056.154;43123 B13056.102;43188 B13056.119;43264 B13056.103"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11223 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (60983) 33554432, degreeTerms% "11223 1;1122\
    5 -1;26130 -1;28018 -1;29221 -1;30127 -1;33208 -1;33721 -1;34055 -1;34507 -1;29919 -1;3574\
    9 -1;37555 -1;37737 -1;40395 -1;40494 -1;40642 -1;40744 -1;33537 -1;41164 -1;41578 -1;4171\
    1 -1;42100 -1;42263 -1;42490 -1;42642 -1;36397 -1;42361 -1;42947 -1;43013 -1;43072 -1;4312\
    3 -1;43188 -1;43264 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11225 B13056.71;26130 B13056.136;28018 B13056.80;29221 B13056.108;30127 B13056.81;33208 B13056\
    .122;33721 B13056.82;34055 B13056.109;34507 B13056.83;29919 B13056.130;35749 B13056.84;37555 B\
    13056.137;37737 B13056.85;40395 B13056.123;40494 B13056.86;40642 B13056.155;40744 B13056.87;33\
    537 B13056.134;41164 B13056.96;41578 B13056.149;41711 B13056.97;42100 B13056.151;42263 B13056.\
    142;42490 B13056.150;42642 B13056.99;36397 B13056.160;42361 B13056.100;42947 B13056.118;43013 \
    B13056.101;43072 B13056.154;43123 B13056.102;43188 B13056.119;43264 B13056.103"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11223 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1434093) 67108864, degreeTerms% "11223 1;11224 -\
    1;30513 -1;35081 -1;35272 -1;35529 -1;35706 -1;36207 -1;36265 -1;36506 -1;33545 -1;41155 -1;41\
    565 -1;41706 -1;42112 -1;42257 -1;42475 -1;42636 -1;33537 -1;41164 -1;41578 -1;41711 -1;42100 \
    -1;42263 -1;42490 -1;42642 -1;36397 -1;42361 -1;42947 -1;43013 -1;43072 -1;43123 -1;43188 -1;4\
    3264 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11224 B13056.71;30513 B13056.161;35081 B13056.88;35272 B13056.112;35529 B13056.89;35706 B\
      13056.153;36207 B13056.159;36265 B13056.139;36506 B13056.91;33545 B13056.131;41155 B1305\
      6.141;41565 B13056.156;41706 B13056.93;42112 B13056.144;42257 B13056.94;42475 B13056.157\
      \x3b42636 B13056.95;33537 B13056.134;41164 B13056.96;41578 B13056.149;41711 B13056.97;42\
      100 B13056.151;42263 B13056.142;42490 B13056.150;42642 B13056.99;36397 B13056.160;42361 \
      B13056.100;42947 B13056.118;43013 B13056.101;43072 B13056.154;43123 B13056.102;43188 B13\
      056.119;43264 B13056.103"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11230 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2989929) 67108864, degreeTerms% "11230 1;11235 \
    -1;19289 -1;20715 -1;21228 -1;21439 -1;28028 -2;30135 -2;33725 -2;34510 -2;35756 -1;37742 -1;4\
    0495 -1;40745 -1;35074 -1;35521 -1;36209 -1;36497 -1;41180 -2;41713 -2;42258 -2;42644 -2;4238\
    8 -1;43014 -1;43124 -1;43265 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11235 B13056.71;19289 B13056.72;20715 B13056.73;21228 B13056.74;21439 B13056.75;28028 B13056.7\
    6;30135 B13056.77;33725 B13056.78;34510 B13056.79;28028 B13056.80;30135 B13056.81;33725 B13056\
    .82;34510 B13056.83;35756 B13056.84;37742 B13056.85;40495 B13056.86;40745 B13056.87;35074 B130\
    56.88;35521 B13056.89;36209 B13056.90;36497 B13056.91;41180 B13056.92;41713 B13056.93;42258 B1\
    3056.94;42644 B13056.95;41180 B13056.96;41713 B13056.97;42258 B13056.98;42644 B13056.99;42388 \
    B13056.100;43014 B13056.101;43124 B13056.102;43265 B13056.103"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11230 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (86069) 67108864, degreeTerms% "11230 1;1123\
    4 -1;19736 -1;20715 -1;21282 -1;21439 -1;29233 -2;30135 -2;34059 -2;34510 -2;37563 -1;3774\
    2 -1;40645 -1;40745 -1;35250 -1;35521 -1;36251 -1;36497 -1;41568 -2;41713 -2;42478 -2;4264\
    4 -2;42948 -1;43014 -1;43189 -1;43265 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11234 B13056.71;19736 B13056.104;20715 B13056.73;21282 B13056.138;21439 B13056.75;29233 B13056\
    .106;30135 B13056.77;34059 B13056.107;34510 B13056.79;29233 B13056.108;30135 B13056.81;34059 B\
    13056.109;34510 B13056.83;37563 B13056.137;37742 B13056.85;40645 B13056.155;40745 B13056.87;35\
    250 B13056.112;35521 B13056.89;36251 B13056.139;36497 B13056.91;41568 B13056.156;41713 B13056.\
    93;42478 B13056.157;42644 B13056.95;41568 B13056.149;41713 B13056.97;42478 B13056.150;42644 B1\
    3056.99;42948 B13056.118;43014 B13056.101;43189 B13056.119;43265 B13056.103"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11230 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-332967) 8388608, degreeTerms% "11230 1;1123\
    3 -1;20856 -1;21228 -1;21282 -1;21439 -1;33212 -2;33725 -2;34059 -2;34510 -2;40398 -1;4049\
    5 -1;40645 -1;40745 -1;35719 -1;36209 -1;36251 -1;36497 -1;42123 -2;42258 -2;42478 -2;4264\
    4 -2;43086 -1;43124 -1;43189 -1;43265 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11233 B13056.71;20856 B13056.120;21228 B13056.74;21282 B13056.138;21439 B13056.75;33212 B13056\
    .121;33725 B13056.78;34059 B13056.107;34510 B13056.79;33212 B13056.122;33725 B13056.82;34059 B\
    13056.109;34510 B13056.83;40398 B13056.123;40495 B13056.86;40645 B13056.155;40745 B13056.87;35\
    719 B13056.124;36209 B13056.90;36251 B13056.139;36497 B13056.91;42123 B13056.125;42258 B13056.\
    94;42478 B13056.157;42644 B13056.95;42123 B13056.126;42258 B13056.98;42478 B13056.150;42644 B1\
    3056.99;43086 B13056.140;43124 B13056.102;43189 B13056.119;43265 B13056.103"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11230 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-496997) 67108864, degreeTerms% "11230 1;11232 -\
    1;26160 -1;28028 -1;29233 -1;30135 -1;33212 -1;33725 -1;34059 -1;34510 -1;29941 -1;35756 -1;37\
    563 -1;37742 -1;40398 -1;40495 -1;40645 -1;40745 -1;33563 -1;41180 -1;41568 -1;41713 -1;42123 \
    -1;42258 -1;42478 -1;42644 -1;36412 -1;42388 -1;42948 -1;43014 -1;43086 -1;43124 -1;43189 -1;4\
    3265 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11232 B13056.128;26160 B13056.129;28028 B13056.76;29233 B13056.106;30135 B13056.77;33212 B1305\
    6.121;33725 B13056.78;34059 B13056.107;34510 B13056.79;29941 B13056.130;35756 B13056.84;37563 \
    B13056.137;37742 B13056.85;40398 B13056.123;40495 B13056.86;40645 B13056.155;40745 B13056.87;3\
    3563 B13056.131;41180 B13056.92;41568 B13056.156;41713 B13056.93;42123 B13056.125;42258 B13056\
    .94;42478 B13056.157;42644 B13056.95;36412 B13056.132;42388 B13056.100;42948 B13056.118;43014 \
    B13056.101;43086 B13056.140;43124 B13056.102;43189 B13056.119;43265 B13056.103"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-496997) 67108864, degreeTerms% "11230 1;11232 -\
    1;26160 -1;28028 -1;29233 -1;30135 -1;33212 -1;33725 -1;34059 -1;34510 -1;29941 -1;35756 -1;37\
    563 -1;37742 -1;40398 -1;40495 -1;40645 -1;40745 -1;33563 -1;41180 -1;41568 -1;41713 -1;42123 \
    -1;42258 -1;42478 -1;42644 -1;36412 -1;42388 -1;42948 -1;43014 -1;43086 -1;43124 -1;43189 -1;4\
    3265 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11230 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1058929) 67108864, degreeTerms% "11230 1;11231 \
    -1;30492 -1;35074 -1;35250 -1;35521 -1;35719 -1;36209 -1;36251 -1;36497 -1;33563 -2;41180 -2;4\
    1568 -2;41713 -2;42123 -2;42258 -2;42478 -2;42644 -2;36412 -1;42388 -1;42948 -1;43014 -1;4308\
    6 -1;43124 -1;43189 -1;43265 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11231 B13056.71;30492 B13056.133;35074 B13056.88;35250 B13056.112;35521 B13056.89;35719 B13056\
    .124;36209 B13056.90;36251 B13056.139;36497 B13056.91;33563 B13056.131;41180 B13056.92;41568 B\
    13056.156;41713 B13056.93;42123 B13056.125;42258 B13056.94;42478 B13056.157;42644 B13056.95;33\
    563 B13056.134;41180 B13056.96;41568 B13056.149;41713 B13056.97;42123 B13056.126;42258 B13056.\
    98;42478 B13056.150;42644 B13056.99;36412 B13056.132;42388 B13056.100;42948 B13056.118;43014 B\
    13056.101;43086 B13056.140;43124 B13056.102;43189 B13056.119;43265 B13056.103"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11236 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1351321) 16777216, degreeTerms% "11236 1;11\
    242 -1;19290 -1;20717 -1;21221 -1;21440 -1;28019 -1;30136 -1;33726 -1;34511 -1;28029 -1;30\
    138 -1;33728 -1;34512 -1;35755 -1;37744 -1;40497 -1;40748 -1;35076 -1;35524 -1;36205 -1;36\
    500 -1;41162 -1;41716 -1;42261 -1;42648 -1;41183 -1;41717 -1;42262 -1;42649 -1;42373 -1;43\
    015 -1;43125 -1;43266 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11242 B13056.71;19290 B13056.72;20717 B13056.73;21221 B13056.74;21440 B13056.75;28019 B13056.7\
    6;30136 B13056.77;33726 B13056.78;34511 B13056.79;28029 B13056.80;30138 B13056.81;33728 B13056\
    .82;34512 B13056.83;35755 B13056.84;37744 B13056.85;40497 B13056.86;40748 B13056.87;35076 B130\
    56.88;35524 B13056.89;36205 B13056.90;36500 B13056.91;41162 B13056.92;41716 B13056.93;42261 B1\
    3056.94;42648 B13056.95;41183 B13056.96;41717 B13056.97;42262 B13056.98;42649 B13056.99;42373 \
    B13056.100;43015 B13056.101;43125 B13056.102;43266 B13056.103"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11236 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1570667) 33554432, degreeTerms% "11236 1;1\
    1241 -1;19741 -1;20717 -1;21285 -1;21440 -1;29238 -1;30136 -1;34064 -1;34511 -1;29240 -1;3\
    0138 -1;34066 -1;34512 -1;37565 -1;37744 -1;40648 -1;40748 -1;35256 -1;35524 -1;36256 -1;3\
    6500 -1;41572 -1;41716 -1;42483 -1;42648 -1;41573 -1;41717 -1;42484 -1;42649 -1;42950 -1;4\
    3015 -1;43190 -1;43266 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11241 B13056.71;19741 B13056.104;20717 B13056.73;21285 B13056.138;21440 B13056.75;29238 B13056\
    .106;30136 B13056.77;34064 B13056.107;34511 B13056.79;29240 B13056.108;30138 B13056.81;34066 B\
    13056.109;34512 B13056.83;37565 B13056.137;37744 B13056.85;40648 B13056.155;40748 B13056.87;35\
    256 B13056.112;35524 B13056.89;36256 B13056.139;36500 B13056.91;41572 B13056.156;41716 B13056.\
    93;42483 B13056.157;42648 B13056.95;41573 B13056.149;41717 B13056.97;42484 B13056.150;42649 B1\
    3056.99;42950 B13056.118;43015 B13056.101;43190 B13056.119;43266 B13056.103"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11236 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4035549) 67108864, degreeTerms% "11236 1;1\
    1240 -1;20838 -1;21221 -1;21285 -1;21440 -1;33213 -1;33726 -1;34064 -1;34511 -1;33215 -1;3\
    3728 -1;34066 -1;34512 -1;40400 -1;40497 -1;40648 -1;40748 -1;35704 -1;36205 -1;36256 -1;3\
    6500 -1;42094 -1;42261 -1;42483 -1;42648 -1;42125 -1;42262 -1;42484 -1;42649 -1;43074 -1;4\
    3125 -1;43190 -1;43266 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11240 B13056.71;20838 B13056.120;21221 B13056.74;21285 B13056.138;21440 B13056.75;33213 B13056\
    .121;33726 B13056.78;34064 B13056.107;34511 B13056.79;33215 B13056.122;33728 B13056.82;34066 B\
    13056.109;34512 B13056.83;40400 B13056.123;40497 B13056.86;40648 B13056.155;40748 B13056.87;35\
    704 B13056.124;36205 B13056.90;36256 B13056.139;36500 B13056.91;42094 B13056.144;42261 B13056.\
    94;42483 B13056.157;42648 B13056.95;42125 B13056.151;42262 B13056.98;42484 B13056.150;42649 B1\
    3056.99;43074 B13056.140;43125 B13056.102;43190 B13056.119;43266 B13056.103"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11236 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (2449217) 67108864, degreeTerms% "11236 1;11\
    239 -1;26132 -1;28019 -1;29238 -1;30136 -1;33213 -1;33726 -1;34064 -1;34511 -1;29930 -1;35\
    755 -1;37565 -1;37744 -1;40400 -1;40497 -1;40648 -1;40748 -1;33533 -1;41162 -1;41572 -1;41\
    716 -1;42094 -1;42261 -1;42483 -1;42648 -1;36399 -1;42373 -1;42950 -1;43015 -1;43074 -1;43\
    125 -1;43190 -1;43266 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11239 B13056.71;26132 B13056.129;28019 B13056.76;29238 B13056.106;30136 B13056.77;33213 B13056\
    .121;33726 B13056.78;34064 B13056.107;34511 B13056.79;29930 B13056.130;35755 B13056.84;37565 B\
    13056.137;37744 B13056.85;40400 B13056.123;40497 B13056.86;40648 B13056.155;40748 B13056.87;33\
    533 B13056.131;41162 B13056.92;41572 B13056.156;41716 B13056.93;42094 B13056.144;42261 B13056.\
    94;42483 B13056.157;42648 B13056.95;36399 B13056.132;42373 B13056.100;42950 B13056.118;43015 B\
    13056.101;43074 B13056.140;43125 B13056.102;43190 B13056.119;43266 B13056.103"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11236 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (139783) 8388608, degreeTerms% "11236 1;1123\
    8 -1;26159 -1;28029 -1;29240 -1;30138 -1;33215 -1;33728 -1;34066 -1;34512 -1;29930 -1;3575\
    5 -1;37565 -1;37744 -1;40400 -1;40497 -1;40648 -1;40748 -1;33566 -1;41183 -1;41573 -1;4171\
    7 -1;42125 -1;42262 -1;42484 -1;42649 -1;36399 -1;42373 -1;42950 -1;43015 -1;43074 -1;4312\
    5 -1;43190 -1;43266 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11238 B13056.71;26159 B13056.136;28029 B13056.80;29240 B13056.108;30138 B13056.81;33215 B13056\
    .122;33728 B13056.82;34066 B13056.109;34512 B13056.83;29930 B13056.130;35755 B13056.84;37565 B\
    13056.137;37744 B13056.85;40400 B13056.123;40497 B13056.86;40648 B13056.155;40748 B13056.87;33\
    566 B13056.134;41183 B13056.96;41573 B13056.149;41717 B13056.97;42125 B13056.151;42262 B13056.\
    98;42484 B13056.150;42649 B13056.99;36399 B13056.132;42373 B13056.100;42950 B13056.118;43015 B\
    13056.101;43074 B13056.140;43125 B13056.102;43190 B13056.119;43266 B13056.103"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11236 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1577695) 33554432, degreeTerms% "11236 1;11\
    237 -1;30495 -1;35076 -1;35256 -1;35524 -1;35704 -1;36205 -1;36256 -1;36500 -1;33533 -1;41\
    162 -1;41572 -1;41716 -1;42094 -1;42261 -1;42483 -1;42648 -1;33566 -1;41183 -1;41573 -1;41\
    717 -1;42125 -1;42262 -1;42484 -1;42649 -1;36399 -1;42373 -1;42950 -1;43015 -1;43074 -1;43\
    125 -1;43190 -1;43266 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11237 B13056.71;30495 B13056.133;35076 B13056.88;35256 B13056.112;35524 B13056.89;35704 B13056\
    .124;36205 B13056.90;36256 B13056.139;36500 B13056.91;33533 B13056.131;41162 B13056.92;41572 B\
    13056.156;41716 B13056.93;42094 B13056.144;42261 B13056.94;42483 B13056.157;42648 B13056.95;33\
    566 B13056.134;41183 B13056.96;41573 B13056.149;41717 B13056.97;42125 B13056.151;42262 B13056.\
    98;42484 B13056.150;42649 B13056.99;36399 B13056.132;42373 B13056.100;42950 B13056.118;43015 B\
    13056.101;43074 B13056.140;43125 B13056.102;43190 B13056.119;43266 B13056.103"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11243 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (31493) 67108864, degreeTerms% "11243 1;1124\
    9 -1;19291 -1;20718 -1;21216 -1;21441 -1;28016 -1;30139 -1;33730 -1;34514 -1;28030 -1;3014\
    4 -1;33737 -1;34518 -1;35751 -1;37749 -1;40500 -1;40756 -1;35083 -1;35531 -1;36203 -1;3651\
    1 -1;41156 -1;41725 -1;42268 -1;42662 -1;41184 -1;41727 -1;42272 -1;42664 -1;42367 -1;4301\
    6 -1;43126 -1;43267 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11249 B13056.71;19291 B13056.72;20718 B13056.73;21216 B13056.74;21441 B13056.75;28016 B13056.7\
    6;30139 B13056.77;33730 B13056.78;34514 B13056.79;28030 B13056.80;30144 B13056.81;33737 B13056\
    .82;34518 B13056.83;35751 B13056.84;37749 B13056.85;40500 B13056.86;40756 B13056.87;35083 B130\
    56.88;35531 B13056.89;36203 B13056.90;36511 B13056.91;41156 B13056.92;41725 B13056.93;42268 B1\
    3056.94;42662 B13056.95;41184 B13056.135;41727 B13056.97;42272 B13056.98;42664 B13056.99;4236\
    7 B13056.100;43016 B13056.101;43126 B13056.102;43267 B13056.103"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13232
end
end

/- ENReplay.Batches.Degree.B0207 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13248


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11243 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-251821) 67108864, degreeTerms% "11243 1;11248 -\
    1;19758 -1;20718 -1;21292 -1;21441 -1;29263 -1;30139 -1;34094 -1;34514 -1;29268 -1;30144 -1;34\
    101 -1;34518 -1;37567 -1;37749 -1;40652 -1;40756 -1;35288 -1;35531 -1;36276 -1;36511 -1;41582 \
    -1;41725 -1;42497 -1;42662 -1;41586 -1;41727 -1;42501 -1;42664 -1;42951 -1;43016 -1;43191 -1;4\
    3267 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11248 B13248.0;19758 B13248.1;20718 B13248.2;21292 B13248.3;21441 B13248.4;29263 B13248.5;3013\
    9 B13248.6;34094 B13248.7;34514 B13248.8;29268 B13248.9;30144 B13248.10;34101 B13248.11;34518 \
    B13248.12;37567 B13248.13;37749 B13248.14;40652 B13248.15;40756 B13248.16;35288 B13248.17;3553\
    1 B13248.18;36276 B13248.19;36511 B13248.20;41582 B13248.21;41725 B13248.22;42497 B13248.23;42\
    662 B13248.24;41586 B13248.25;41727 B13248.26;42501 B13248.27;42664 B13248.28;42951 B13248.29;\
    43016 B13248.30;43191 B13248.31;43267 B13248.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11243 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3625307) 67108864, degreeTerms% "11243 1;11\
    247 -1;20830 -1;21216 -1;21292 -1;21441 -1;33217 -1;33730 -1;34094 -1;34514 -1;33224 -1;33\
    737 -1;34101 -1;34518 -1;40405 -1;40500 -1;40652 -1;40756 -1;35699 -1;36203 -1;36276 -1;36\
    511 -1;42089 -1;42268 -1;42497 -1;42662 -1;42130 -1;42272 -1;42501 -1;42664 -1;43067 -1;43\
    126 -1;43191 -1;43267 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11247 B13248.0;20830 B13248.33;21216 B13248.34;21292 B13248.3;21441 B13248.4;33217 B13248\
      .35;33730 B13248.36;34094 B13248.7;34514 B13248.8;33224 B13248.37;33737 B13248.38;34101 \
      B13248.11;34518 B13248.12;40405 B13248.39;40500 B13248.40;40652 B13248.15;40756 B13248.1\
      6;35699 B13248.41;36203 B13248.42;36276 B13248.19;36511 B13248.20;42089 B13248.43;42268 \
      B13248.44;42497 B13248.23;42662 B13248.24;42130 B13248.45;42272 B13248.46;42501 B13248.2\
      7;42664 B13248.28;43067 B13248.47;43126 B13248.48;43191 B13248.31;43267 B13248.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11243 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (740985) 67108864, degreeTerms% "11243 1;1124\
    6 -1;26125 -1;28016 -1;29263 -1;30139 -1;33217 -1;33730 -1;34094 -1;34514 -1;29924 -1;3575\
    1 -1;37567 -1;37749 -1;40405 -1;40500 -1;40652 -1;40756 -1;33529 -1;41156 -1;41582 -1;4172\
    5 -1;42089 -1;42268 -1;42497 -1;42662 -1;36394 -1;42367 -1;42951 -1;43016 -1;43067 -1;4312\
    6 -1;43191 -1;43267 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11246 B13248.0;26125 B13248.49;28016 B13248.50;29263 B13248.5;30139 B13248.6;33217 B13248\
      .35;33730 B13248.36;34094 B13248.7;34514 B13248.8;29924 B13248.51;35751 B13248.52;37567 \
      B13248.13;37749 B13248.14;40405 B13248.39;40500 B13248.40;40652 B13248.15;40756 B13248.1\
      6;33529 B13248.53;41156 B13248.54;41582 B13248.21;41725 B13248.22;42089 B13248.43;42268 \
      B13248.44;42497 B13248.23;42662 B13248.24;36394 B13248.55;42367 B13248.56;42951 B13248.2\
      9;43016 B13248.30;43067 B13248.47;43126 B13248.48;43191 B13248.31;43267 B13248.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11243 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-635949) 33554432, degreeTerms% "11243 1;11245 -\
    1;26158 -1;28030 -1;29268 -1;30144 -1;33224 -1;33737 -1;34101 -1;34518 -1;29924 -1;35751 -1;37\
    567 -1;37749 -1;40405 -1;40500 -1;40652 -1;40756 -1;33578 -1;41184 -1;41586 -1;41727 -1;42130 \
    -1;42272 -1;42501 -1;42664 -1;36394 -1;42367 -1;42951 -1;43016 -1;43067 -1;43126 -1;43191 -1;4\
    3267 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11245 B13248.0;26158 B13248.57;28030 B13248.58;29268 B13248.9;30144 B13248.10;33224 B13248.37;\
    33737 B13248.38;34101 B13248.11;34518 B13248.12;29924 B13248.51;35751 B13248.52;37567 B13248.1\
    3;37749 B13248.14;40405 B13248.39;40500 B13248.40;40652 B13248.15;40756 B13248.16;33578 B13248\
    .59;41184 B13248.60;41586 B13248.25;41727 B13248.26;42130 B13248.45;42272 B13248.46;42501 B132\
    48.27;42664 B13248.28;36394 B13248.55;42367 B13248.56;42951 B13248.29;43016 B13248.30;43067 B1\
    3248.47;43126 B13248.48;43191 B13248.31;43267 B13248.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11243 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (97543) 67108864, degreeTerms% "11243 1;1124\
    4 -1;30510 -1;35083 -1;35288 -1;35531 -1;35699 -1;36203 -1;36276 -1;36511 -1;33529 -1;4115\
    6 -1;41582 -1;41725 -1;42089 -1;42268 -1;42497 -1;42662 -1;33578 -1;41184 -1;41586 -1;4172\
    7 -1;42130 -1;42272 -1;42501 -1;42664 -1;36394 -1;42367 -1;42951 -1;43016 -1;43067 -1;4312\
    6 -1;43191 -1;43267 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11244 B13248.0;30510 B13248.61;35083 B13248.62;35288 B13248.17;35531 B13248.18;35699 B132\
      48.41;36203 B13248.42;36276 B13248.19;36511 B13248.20;33529 B13248.53;41156 B13248.54;41\
      582 B13248.21;41725 B13248.22;42089 B13248.43;42268 B13248.44;42497 B13248.23;42662 B132\
      48.24;33578 B13248.59;41184 B13248.60;41586 B13248.25;41727 B13248.26;42130 B13248.45;42\
      272 B13248.46;42501 B13248.27;42664 B13248.28;36394 B13248.55;42367 B13248.56;42951 B132\
      48.29;43016 B13248.30;43067 B13248.47;43126 B13248.48;43191 B13248.31;43267 B13248.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11250 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (764569) 67108864, degreeTerms% "11250 1;1125\
    5 -1;19292 -1;20719 -1;21217 -1;21442 -1;28020 -2;30141 -2;33732 -2;34516 -2;35753 -1;3775\
    0 -1;40501 -1;40757 -1;35084 -1;35532 -1;36204 -1;36512 -1;41165 -2;41726 -2;42269 -2;4266\
    3 -2;42368 -1;43017 -1;43127 -1;43268 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11255 B13248.0;19292 B13248.63;20719 B13248.2;21217 B13248.34;21442 B13248.4;28020 B13248\
      .50;30141 B13248.6;33732 B13248.36;34516 B13248.8;28020 B13248.58;30141 B13248.10;33732 \
      B13248.38;34516 B13248.12;35753 B13248.52;37750 B13248.14;40501 B13248.40;40757 B13248.1\
      6;35084 B13248.62;35532 B13248.18;36204 B13248.42;36512 B13248.20;41165 B13248.54;41726 \
      B13248.22;42269 B13248.44;42663 B13248.24;41165 B13248.64;41726 B13248.26;42269 B13248.4\
      6;42663 B13248.28;42368 B13248.56;43017 B13248.30;43127 B13248.48;43268 B13248.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11250 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-109757) 4194304, degreeTerms% "11250 1;1125\
    4 -1;19759 -1;20719 -1;21293 -1;21442 -1;29265 -2;30141 -2;34096 -2;34516 -2;37569 -1;3775\
    0 -1;40653 -1;40757 -1;35289 -1;35532 -1;36277 -1;36512 -1;41583 -2;41726 -2;42498 -2;4266\
    3 -2;42952 -1;43017 -1;43192 -1;43268 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11254 B13248.0;19759 B13248.1;20719 B13248.2;21293 B13248.3;21442 B13248.4;29265 B13248.5;3014\
    1 B13248.6;34096 B13248.7;34516 B13248.8;29265 B13248.9;30141 B13248.10;34096 B13248.11;34516 \
    B13248.12;37569 B13248.13;37750 B13248.14;40653 B13248.15;40757 B13248.16;35289 B13248.17;3553\
    2 B13248.18;36277 B13248.19;36512 B13248.20;41583 B13248.21;41726 B13248.22;42498 B13248.23;42\
    663 B13248.24;41583 B13248.25;41726 B13248.26;42498 B13248.27;42663 B13248.28;42952 B13248.29;\
    43017 B13248.30;43192 B13248.31;43268 B13248.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11250 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3860251) 67108864, degreeTerms% "11250 1;11253 \
    -1;20831 -1;21217 -1;21293 -1;21442 -1;33219 -2;33732 -2;34096 -2;34516 -2;40406 -1;40501 -1;4\
    0653 -1;40757 -1;35700 -1;36204 -1;36277 -1;36512 -1;42096 -2;42269 -2;42498 -2;42663 -2;4307\
    0 -1;43127 -1;43192 -1;43268 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11253 B13248.0;20831 B13248.33;21217 B13248.34;21293 B13248.3;21442 B13248.4;33219 B13248\
      .35;33732 B13248.36;34096 B13248.7;34516 B13248.8;33219 B13248.37;33732 B13248.38;34096 \
      B13248.11;34516 B13248.12;40406 B13248.39;40501 B13248.40;40653 B13248.15;40757 B13248.1\
      6;35700 B13248.41;36204 B13248.42;36277 B13248.19;36512 B13248.20;42096 B13248.43;42269 \
      B13248.44;42498 B13248.23;42663 B13248.24;42096 B13248.45;42269 B13248.46;42498 B13248.2\
      7;42663 B13248.28;43070 B13248.47;43127 B13248.48;43192 B13248.31;43268 B13248.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11250 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-310257) 33554432, degreeTerms% "11250 1;11252 -\
    1;26131 -1;28020 -1;29265 -1;30141 -1;33219 -1;33732 -1;34096 -1;34516 -1;29926 -1;35753 -1;37\
    569 -1;37750 -1;40406 -1;40501 -1;40653 -1;40757 -1;33536 -1;41165 -1;41583 -1;41726 -1;42096 \
    -1;42269 -1;42498 -1;42663 -1;36396 -1;42368 -1;42952 -1;43017 -1;43070 -1;43127 -1;43192 -1;4\
    3268 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11252 B13248.65;26131 B13248.49;28020 B13248.50;29265 B13248.5;30141 B13248.6;33219 B13248.35;\
    33732 B13248.36;34096 B13248.7;34516 B13248.8;29926 B13248.51;35753 B13248.52;37569 B13248.13;\
    37750 B13248.14;40406 B13248.39;40501 B13248.40;40653 B13248.15;40757 B13248.16;33536 B13248.5\
    3;41165 B13248.54;41583 B13248.21;41726 B13248.22;42096 B13248.43;42269 B13248.44;42498 B13248\
    .23;42663 B13248.24;36396 B13248.55;42368 B13248.56;42952 B13248.29;43017 B13248.30;43070 B132\
    48.47;43127 B13248.48;43192 B13248.31;43268 B13248.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-310257) 33554432, degreeTerms% "11250 1;11252 -\
    1;26131 -1;28020 -1;29265 -1;30141 -1;33219 -1;33732 -1;34096 -1;34516 -1;29926 -1;35753 -1;37\
    569 -1;37750 -1;40406 -1;40501 -1;40653 -1;40757 -1;33536 -1;41165 -1;41583 -1;41726 -1;42096 \
    -1;42269 -1;42498 -1;42663 -1;36396 -1;42368 -1;42952 -1;43017 -1;43070 -1;43127 -1;43192 -1;4\
    3268 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11250 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2184257) 67108864, degreeTerms% "11250 1;1\
    1251 -1;30512 -1;35084 -1;35289 -1;35532 -1;35700 -1;36204 -1;36277 -1;36512 -1;33536 -2;4\
    1165 -2;41583 -2;41726 -2;42096 -2;42269 -2;42498 -2;42663 -2;36396 -1;42368 -1;42952 -1;4\
    3017 -1;43070 -1;43127 -1;43192 -1;43268 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11251 B13248.0;30512 B13248.61;35084 B13248.62;35289 B13248.17;35532 B13248.18;35700 B132\
      48.41;36204 B13248.42;36277 B13248.19;36512 B13248.20;33536 B13248.53;41165 B13248.54;41\
      583 B13248.21;41726 B13248.22;42096 B13248.43;42269 B13248.44;42498 B13248.23;42663 B132\
      48.24;33536 B13248.59;41165 B13248.64;41583 B13248.25;41726 B13248.26;42096 B13248.45;42\
      269 B13248.46;42498 B13248.27;42663 B13248.28;36396 B13248.55;42368 B13248.56;42952 B132\
      48.29;43017 B13248.30;43070 B13248.47;43127 B13248.48;43192 B13248.31;43268 B13248.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02014.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11256 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-952101) 33554432, degreeTerms% "11256 1;11261 \
    -1;19293 -1;20720 -1;21229 -1;21443 -1;28031 -2;30145 -2;33740 -2;34521 -2;35835 -1;37751 -1;4\
    0504 -1;40758 -1;35087 -1;35535 -1;36216 -1;36515 -1;41461 -2;41728 -2;42274 -2;42665 -2;4287\
    2 -1;43018 -1;43204 -1;43322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11261 B13248.66;19293 B13248.67;20720 B13248.68;21229 B13248.69;21443 B13248.70;28031 B13248.7\
    1;30145 B13248.72;33740 B13248.73;34521 B13248.74;28031 B13248.75;30145 B13248.76;33740 B13248\
    .77;34521 B13248.78;35835 B13248.79;37751 B13248.80;40504 B13248.81;40758 B13248.82;35087 B132\
    48.83;35535 B13248.84;36216 B13248.85;36515 B13248.86;41461 B13248.87;41728 B13248.88;42274 B1\
    3248.89;42665 B13248.90;41461 B13248.91;41728 B13248.92;42274 B13248.93;42665 B13248.94;42872 \
    B13248.95;43018 B13248.96;43204 B13248.97;43322 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11256 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-418119) 16777216, degreeTerms% "11256 1;11260 \
    -1;19760 -1;20720 -1;21300 -1;21443 -1;29269 -2;30145 -2;34104 -2;34521 -2;37571 -1;37751 -1;4\
    0656 -1;40758 -1;35292 -1;35535 -1;36282 -1;36515 -1;41588 -2;41728 -2;42503 -2;42665 -2;4295\
    3 -1;43018 -1;43269 -1;43322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11260 B13248.66;19760 B13248.99;20720 B13248.68;21300 B13248.100;21443 B13248.70;29269 B13248.\
    101;30145 B13248.72;34104 B13248.102;34521 B13248.74;29269 B13248.103;30145 B13248.76;34104 B1\
    3248.104;34521 B13248.78;37571 B13248.105;37751 B13248.80;40656 B13248.106;40758 B13248.82;352\
    92 B13248.107;35535 B13248.84;36282 B13248.108;36515 B13248.86;41588 B13248.109;41728 B13248.8\
    8;42503 B13248.110;42665 B13248.90;41588 B13248.111;41728 B13248.92;42503 B13248.112;42665 B13\
    248.94;42953 B13248.113;43018 B13248.96;43269 B13248.114;43322 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11256 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1985433) 67108864, degreeTerms% "11256 1;1\
    1259 -1;20977 -1;21229 -1;21300 -1;21443 -1;33227 -2;33740 -2;34104 -2;34521 -2;40411 -1;4\
    0504 -1;40656 -1;40758 -1;35936 -1;36216 -1;36282 -1;36515 -1;42132 -2;42274 -2;42503 -2;4\
    2665 -2;43128 -1;43204 -1;43269 -1;43322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11259 B13248.66;20977 B13248.115;21229 B13248.69;21300 B13248.100;21443 B13248.70;33227 B13248\
    .116;33740 B13248.73;34104 B13248.102;34521 B13248.74;33227 B13248.117;33740 B13248.77;34104 B\
    13248.104;34521 B13248.78;40411 B13248.118;40504 B13248.81;40656 B13248.106;40758 B13248.82;35\
    936 B13248.119;36216 B13248.85;36282 B13248.108;36515 B13248.86;42132 B13248.120;42274 B13248.\
    89;42503 B13248.110;42665 B13248.90;42132 B13248.121;42274 B13248.93;42503 B13248.112;42665 B1\
    3248.94;43128 B13248.122;43204 B13248.97;43269 B13248.114;43322 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11256 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1324755) 67108864, degreeTerms% "11256 1;1\
    1258 -1;26690 -1;28031 -1;29269 -1;30145 -1;33227 -1;33740 -1;34104 -1;34521 -1;33867 -1;3\
    5835 -1;37571 -1;37751 -1;40411 -1;40504 -1;40656 -1;40758 -1;39335 -1;41461 -1;41588 -1;4\
    1728 -1;42132 -1;42274 -1;42503 -1;42665 -1;42379 -1;42872 -1;42953 -1;43018 -1;43128 -1;4\
    3204 -1;43269 -1;43322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11258 B13248.123;26690 B13248.124;28031 B13248.71;29269 B13248.101;30145 B13248.72;33227 B1324\
    8.116;33740 B13248.73;34104 B13248.102;34521 B13248.74;33867 B13248.125;35835 B13248.79;37571 \
    B13248.105;37751 B13248.80;40411 B13248.118;40504 B13248.81;40656 B13248.106;40758 B13248.82;3\
    9335 B13248.126;41461 B13248.87;41588 B13248.109;41728 B13248.88;42132 B13248.120;42274 B13248\
    .89;42503 B13248.110;42665 B13248.90;42379 B13248.127;42872 B13248.95;42953 B13248.113;43018 B\
    13248.96;43128 B13248.122;43204 B13248.97;43269 B13248.114;43322 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1324755) 67108864, degreeTerms% "11256 1;1\
    1258 -1;26690 -1;28031 -1;29269 -1;30145 -1;33227 -1;33740 -1;34104 -1;34521 -1;33867 -1;3\
    5835 -1;37571 -1;37751 -1;40411 -1;40504 -1;40656 -1;40758 -1;39335 -1;41461 -1;41588 -1;4\
    1728 -1;42132 -1;42274 -1;42503 -1;42665 -1;42379 -1;42872 -1;42953 -1;43018 -1;43128 -1;4\
    3204 -1;43269 -1;43322 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13264


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11256 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2055183) 67108864, degreeTerms% "11256 1;11257 \
    -1;34863 -1;35087 -1;35292 -1;35535 -1;35936 -1;36216 -1;36282 -1;36515 -1;39335 -2;41461 -2;4\
    1588 -2;41728 -2;42132 -2;42274 -2;42503 -2;42665 -2;42379 -1;42872 -1;42953 -1;43018 -1;4312\
    8 -1;43204 -1;43269 -1;43322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11257 B13248.66;34863 B13248.128;35087 B13248.83;35292 B13248.107;35535 B13248.84;35936 B13248\
    .119;36216 B13248.85;36282 B13248.108;36515 B13248.86;39335 B13248.126;41461 B13248.87;41588 B\
    13248.109;41728 B13248.88;42132 B13248.120;42274 B13248.89;42503 B13248.110;42665 B13248.90;39\
    335 B13248.129;41461 B13248.91;41588 B13248.111;41728 B13248.92;42132 B13248.121;42274 B13248.\
    93;42503 B13248.112;42665 B13248.94;42379 B13248.127;42872 B13248.95;42953 B13248.113;43018 B1\
    3248.96;43128 B13248.122;43204 B13248.97;43269 B13248.114;43322 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11262 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-863775) 67108864, degreeTerms% "11262 1;11267 -\
    1;19294 -1;20721 -1;21230 -1;21444 -1;28033 -2;30147 -2;33741 -2;34522 -2;35837 -1;37754 -1;40\
    505 -1;40760 -1;35088 -1;35536 -1;36217 -1;36516 -1;41462 -2;41730 -2;42275 -2;42667 -2;42874 \
    -1;43020 -1;43205 -1;43323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11267 B13248.66;19294 B13248.67;20721 B13248.68;21230 B13248.69;21444 B13248.70;28033 B13248.7\
    1;30147 B13248.72;33741 B13248.73;34522 B13248.74;28033 B13248.75;30147 B13248.76;33741 B13248\
    .77;34522 B13248.78;35837 B13248.79;37754 B13248.80;40505 B13248.81;40760 B13248.82;35088 B132\
    48.83;35536 B13248.84;36217 B13248.85;36516 B13248.86;41462 B13248.130;41730 B13248.88;42275 B\
    13248.89;42667 B13248.90;41462 B13248.131;41730 B13248.92;42275 B13248.93;42667 B13248.94;4287\
    4 B13248.95;43020 B13248.96;43205 B13248.97;43323 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11262 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-560931) 33554432, degreeTerms% "11262 1;11266 -\
    1;19764 -1;20721 -1;21304 -1;21444 -1;29275 -2;30147 -2;34109 -2;34522 -2;37573 -1;37754 -1;40\
    657 -1;40760 -1;35296 -1;35536 -1;36286 -1;36516 -1;41589 -2;41730 -2;42504 -2;42667 -2;42954 \
    -1;43020 -1;43270 -1;43323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11266 B13248.66;19764 B13248.99;20721 B13248.68;21304 B13248.100;21444 B13248.70;29275 B13248.\
    101;30147 B13248.72;34109 B13248.102;34522 B13248.74;29275 B13248.103;30147 B13248.76;34109 B1\
    3248.104;34522 B13248.78;37573 B13248.105;37754 B13248.80;40657 B13248.106;40760 B13248.82;352\
    96 B13248.107;35536 B13248.84;36286 B13248.108;36516 B13248.86;41589 B13248.109;41730 B13248.8\
    8;42504 B13248.110;42667 B13248.90;41589 B13248.111;41730 B13248.92;42504 B13248.112;42667 B13\
    248.94;42954 B13248.113;43020 B13248.96;43270 B13248.114;43323 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11262 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-229497) 16777216, degreeTerms% "11262 1;11265 -\
    1;20956 -1;21230 -1;21304 -1;21444 -1;33228 -2;33741 -2;34109 -2;34522 -2;40412 -1;40505 -1;40\
    657 -1;40760 -1;35912 -1;36217 -1;36286 -1;36516 -1;42133 -2;42275 -2;42504 -2;42667 -2;43129 \
    -1;43205 -1;43270 -1;43323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11265 B13248.66;20956 B13248.115;21230 B13248.69;21304 B13248.100;21444 B13248.70;33228 B13248\
    .116;33741 B13248.73;34109 B13248.102;34522 B13248.74;33228 B13248.117;33741 B13248.77;34109 B\
    13248.104;34522 B13248.78;40412 B13248.118;40505 B13248.81;40657 B13248.106;40760 B13248.82;35\
    912 B13248.119;36217 B13248.85;36286 B13248.108;36516 B13248.86;42133 B13248.120;42275 B13248.\
    89;42504 B13248.110;42667 B13248.90;42133 B13248.121;42275 B13248.93;42504 B13248.112;42667 B1\
    3248.94;43129 B13248.122;43205 B13248.97;43270 B13248.114;43323 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11262 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-128467) 8388608, degreeTerms% "11262 1;1126\
    4 -1;26692 -1;28033 -1;29275 -1;30147 -1;33228 -1;33741 -1;34109 -1;34522 -1;33869 -1;3583\
    7 -1;37573 -1;37754 -1;40412 -1;40505 -1;40657 -1;40760 -1;39336 -1;41462 -1;41589 -1;4173\
    0 -1;42133 -1;42275 -1;42504 -1;42667 -1;42380 -1;42874 -1;42954 -1;43020 -1;43129 -1;4320\
    5 -1;43270 -1;43323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11264 B13248.123;26692 B13248.124;28033 B13248.71;29275 B13248.101;30147 B13248.72;33228 B1324\
    8.116;33741 B13248.73;34109 B13248.102;34522 B13248.74;33869 B13248.125;35837 B13248.79;37573 \
    B13248.105;37754 B13248.80;40412 B13248.118;40505 B13248.81;40657 B13248.106;40760 B13248.82;3\
    9336 B13248.126;41462 B13248.130;41589 B13248.109;41730 B13248.88;42133 B13248.120;42275 B1324\
    8.89;42504 B13248.110;42667 B13248.90;42380 B13248.127;42874 B13248.95;42954 B13248.113;43020 \
    B13248.96;43129 B13248.122;43205 B13248.97;43270 B13248.114;43323 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-128467) 8388608, degreeTerms% "11262 1;1126\
    4 -1;26692 -1;28033 -1;29275 -1;30147 -1;33228 -1;33741 -1;34109 -1;34522 -1;33869 -1;3583\
    7 -1;37573 -1;37754 -1;40412 -1;40505 -1;40657 -1;40760 -1;39336 -1;41462 -1;41589 -1;4173\
    0 -1;42133 -1;42275 -1;42504 -1;42667 -1;42380 -1;42874 -1;42954 -1;43020 -1;43129 -1;4320\
    5 -1;43270 -1;43323 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11262 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-157627) 8388608, degreeTerms% "11262 1;1126\
    3 -1;34864 -1;35088 -1;35296 -1;35536 -1;35912 -1;36217 -1;36286 -1;36516 -1;39336 -2;4146\
    2 -2;41589 -2;41730 -2;42133 -2;42275 -2;42504 -2;42667 -2;42380 -1;42874 -1;42954 -1;4302\
    0 -1;43129 -1;43205 -1;43270 -1;43323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11263 B13248.66;34864 B13248.128;35088 B13248.83;35296 B13248.107;35536 B13248.84;35912 B13248\
    .119;36217 B13248.85;36286 B13248.108;36516 B13248.86;39336 B13248.126;41462 B13248.130;41589 \
    B13248.109;41730 B13248.88;42133 B13248.120;42275 B13248.89;42504 B13248.110;42667 B13248.90;3\
    9336 B13248.129;41462 B13248.131;41589 B13248.111;41730 B13248.92;42133 B13248.121;42275 B1324\
    8.93;42504 B13248.112;42667 B13248.94;42380 B13248.127;42874 B13248.95;42954 B13248.113;43020 \
    B13248.96;43129 B13248.122;43205 B13248.97;43270 B13248.114;43323 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11268 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1047625) 67108864, degreeTerms% "11268 1;11\
    274 -1;19295 -1;20722 -1;21231 -1;21445 -1;28032 -1;30146 -1;33742 -1;34523 -1;28034 -1;30\
    148 -1;33744 -1;34524 -1;35827 -1;37752 -1;40506 -1;40761 -1;35091 -1;35538 -1;36220 -1;36\
    519 -1;41463 -1;41731 -1;42276 -1;42668 -1;41464 -1;41732 -1;42277 -1;42669 -1;42875 -1;43\
    021 -1;43206 -1;43324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11274 B13248.66;19295 B13248.67;20722 B13248.68;21231 B13248.69;21445 B13248.70;28032 B13248.7\
    1;30146 B13248.72;33742 B13248.73;34523 B13248.74;28034 B13248.75;30148 B13248.76;33744 B13248\
    .77;34524 B13248.78;35827 B13248.79;37752 B13248.80;40506 B13248.81;40761 B13248.82;35091 B132\
    48.83;35538 B13248.84;36220 B13248.85;36519 B13248.86;41463 B13248.87;41731 B13248.88;42276 B1\
    3248.89;42668 B13248.90;41464 B13248.91;41732 B13248.92;42277 B13248.132;42669 B13248.94;4287\
    5 B13248.133;43021 B13248.96;43206 B13248.97;43324 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11268 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-443261) 33554432, degreeTerms% "11268 1;11273 -\
    1;19765 -1;20722 -1;21305 -1;21445 -1;29274 -1;30146 -1;34110 -1;34523 -1;29276 -1;30148 -1;34\
    111 -1;34524 -1;37572 -1;37752 -1;40658 -1;40761 -1;35298 -1;35538 -1;36288 -1;36519 -1;41590 \
    -1;41731 -1;42505 -1;42668 -1;41591 -1;41732 -1;42506 -1;42669 -1;42955 -1;43021 -1;43271 -1;4\
    3324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11273 B13248.66;19765 B13248.99;20722 B13248.68;21305 B13248.100;21445 B13248.70;29274 B13248.\
    101;30146 B13248.72;34110 B13248.102;34523 B13248.74;29276 B13248.103;30148 B13248.76;34111 B1\
    3248.104;34524 B13248.78;37572 B13248.105;37752 B13248.80;40658 B13248.106;40761 B13248.82;352\
    98 B13248.107;35538 B13248.84;36288 B13248.108;36519 B13248.86;41590 B13248.109;41731 B13248.8\
    8;42505 B13248.110;42668 B13248.90;41591 B13248.111;41732 B13248.92;42506 B13248.112;42669 B13\
    248.94;42955 B13248.113;43021 B13248.96;43271 B13248.114;43324 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11268 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1692693) 67108864, degreeTerms% "11268 1;11\
    272 -1;20978 -1;21231 -1;21305 -1;21445 -1;33229 -1;33742 -1;34110 -1;34523 -1;33230 -1;33\
    744 -1;34111 -1;34524 -1;40413 -1;40506 -1;40658 -1;40761 -1;35938 -1;36220 -1;36288 -1;36\
    519 -1;42134 -1;42276 -1;42505 -1;42668 -1;42136 -1;42277 -1;42506 -1;42669 -1;43130 -1;43\
    206 -1;43271 -1;43324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11272 B13248.66;20978 B13248.115;21231 B13248.69;21305 B13248.100;21445 B13248.70;33229 B13248\
    .116;33742 B13248.73;34110 B13248.102;34523 B13248.74;33230 B13248.117;33744 B13248.77;34111 B\
    13248.104;34524 B13248.78;40413 B13248.118;40506 B13248.81;40658 B13248.106;40761 B13248.82;35\
    938 B13248.119;36220 B13248.85;36288 B13248.108;36519 B13248.86;42134 B13248.120;42276 B13248.\
    89;42505 B13248.110;42668 B13248.90;42136 B13248.121;42277 B13248.132;42506 B13248.112;42669 B\
    13248.94;43130 B13248.122;43206 B13248.97;43271 B13248.114;43324 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11268 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1266853) 67108864, degreeTerms% "11268 1;1\
    1271 -1;26656 -1;28032 -1;29274 -1;30146 -1;33229 -1;33742 -1;34110 -1;34523 -1;33839 -1;3\
    5827 -1;37572 -1;37752 -1;40413 -1;40506 -1;40658 -1;40761 -1;39275 -1;41463 -1;41590 -1;4\
    1731 -1;42134 -1;42276 -1;42505 -1;42668 -1;42343 -1;42875 -1;42955 -1;43021 -1;43130 -1;4\
    3206 -1;43271 -1;43324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11271 B13248.66;26656 B13248.124;28032 B13248.71;29274 B13248.101;30146 B13248.72;33229 B13248\
    .116;33742 B13248.73;34110 B13248.102;34523 B13248.74;33839 B13248.125;35827 B13248.79;37572 B\
    13248.105;37752 B13248.80;40413 B13248.118;40506 B13248.81;40658 B13248.106;40761 B13248.82;39\
    275 B13248.126;41463 B13248.87;41590 B13248.109;41731 B13248.88;42134 B13248.120;42276 B13248.\
    89;42505 B13248.110;42668 B13248.90;42343 B13248.127;42875 B13248.133;42955 B13248.113;43021 B\
    13248.96;43130 B13248.122;43206 B13248.97;43271 B13248.114;43324 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11268 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1038437) 67108864, degreeTerms% "11268 1;1\
    1270 -1;26691 -1;28034 -1;29276 -1;30148 -1;33230 -1;33744 -1;34111 -1;34524 -1;33839 -1;3\
    5827 -1;37572 -1;37752 -1;40413 -1;40506 -1;40658 -1;40761 -1;39331 -1;41464 -1;41591 -1;4\
    1732 -1;42136 -1;42277 -1;42506 -1;42669 -1;42343 -1;42875 -1;42955 -1;43021 -1;43130 -1;4\
    3206 -1;43271 -1;43324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11270 B13248.66;26691 B13248.134;28034 B13248.75;29276 B13248.103;30148 B13248.76;33230 B13248\
    .117;33744 B13248.77;34111 B13248.104;34524 B13248.78;33839 B13248.125;35827 B13248.79;37572 B\
    13248.105;37752 B13248.80;40413 B13248.118;40506 B13248.81;40658 B13248.106;40761 B13248.82;39\
    331 B13248.129;41464 B13248.91;41591 B13248.111;41732 B13248.92;42136 B13248.121;42277 B13248.\
    132;42506 B13248.112;42669 B13248.94;42343 B13248.127;42875 B13248.133;42955 B13248.113;43021 \
    B13248.96;43130 B13248.122;43206 B13248.97;43271 B13248.114;43324 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11268 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-470725) 33554432, degreeTerms% "11268 1;11\
    269 -1;34866 -1;35091 -1;35298 -1;35538 -1;35938 -1;36220 -1;36288 -1;36519 -1;39275 -1;41\
    463 -1;41590 -1;41731 -1;42134 -1;42276 -1;42505 -1;42668 -1;39331 -1;41464 -1;41591 -1;41\
    732 -1;42136 -1;42277 -1;42506 -1;42669 -1;42343 -1;42875 -1;42955 -1;43021 -1;43130 -1;43\
    206 -1;43271 -1;43324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11269 B13248.66;34866 B13248.128;35091 B13248.83;35298 B13248.107;35538 B13248.84;35938 B13248\
    .119;36220 B13248.85;36288 B13248.108;36519 B13248.86;39275 B13248.126;41463 B13248.87;41590 B\
    13248.109;41731 B13248.88;42134 B13248.120;42276 B13248.89;42505 B13248.110;42668 B13248.90;39\
    331 B13248.129;41464 B13248.91;41591 B13248.111;41732 B13248.92;42136 B13248.121;42277 B13248.\
    132;42506 B13248.112;42669 B13248.94;42343 B13248.127;42875 B13248.133;42955 B13248.113;43021 \
    B13248.96;43130 B13248.122;43206 B13248.97;43271 B13248.114;43324 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11275 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-445629) 67108864, degreeTerms% "11275 1;11280 \
    -1;19296 -1;20723 -1;21233 -1;21446 -1;28036 -2;30150 -2;33745 -2;34525 -2;35836 -1;37755 -1;4\
    0507 -1;40762 -1;35089 -1;35537 -1;36219 -1;36518 -1;41464 -2;41733 -2;42277 -2;42670 -2;4287\
    6 -1;43022 -1;43207 -1;43325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11280 B13248.66;19296 B13248.67;20723 B13248.68;21233 B13248.69;21446 B13248.70;28036 B13248.7\
    1;30150 B13248.72;33745 B13248.73;34525 B13248.74;28036 B13248.75;30150 B13248.76;33745 B13248\
    .77;34525 B13248.78;35836 B13248.79;37755 B13248.80;40507 B13248.81;40762 B13248.82;35089 B132\
    48.83;35537 B13248.84;36219 B13248.85;36518 B13248.86;41464 B13248.130;41733 B13248.88;42277 B\
    13248.89;42670 B13248.90;41464 B13248.131;41733 B13248.92;42277 B13248.93;42670 B13248.94;4287\
    6 B13248.95;43022 B13248.96;43207 B13248.97;43325 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11275 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (128675) 67108864, degreeTerms% "11275 1;11279 -\
    1;19766 -1;20723 -1;21306 -1;21446 -1;29277 -2;30150 -2;34112 -2;34525 -2;37574 -1;37755 -1;40\
    659 -1;40762 -1;35297 -1;35537 -1;36287 -1;36518 -1;41592 -2;41733 -2;42507 -2;42670 -2;42956 \
    -1;43022 -1;43272 -1;43325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11279 B13248.66;19766 B13248.99;20723 B13248.68;21306 B13248.100;21446 B13248.70;29277 B13248.\
    101;30150 B13248.72;34112 B13248.102;34525 B13248.74;29277 B13248.103;30150 B13248.76;34112 B1\
    3248.104;34525 B13248.78;37574 B13248.105;37755 B13248.80;40659 B13248.106;40762 B13248.82;352\
    97 B13248.107;35537 B13248.84;36287 B13248.108;36518 B13248.86;41592 B13248.109;41733 B13248.8\
    8;42507 B13248.110;42670 B13248.90;41592 B13248.111;41733 B13248.92;42507 B13248.112;42670 B13\
    248.94;42956 B13248.113;43022 B13248.96;43272 B13248.114;43325 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11275 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-724659) 67108864, degreeTerms% "11275 1;11278 \
    -1;20979 -1;21233 -1;21306 -1;21446 -1;33231 -2;33745 -2;34112 -2;34525 -2;40414 -1;40507 -1;4\
    0659 -1;40762 -1;35937 -1;36219 -1;36287 -1;36518 -1;42135 -2;42277 -2;42507 -2;42670 -2;4313\
    1 -1;43207 -1;43272 -1;43325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11278 B13248.66;20979 B13248.115;21233 B13248.69;21306 B13248.100;21446 B13248.70;33231 B13248\
    .116;33745 B13248.73;34112 B13248.102;34525 B13248.74;33231 B13248.117;33745 B13248.77;34112 B\
    13248.104;34525 B13248.78;40414 B13248.118;40507 B13248.81;40659 B13248.106;40762 B13248.82;35\
    937 B13248.119;36219 B13248.85;36287 B13248.108;36518 B13248.86;42135 B13248.120;42277 B13248.\
    89;42507 B13248.110;42670 B13248.90;42135 B13248.121;42277 B13248.93;42507 B13248.112;42670 B1\
    3248.94;43131 B13248.122;43207 B13248.97;43272 B13248.114;43325 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13280


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11275 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-768679) 67108864, degreeTerms% "11275 1;11277 -\
    1;26693 -1;28036 -1;29277 -1;30150 -1;33231 -1;33745 -1;34112 -1;34525 -1;33868 -1;35836 -1;37\
    574 -1;37755 -1;40414 -1;40507 -1;40659 -1;40762 -1;39313 -1;41464 -1;41592 -1;41733 -1;42135 \
    -1;42277 -1;42507 -1;42670 -1;42375 -1;42876 -1;42956 -1;43022 -1;43131 -1;43207 -1;43272 -1;4\
    3325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11277 B13248.123;26693 B13248.124;28036 B13248.71;29277 B13248.101;30150 B13248.72;33231 B1324\
    8.116;33745 B13248.73;34112 B13248.102;34525 B13248.74;33868 B13248.125;35836 B13248.79;37574 \
    B13248.105;37755 B13248.80;40414 B13248.118;40507 B13248.81;40659 B13248.106;40762 B13248.82;3\
    9313 B13248.126;41464 B13248.130;41592 B13248.109;41733 B13248.88;42135 B13248.120;42277 B1324\
    8.89;42507 B13248.110;42670 B13248.90;42375 B13248.127;42876 B13248.95;42956 B13248.113;43022 \
    B13248.96;43131 B13248.122;43207 B13248.97;43272 B13248.114;43325 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-768679) 67108864, degreeTerms% "11275 1;11277 -\
    1;26693 -1;28036 -1;29277 -1;30150 -1;33231 -1;33745 -1;34112 -1;34525 -1;33868 -1;35836 -1;37\
    574 -1;37755 -1;40414 -1;40507 -1;40659 -1;40762 -1;39313 -1;41464 -1;41592 -1;41733 -1;42135 \
    -1;42277 -1;42507 -1;42670 -1;42375 -1;42876 -1;42956 -1;43022 -1;43131 -1;43207 -1;43272 -1;4\
    3325 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11275 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1041089) 67108864, degreeTerms% "11275 1;11276 \
    -1;34865 -1;35089 -1;35297 -1;35537 -1;35937 -1;36219 -1;36287 -1;36518 -1;39313 -2;41464 -2;4\
    1592 -2;41733 -2;42135 -2;42277 -2;42507 -2;42670 -2;42375 -1;42876 -1;42956 -1;43022 -1;4313\
    1 -1;43207 -1;43272 -1;43325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11276 B13248.66;34865 B13248.128;35089 B13248.83;35297 B13248.107;35537 B13248.84;35937 B13248\
    .119;36219 B13248.85;36287 B13248.108;36518 B13248.86;39313 B13248.126;41464 B13248.130;41592 \
    B13248.109;41733 B13248.88;42135 B13248.120;42277 B13248.89;42507 B13248.110;42670 B13248.90;3\
    9313 B13248.129;41464 B13248.131;41592 B13248.111;41733 B13248.92;42135 B13248.121;42277 B1324\
    8.93;42507 B13248.112;42670 B13248.94;42375 B13248.127;42876 B13248.95;42956 B13248.113;43022 \
    B13248.96;43131 B13248.122;43207 B13248.97;43272 B13248.114;43325 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11281 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-312781) 16777216, degreeTerms% "11281 1;11287 -\
    1;19298 -1;20724 -1;21234 -1;21447 -1;28037 -1;30151 -1;33746 -1;34526 -1;28038 -1;30152 -1;33\
    747 -1;34527 -1;35838 -1;37756 -1;40508 -1;40764 -1;35093 -1;35540 -1;36222 -1;36522 -1;41465 \
    -1;41735 -1;42278 -1;42672 -1;41466 -1;41736 -1;42279 -1;42673 -1;42877 -1;43024 -1;43211 -1;4\
    3330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11287 B13248.66;19298 B13248.67;20724 B13248.68;21234 B13248.69;21447 B13248.70;28037 B13248.7\
    1;30151 B13248.72;33746 B13248.73;34526 B13248.74;28038 B13248.75;30152 B13248.76;33747 B13248\
    .77;34527 B13248.78;35838 B13248.79;37756 B13248.80;40508 B13248.81;40764 B13248.82;35093 B132\
    48.83;35540 B13248.84;36222 B13248.85;36522 B13248.86;41465 B13248.87;41735 B13248.88;42278 B1\
    3248.89;42672 B13248.90;41466 B13248.91;41736 B13248.92;42279 B13248.132;42673 B13248.94;4287\
    7 B13248.95;43024 B13248.96;43211 B13248.97;43330 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11281 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-148575) 16777216, degreeTerms% "11281 1;11286 -\
    1;19761 -1;20724 -1;21301 -1;21447 -1;29270 -1;30151 -1;34105 -1;34526 -1;29271 -1;30152 -1;34\
    107 -1;34527 -1;37572 -1;37756 -1;40658 -1;40764 -1;35295 -1;35540 -1;36285 -1;36522 -1;41590 \
    -1;41735 -1;42505 -1;42672 -1;41592 -1;41736 -1;42507 -1;42673 -1;42958 -1;43024 -1;43277 -1;4\
    3330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11286 B13248.66;19761 B13248.99;20724 B13248.68;21301 B13248.100;21447 B13248.70;29270 B13248.\
    101;30151 B13248.72;34105 B13248.102;34526 B13248.74;29271 B13248.103;30152 B13248.76;34107 B1\
    3248.104;34527 B13248.78;37572 B13248.135;37756 B13248.80;40658 B13248.136;40764 B13248.82;352\
    95 B13248.107;35540 B13248.84;36285 B13248.108;36522 B13248.86;41590 B13248.137;41735 B13248.8\
    8;42505 B13248.138;42672 B13248.90;41592 B13248.139;41736 B13248.92;42507 B13248.140;42673 B13\
    248.94;42958 B13248.113;43024 B13248.96;43277 B13248.114;43330 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11281 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-579595) 67108864, degreeTerms% "11281 1;11285 -\
    1;20980 -1;21234 -1;21301 -1;21447 -1;33232 -1;33746 -1;34105 -1;34526 -1;33233 -1;33747 -1;34\
    107 -1;34527 -1;40415 -1;40508 -1;40658 -1;40764 -1;35940 -1;36222 -1;36285 -1;36522 -1;42137 \
    -1;42278 -1;42505 -1;42672 -1;42139 -1;42279 -1;42507 -1;42673 -1;43135 -1;43211 -1;43277 -1;4\
    3330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11285 B13248.66;20980 B13248.115;21234 B13248.69;21301 B13248.100;21447 B13248.70;33232 B13248\
    .116;33746 B13248.73;34105 B13248.102;34526 B13248.74;33233 B13248.117;33747 B13248.77;34107 B\
    13248.104;34527 B13248.78;40415 B13248.118;40508 B13248.81;40658 B13248.136;40764 B13248.82;35\
    940 B13248.119;36222 B13248.85;36285 B13248.108;36522 B13248.86;42137 B13248.120;42278 B13248.\
    89;42505 B13248.138;42672 B13248.90;42139 B13248.121;42279 B13248.132;42507 B13248.140;42673 B\
    13248.94;43135 B13248.122;43211 B13248.97;43277 B13248.114;43330 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11281 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-895589) 67108864, degreeTerms% "11281 1;11284 -\
    1;26666 -1;28037 -1;29270 -1;30151 -1;33232 -1;33746 -1;34105 -1;34526 -1;33849 -1;35838 -1;37\
    572 -1;37756 -1;40415 -1;40508 -1;40658 -1;40764 -1;39286 -1;41465 -1;41590 -1;41735 -1;42137 \
    -1;42278 -1;42505 -1;42672 -1;42354 -1;42877 -1;42958 -1;43024 -1;43135 -1;43211 -1;43277 -1;4\
    3330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11284 B13248.66;26666 B13248.124;28037 B13248.71;29270 B13248.101;30151 B13248.72;33232 B13248\
    .116;33746 B13248.73;34105 B13248.102;34526 B13248.74;33849 B13248.125;35838 B13248.79;37572 B\
    13248.135;37756 B13248.80;40415 B13248.118;40508 B13248.81;40658 B13248.136;40764 B13248.82;39\
    286 B13248.126;41465 B13248.87;41590 B13248.137;41735 B13248.88;42137 B13248.120;42278 B13248.\
    89;42505 B13248.138;42672 B13248.90;42354 B13248.127;42877 B13248.95;42958 B13248.113;43024 B1\
    3248.96;43135 B13248.122;43211 B13248.97;43277 B13248.114;43330 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11281 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1434069) 67108864, degreeTerms% "11281 1;11\
    283 -1;26694 -1;28038 -1;29271 -1;30152 -1;33233 -1;33747 -1;34107 -1;34527 -1;33849 -1;35\
    838 -1;37572 -1;37756 -1;40415 -1;40508 -1;40658 -1;40764 -1;39337 -1;41466 -1;41592 -1;41\
    736 -1;42139 -1;42279 -1;42507 -1;42673 -1;42354 -1;42877 -1;42958 -1;43024 -1;43135 -1;43\
    211 -1;43277 -1;43330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11283 B13248.66;26694 B13248.134;28038 B13248.75;29271 B13248.103;30152 B13248.76;33233 B13248\
    .117;33747 B13248.77;34107 B13248.104;34527 B13248.78;33849 B13248.125;35838 B13248.79;37572 B\
    13248.135;37756 B13248.80;40415 B13248.118;40508 B13248.81;40658 B13248.136;40764 B13248.82;39\
    337 B13248.129;41466 B13248.91;41592 B13248.139;41736 B13248.92;42139 B13248.121;42279 B13248.\
    132;42507 B13248.140;42673 B13248.94;42354 B13248.127;42877 B13248.95;42958 B13248.113;43024 B\
    13248.96;43135 B13248.122;43211 B13248.97;43277 B13248.114;43330 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11281 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-112101) 8388608, degreeTerms% "11281 1;1128\
    2 -1;34868 -1;35093 -1;35295 -1;35540 -1;35940 -1;36222 -1;36285 -1;36522 -1;39286 -1;4146\
    5 -1;41590 -1;41735 -1;42137 -1;42278 -1;42505 -1;42672 -1;39337 -1;41466 -1;41592 -1;4173\
    6 -1;42139 -1;42279 -1;42507 -1;42673 -1;42354 -1;42877 -1;42958 -1;43024 -1;43135 -1;4321\
    1 -1;43277 -1;43330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11282 B13248.66;34868 B13248.128;35093 B13248.83;35295 B13248.107;35540 B13248.84;35940 B13248\
    .119;36222 B13248.85;36285 B13248.108;36522 B13248.86;39286 B13248.126;41465 B13248.87;41590 B\
    13248.137;41735 B13248.88;42137 B13248.120;42278 B13248.89;42505 B13248.138;42672 B13248.90;39\
    337 B13248.129;41466 B13248.91;41592 B13248.139;41736 B13248.92;42139 B13248.121;42279 B13248.\
    132;42507 B13248.140;42673 B13248.94;42354 B13248.127;42877 B13248.95;42958 B13248.113;43024 B\
    13248.96;43135 B13248.122;43211 B13248.97;43277 B13248.114;43330 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11288 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-14927) 16777216, degreeTerms% "11288 1;1129\
    3 -1;19299 -1;20725 -1;21235 -1;21448 -1;28039 -2;30154 -2;33748 -2;34528 -2;35840 -1;3775\
    8 -1;40509 -1;40765 -1;35092 -1;35539 -1;36221 -1;36521 -1;41466 -2;41737 -2;42279 -2;4267\
    4 -2;42878 -1;43025 -1;43212 -1;43331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11293 B13248.66;19299 B13248.67;20725 B13248.68;21235 B13248.69;21448 B13248.70;28039 B13248.7\
    1;30154 B13248.72;33748 B13248.73;34528 B13248.74;28039 B13248.75;30154 B13248.76;33748 B13248\
    .77;34528 B13248.78;35840 B13248.79;37758 B13248.80;40509 B13248.81;40765 B13248.82;35092 B132\
    48.83;35539 B13248.84;36221 B13248.85;36521 B13248.86;41466 B13248.130;41737 B13248.88;42279 B\
    13248.89;42674 B13248.90;41466 B13248.131;41737 B13248.92;42279 B13248.93;42674 B13248.94;4287\
    8 B13248.95;43025 B13248.96;43212 B13248.97;43331 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11288 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-767917) 67108864, degreeTerms% "11288 1;11292 \
    -1;19762 -1;20725 -1;21303 -1;21448 -1;29273 -2;30154 -2;34108 -2;34528 -2;37574 -1;37758 -1;4\
    0659 -1;40765 -1;35293 -1;35539 -1;36284 -1;36521 -1;41591 -2;41737 -2;42506 -2;42674 -2;4295\
    9 -1;43025 -1;43278 -1;43331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11292 B13248.66;19762 B13248.99;20725 B13248.68;21303 B13248.100;21448 B13248.70;29273 B13248.\
    101;30154 B13248.72;34108 B13248.102;34528 B13248.74;29273 B13248.103;30154 B13248.76;34108 B1\
    3248.104;34528 B13248.78;37574 B13248.135;37758 B13248.80;40659 B13248.136;40765 B13248.82;352\
    93 B13248.107;35539 B13248.84;36284 B13248.108;36521 B13248.86;41591 B13248.137;41737 B13248.8\
    8;42506 B13248.138;42674 B13248.90;41591 B13248.139;41737 B13248.92;42506 B13248.140;42674 B13\
    248.94;42959 B13248.113;43025 B13248.96;43278 B13248.114;43331 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11288 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-314243) 33554432, degreeTerms% "11288 1;11291 \
    -1;20981 -1;21235 -1;21303 -1;21448 -1;33234 -2;33748 -2;34108 -2;34528 -2;40416 -1;40509 -1;4\
    0659 -1;40765 -1;35939 -1;36221 -1;36284 -1;36521 -1;42138 -2;42279 -2;42506 -2;42674 -2;4313\
    6 -1;43212 -1;43278 -1;43331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11291 B13248.66;20981 B13248.115;21235 B13248.69;21303 B13248.100;21448 B13248.70;33234 B13248\
    .116;33748 B13248.73;34108 B13248.102;34528 B13248.74;33234 B13248.117;33748 B13248.77;34108 B\
    13248.104;34528 B13248.78;40416 B13248.118;40509 B13248.81;40659 B13248.136;40765 B13248.82;35\
    939 B13248.119;36221 B13248.85;36284 B13248.108;36521 B13248.86;42138 B13248.120;42279 B13248.\
    89;42506 B13248.138;42674 B13248.90;42138 B13248.121;42279 B13248.93;42506 B13248.140;42674 B1\
    3248.94;43136 B13248.122;43212 B13248.97;43278 B13248.114;43331 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11288 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-478969) 67108864, degreeTerms% "11288 1;11\
    290 -1;26695 -1;28039 -1;29273 -1;30154 -1;33234 -1;33748 -1;34108 -1;34528 -1;33870 -1;35\
    840 -1;37574 -1;37758 -1;40416 -1;40509 -1;40659 -1;40765 -1;39320 -1;41466 -1;41591 -1;41\
    737 -1;42138 -1;42279 -1;42506 -1;42674 -1;42381 -1;42878 -1;42959 -1;43025 -1;43136 -1;43\
    212 -1;43278 -1;43331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11290 B13248.123;26695 B13248.124;28039 B13248.71;29273 B13248.101;30154 B13248.72;33234 B1324\
    8.116;33748 B13248.73;34108 B13248.102;34528 B13248.74;33870 B13248.125;35840 B13248.79;37574 \
    B13248.135;37758 B13248.80;40416 B13248.118;40509 B13248.81;40659 B13248.136;40765 B13248.82;3\
    9320 B13248.126;41466 B13248.130;41591 B13248.137;41737 B13248.88;42138 B13248.120;42279 B1324\
    8.89;42506 B13248.138;42674 B13248.90;42381 B13248.127;42878 B13248.95;42959 B13248.113;43025 \
    B13248.96;43136 B13248.122;43212 B13248.97;43278 B13248.114;43331 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-478969) 67108864, degreeTerms% "11288 1;11\
    290 -1;26695 -1;28039 -1;29273 -1;30154 -1;33234 -1;33748 -1;34108 -1;34528 -1;33870 -1;35\
    840 -1;37574 -1;37758 -1;40416 -1;40509 -1;40659 -1;40765 -1;39320 -1;41466 -1;41591 -1;41\
    737 -1;42138 -1;42279 -1;42506 -1;42674 -1;42381 -1;42878 -1;42959 -1;43025 -1;43136 -1;43\
    212 -1;43278 -1;43331 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11288 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-171639) 16777216, degreeTerms% "11288 1;11289 \
    -1;34867 -1;35092 -1;35293 -1;35539 -1;35939 -1;36221 -1;36284 -1;36521 -1;39320 -2;41466 -2;4\
    1591 -2;41737 -2;42138 -2;42279 -2;42506 -2;42674 -2;42381 -1;42878 -1;42959 -1;43025 -1;4313\
    6 -1;43212 -1;43278 -1;43331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11289 B13248.66;34867 B13248.128;35092 B13248.83;35293 B13248.107;35539 B13248.84;35939 B13248\
    .119;36221 B13248.85;36284 B13248.108;36521 B13248.86;39320 B13248.126;41466 B13248.130;41591 \
    B13248.137;41737 B13248.88;42138 B13248.120;42279 B13248.89;42506 B13248.138;42674 B13248.90;3\
    9320 B13248.129;41466 B13248.131;41591 B13248.139;41737 B13248.92;42138 B13248.121;42279 B1324\
    8.93;42506 B13248.140;42674 B13248.94;42381 B13248.127;42878 B13248.95;42959 B13248.113;43025 \
    B13248.96;43136 B13248.122;43212 B13248.97;43278 B13248.114;43331 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11294 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1067657) 67108864, degreeTerms% "11294 1;1\
    1300 -1;19300 -1;20726 -1;21236 -1;21449 -1;28040 -1;30155 -1;33749 -1;34529 -1;28042 -1;3\
    0157 -1;33751 -1;34530 -1;35839 -1;37760 -1;40511 -1;40768 -1;35094 -1;35541 -1;36224 -1;3\
    6524 -1;41467 -1;41740 -1;42281 -1;42678 -1;41468 -1;41741 -1;42282 -1;42679 -1;42881 -1;4\
    3028 -1;43213 -1;43332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11300 B13248.66;19300 B13248.67;20726 B13248.68;21236 B13248.69;21449 B13248.70;28040 B13248.7\
    1;30155 B13248.72;33749 B13248.73;34529 B13248.74;28042 B13248.75;30157 B13248.76;33751 B13248\
    .77;34530 B13248.78;35839 B13248.79;37760 B13248.80;40511 B13248.81;40768 B13248.82;35094 B132\
    48.83;35541 B13248.84;36224 B13248.85;36524 B13248.86;41467 B13248.130;41740 B13248.88;42281 B\
    13248.89;42678 B13248.90;41468 B13248.131;41741 B13248.92;42282 B13248.93;42679 B13248.94;4288\
    1 B13248.95;43028 B13248.96;43213 B13248.97;43332 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13296


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11294 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1279663) 67108864, degreeTerms% "11294 1;11\
    299 -1;19767 -1;20726 -1;21307 -1;21449 -1;29278 -1;30155 -1;34113 -1;34529 -1;29280 -1;30\
    157 -1;34115 -1;34530 -1;37575 -1;37760 -1;40661 -1;40768 -1;35299 -1;35541 -1;36290 -1;36\
    524 -1;41593 -1;41740 -1;42509 -1;42678 -1;41594 -1;41741 -1;42510 -1;42679 -1;42962 -1;43\
    028 -1;43279 -1;43332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11299 B13248.66;19767 B13248.99;20726 B13248.68;21307 B13248.100;21449 B13248.70;29278 B13248.\
    101;30155 B13248.72;34113 B13248.102;34529 B13248.74;29280 B13248.103;30157 B13248.76;34115 B1\
    3248.104;34530 B13248.78;37575 B13248.135;37760 B13248.80;40661 B13248.136;40768 B13248.82;352\
    99 B13248.107;35541 B13248.84;36290 B13248.108;36524 B13248.86;41593 B13248.137;41740 B13248.8\
    8;42509 B13248.138;42678 B13248.90;41594 B13248.139;41741 B13248.92;42510 B13248.140;42679 B13\
    248.94;42962 B13248.113;43028 B13248.96;43279 B13248.114;43332 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11294 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1776847) 67108864, degreeTerms% "11294 1;11\
    298 -1;20964 -1;21236 -1;21307 -1;21449 -1;33235 -1;33749 -1;34113 -1;34529 -1;33237 -1;33\
    751 -1;34115 -1;34530 -1;40418 -1;40511 -1;40661 -1;40768 -1;35928 -1;36224 -1;36290 -1;36\
    524 -1;42141 -1;42281 -1;42509 -1;42678 -1;42142 -1;42282 -1;42510 -1;42679 -1;43137 -1;43\
    213 -1;43279 -1;43332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11298 B13248.66;20964 B13248.115;21236 B13248.69;21307 B13248.100;21449 B13248.70;33235 B13248\
    .116;33749 B13248.73;34113 B13248.102;34529 B13248.74;33237 B13248.117;33751 B13248.77;34115 B\
    13248.104;34530 B13248.78;40418 B13248.118;40511 B13248.81;40661 B13248.136;40768 B13248.82;35\
    928 B13248.119;36224 B13248.85;36290 B13248.108;36524 B13248.86;42141 B13248.120;42281 B13248.\
    89;42509 B13248.138;42678 B13248.90;42142 B13248.121;42282 B13248.93;42510 B13248.140;42679 B1\
    3248.94;43137 B13248.122;43213 B13248.97;43279 B13248.114;43332 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11294 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1386439) 67108864, degreeTerms% "11294 1;11\
    297 -1;26675 -1;28040 -1;29278 -1;30155 -1;33235 -1;33749 -1;34113 -1;34529 -1;33857 -1;35\
    839 -1;37575 -1;37760 -1;40418 -1;40511 -1;40661 -1;40768 -1;39296 -1;41467 -1;41593 -1;41\
    740 -1;42141 -1;42281 -1;42509 -1;42678 -1;42370 -1;42881 -1;42962 -1;43028 -1;43137 -1;43\
    213 -1;43279 -1;43332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11297 B13248.66;26675 B13248.124;28040 B13248.71;29278 B13248.101;30155 B13248.72;33235 B13248\
    .116;33749 B13248.73;34113 B13248.102;34529 B13248.74;33857 B13248.125;35839 B13248.79;37575 B\
    13248.135;37760 B13248.80;40418 B13248.118;40511 B13248.81;40661 B13248.136;40768 B13248.82;39\
    296 B13248.126;41467 B13248.130;41593 B13248.137;41740 B13248.88;42141 B13248.120;42281 B13248\
    .89;42509 B13248.138;42678 B13248.90;42370 B13248.127;42881 B13248.95;42962 B13248.113;43028 B\
    13248.96;43137 B13248.122;43213 B13248.97;43279 B13248.114;43332 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11294 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-900869) 33554432, degreeTerms% "11294 1;11296 -\
    1;26696 -1;28042 -1;29280 -1;30157 -1;33237 -1;33751 -1;34115 -1;34530 -1;33857 -1;35839 -1;37\
    575 -1;37760 -1;40418 -1;40511 -1;40661 -1;40768 -1;39338 -1;41468 -1;41594 -1;41741 -1;42142 \
    -1;42282 -1;42510 -1;42679 -1;42370 -1;42881 -1;42962 -1;43028 -1;43137 -1;43213 -1;43279 -1;4\
    3332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11296 B13248.66;26696 B13248.134;28042 B13248.75;29280 B13248.103;30157 B13248.76;33237 B13248\
    .117;33751 B13248.77;34115 B13248.104;34530 B13248.78;33857 B13248.125;35839 B13248.79;37575 B\
    13248.135;37760 B13248.80;40418 B13248.118;40511 B13248.81;40661 B13248.136;40768 B13248.82;39\
    338 B13248.129;41468 B13248.131;41594 B13248.139;41741 B13248.92;42142 B13248.121;42282 B13248\
    .93;42510 B13248.140;42679 B13248.94;42370 B13248.127;42881 B13248.95;42962 B13248.113;43028 B\
    13248.96;43137 B13248.122;43213 B13248.97;43279 B13248.114;43332 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11294 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1022139) 67108864, degreeTerms% "11294 1;11\
    295 -1;34869 -1;35094 -1;35299 -1;35541 -1;35928 -1;36224 -1;36290 -1;36524 -1;39296 -1;41\
    467 -1;41593 -1;41740 -1;42141 -1;42281 -1;42509 -1;42678 -1;39338 -1;41468 -1;41594 -1;41\
    741 -1;42142 -1;42282 -1;42510 -1;42679 -1;42370 -1;42881 -1;42962 -1;43028 -1;43137 -1;43\
    213 -1;43279 -1;43332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11295 B13248.66;34869 B13248.128;35094 B13248.83;35299 B13248.107;35541 B13248.84;35928 B13248\
    .119;36224 B13248.85;36290 B13248.108;36524 B13248.86;39296 B13248.126;41467 B13248.130;41593 \
    B13248.137;41740 B13248.88;42141 B13248.120;42281 B13248.89;42509 B13248.138;42678 B13248.90;3\
    9338 B13248.129;41468 B13248.131;41594 B13248.139;41741 B13248.92;42142 B13248.121;42282 B1324\
    8.93;42510 B13248.140;42679 B13248.94;42370 B13248.127;42881 B13248.95;42962 B13248.113;43028 \
    B13248.96;43137 B13248.122;43213 B13248.97;43279 B13248.114;43332 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11301 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-367679) 16777216, degreeTerms% "11301 1;11306 -\
    1;19301 -1;20727 -1;21229 -1;21450 -1;28043 -2;30170 -2;33753 -2;34532 -2;35846 -1;37782 -1;40\
    512 -1;40779 -1;35096 -1;35543 -1;36216 -1;36526 -1;41469 -2;41755 -2;42283 -2;42694 -2;42882 \
    -1;43029 -1;43214 -1;43333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11306 B13248.66;19301 B13248.67;20727 B13248.68;21229 B13248.141;21450 B13248.70;28043 B13248.\
    71;30170 B13248.72;33753 B13248.73;34532 B13248.74;28043 B13248.75;30170 B13248.76;33753 B1324\
    8.77;34532 B13248.78;35846 B13248.79;37782 B13248.80;40512 B13248.81;40779 B13248.82;35096 B13\
    248.83;35543 B13248.84;36216 B13248.142;36526 B13248.86;41469 B13248.130;41755 B13248.88;4228\
    3 B13248.89;42694 B13248.90;41469 B13248.131;41755 B13248.92;42283 B13248.93;42694 B13248.94;4\
    2882 B13248.95;43029 B13248.96;43214 B13248.97;43333 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11301 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-76223) 4194304, degreeTerms% "11301 1;1130\
    5 -1;19789 -1;20727 -1;21333 -1;21450 -1;29326 -2;30170 -2;34159 -2;34532 -2;37588 -1;3778\
    2 -1;40662 -1;40779 -1;35325 -1;35543 -1;36319 -1;36526 -1;41595 -2;41755 -2;42511 -2;4269\
    4 -2;42963 -1;43029 -1;43280 -1;43333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11305 B13248.66;19789 B13248.99;20727 B13248.68;21333 B13248.100;21450 B13248.70;29326 B13248.\
    101;30170 B13248.72;34159 B13248.102;34532 B13248.74;29326 B13248.103;30170 B13248.76;34159 B1\
    3248.104;34532 B13248.78;37588 B13248.105;37782 B13248.80;40662 B13248.106;40779 B13248.82;353\
    25 B13248.107;35543 B13248.84;36319 B13248.108;36526 B13248.86;41595 B13248.109;41755 B13248.8\
    8;42511 B13248.110;42694 B13248.90;41595 B13248.111;41755 B13248.92;42511 B13248.112;42694 B13\
    248.94;42963 B13248.113;43029 B13248.96;43280 B13248.114;43333 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11301 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1690271) 67108864, degreeTerms% "11301 1;11304 \
    -1;20953 -1;21229 -1;21333 -1;21450 -1;33239 -2;33753 -2;34159 -2;34532 -2;40420 -1;40512 -1;4\
    0662 -1;40779 -1;35909 -1;36216 -1;36319 -1;36526 -1;42145 -2;42283 -2;42511 -2;42694 -2;4313\
    8 -1;43214 -1;43280 -1;43333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11304 B13248.66;20953 B13248.115;21229 B13248.141;21333 B13248.100;21450 B13248.70;33239 B1324\
    8.116;33753 B13248.73;34159 B13248.102;34532 B13248.74;33239 B13248.117;33753 B13248.77;34159 \
    B13248.104;34532 B13248.78;40420 B13248.118;40512 B13248.81;40662 B13248.106;40779 B13248.82;3\
    5909 B13248.119;36216 B13248.142;36319 B13248.108;36526 B13248.86;42145 B13248.120;42283 B1324\
    8.89;42511 B13248.110;42694 B13248.90;42145 B13248.121;42283 B13248.93;42511 B13248.112;42694 \
    B13248.94;43138 B13248.122;43214 B13248.97;43280 B13248.114;43333 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11301 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1509059) 67108864, degreeTerms% "11301 1;11\
    303 -1;26703 -1;28043 -1;29326 -1;30170 -1;33239 -1;33753 -1;34159 -1;34532 -1;33874 -1;35\
    846 -1;37588 -1;37782 -1;40420 -1;40512 -1;40662 -1;40779 -1;39339 -1;41469 -1;41595 -1;41\
    755 -1;42145 -1;42283 -1;42511 -1;42694 -1;42383 -1;42882 -1;42963 -1;43029 -1;43138 -1;43\
    214 -1;43280 -1;43333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11303 B13248.123;26703 B13248.124;28043 B13248.71;29326 B13248.101;30170 B13248.72;33239 B1324\
    8.116;33753 B13248.73;34159 B13248.102;34532 B13248.74;33874 B13248.125;35846 B13248.79;37588 \
    B13248.105;37782 B13248.80;40420 B13248.118;40512 B13248.81;40662 B13248.106;40779 B13248.82;3\
    9339 B13248.126;41469 B13248.130;41595 B13248.109;41755 B13248.88;42145 B13248.120;42283 B1324\
    8.89;42511 B13248.110;42694 B13248.90;42383 B13248.127;42882 B13248.95;42963 B13248.113;43029 \
    B13248.96;43138 B13248.122;43214 B13248.97;43280 B13248.114;43333 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1509059) 67108864, degreeTerms% "11301 1;11\
    303 -1;26703 -1;28043 -1;29326 -1;30170 -1;33239 -1;33753 -1;34159 -1;34532 -1;33874 -1;35\
    846 -1;37588 -1;37782 -1;40420 -1;40512 -1;40662 -1;40779 -1;39339 -1;41469 -1;41595 -1;41\
    755 -1;42145 -1;42283 -1;42511 -1;42694 -1;42383 -1;42882 -1;42963 -1;43029 -1;43138 -1;43\
    214 -1;43280 -1;43333 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11301 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-404883) 16777216, degreeTerms% "11301 1;11302 \
    -1;34871 -1;35096 -1;35325 -1;35543 -1;35909 -1;36216 -1;36319 -1;36526 -1;39339 -2;41469 -2;4\
    1595 -2;41755 -2;42145 -2;42283 -2;42511 -2;42694 -2;42383 -1;42882 -1;42963 -1;43029 -1;4313\
    8 -1;43214 -1;43280 -1;43333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11302 B13248.66;34871 B13248.128;35096 B13248.83;35325 B13248.107;35543 B13248.84;35909 B\
      13248.119;36216 B13248.142;36319 B13248.108;36526 B13248.86;39339 B13248.126;41469 B1324\
      8.130;41595 B13248.109;41755 B13248.88;42145 B13248.120;42283 B13248.89;42511 B13248.110\
      \x3b42694 B13248.90;39339 B13248.129;41469 B13248.131;41595 B13248.111;41755 B13248.92;4\
      2145 B13248.121;42283 B13248.93;42511 B13248.112;42694 B13248.94;42383 B13248.127;42882 \
      B13248.95;42963 B13248.113;43029 B13248.96;43138 B13248.122;43214 B13248.97;43280 B13248\
      .114;43333 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11307 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-367795) 33554432, degreeTerms% "11307 1;11\
    313 -1;19302 -1;20728 -1;21231 -1;21451 -1;28034 -1;30159 -1;33754 -1;34533 -1;28044 -1;30\
    171 -1;33756 -1;34534 -1;35829 -1;37764 -1;40514 -1;40780 -1;35099 -1;35545 -1;36220 -1;36\
    529 -1;41464 -1;41756 -1;42285 -1;42695 -1;41472 -1;41757 -1;42287 -1;42696 -1;42876 -1;43\
    030 -1;43215 -1;43334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11313 B13248.66;19302 B13248.67;20728 B13248.68;21231 B13248.141;21451 B13248.70;28034 B13248.\
    143;30159 B13248.72;33754 B13248.73;34533 B13248.74;28044 B13248.75;30171 B13248.76;33756 B132\
    48.77;34534 B13248.78;35829 B13248.79;37764 B13248.80;40514 B13248.81;40780 B13248.82;35099 B1\
    3248.83;35545 B13248.84;36220 B13248.142;36529 B13248.86;41464 B13248.144;41756 B13248.88;4228\
    5 B13248.89;42695 B13248.90;41472 B13248.131;41757 B13248.92;42287 B13248.93;42696 B13248.94;4\
    2876 B13248.133;43030 B13248.96;43215 B13248.97;43334 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11307 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-804313) 33554432, degreeTerms% "11307 1;11\
    312 -1;19790 -1;20728 -1;21334 -1;21451 -1;29320 -1;30159 -1;34160 -1;34533 -1;29327 -1;30\
    171 -1;34161 -1;34534 -1;37578 -1;37764 -1;40663 -1;40780 -1;35327 -1;35545 -1;36321 -1;36\
    529 -1;41596 -1;41756 -1;42512 -1;42695 -1;41597 -1;41757 -1;42513 -1;42696 -1;42964 -1;43\
    030 -1;43281 -1;43334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11312 B13248.66;19790 B13248.99;20728 B13248.68;21334 B13248.100;21451 B13248.70;29320 B13248.\
    101;30159 B13248.72;34160 B13248.102;34533 B13248.74;29327 B13248.103;30171 B13248.76;34161 B1\
    3248.104;34534 B13248.78;37578 B13248.105;37764 B13248.80;40663 B13248.106;40780 B13248.82;353\
    27 B13248.107;35545 B13248.84;36321 B13248.108;36529 B13248.86;41596 B13248.109;41756 B13248.8\
    8;42512 B13248.110;42695 B13248.90;41597 B13248.111;41757 B13248.92;42513 B13248.112;42696 B13\
    248.94;42964 B13248.113;43030 B13248.96;43281 B13248.114;43334 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11307 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1131311) 67108864, degreeTerms% "11307 1;1\
    1311 -1;20957 -1;21231 -1;21334 -1;21451 -1;33240 -1;33754 -1;34160 -1;34533 -1;33241 -1;3\
    3756 -1;34161 -1;34534 -1;40421 -1;40514 -1;40663 -1;40780 -1;35914 -1;36220 -1;36321 -1;3\
    6529 -1;42146 -1;42285 -1;42512 -1;42695 -1;42148 -1;42287 -1;42513 -1;42696 -1;43139 -1;4\
    3215 -1;43281 -1;43334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11311 B13248.66;20957 B13248.115;21231 B13248.141;21334 B13248.100;21451 B13248.70;33240 B1324\
    8.116;33754 B13248.73;34160 B13248.102;34533 B13248.74;33241 B13248.117;33756 B13248.77;34161 \
    B13248.104;34534 B13248.78;40421 B13248.118;40514 B13248.81;40663 B13248.106;40780 B13248.82;3\
    5914 B13248.119;36220 B13248.142;36321 B13248.108;36529 B13248.86;42146 B13248.120;42285 B1324\
    8.89;42512 B13248.110;42695 B13248.90;42148 B13248.121;42287 B13248.93;42513 B13248.112;42696 \
    B13248.94;43139 B13248.122;43215 B13248.97;43281 B13248.114;43334 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11307 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-273177) 16777216, degreeTerms% "11307 1;11\
    310 -1;26658 -1;28034 -1;29320 -1;30159 -1;33240 -1;33754 -1;34160 -1;34533 -1;33841 -1;35\
    829 -1;37578 -1;37764 -1;40421 -1;40514 -1;40663 -1;40780 -1;39276 -1;41464 -1;41596 -1;41\
    756 -1;42146 -1;42285 -1;42512 -1;42695 -1;42344 -1;42876 -1;42964 -1;43030 -1;43139 -1;43\
    215 -1;43281 -1;43334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11310 B13248.66;26658 B13248.124;28034 B13248.143;29320 B13248.101;30159 B13248.72;33240 B1324\
    8.116;33754 B13248.73;34160 B13248.102;34533 B13248.74;33841 B13248.125;35829 B13248.79;37578 \
    B13248.105;37764 B13248.80;40421 B13248.118;40514 B13248.81;40663 B13248.106;40780 B13248.82;3\
    9276 B13248.126;41464 B13248.144;41596 B13248.109;41756 B13248.88;42146 B13248.120;42285 B1324\
    8.89;42512 B13248.110;42695 B13248.90;42344 B13248.127;42876 B13248.133;42964 B13248.113;4303\
    0 B13248.96;43139 B13248.122;43215 B13248.97;43281 B13248.114;43334 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11307 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-971329) 67108864, degreeTerms% "11307 1;11\
    309 -1;26698 -1;28044 -1;29327 -1;30171 -1;33241 -1;33756 -1;34161 -1;34534 -1;33841 -1;35\
    829 -1;37578 -1;37764 -1;40421 -1;40514 -1;40663 -1;40780 -1;39332 -1;41472 -1;41597 -1;41\
    757 -1;42148 -1;42287 -1;42513 -1;42696 -1;42344 -1;42876 -1;42964 -1;43030 -1;43139 -1;43\
    215 -1;43281 -1;43334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11309 B13248.66;26698 B13248.134;28044 B13248.75;29327 B13248.103;30171 B13248.76;33241 B13248\
    .117;33756 B13248.77;34161 B13248.104;34534 B13248.78;33841 B13248.125;35829 B13248.79;37578 B\
    13248.105;37764 B13248.80;40421 B13248.118;40514 B13248.81;40663 B13248.106;40780 B13248.82;39\
    332 B13248.129;41472 B13248.131;41597 B13248.111;41757 B13248.92;42148 B13248.121;42287 B13248\
    .93;42513 B13248.112;42696 B13248.94;42344 B13248.127;42876 B13248.133;42964 B13248.113;43030 \
    B13248.96;43139 B13248.122;43215 B13248.97;43281 B13248.114;43334 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13296
end
end
