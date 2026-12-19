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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows17472
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Replay.Keys.P077
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P075

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/


@[expose] public section

/- ENReplay.Batches.Degree.B0276 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17664


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15434 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5477) 2097152, degreeTerms% "15434 1;15437 \
    -1;31172 -1;34462 -1;34468 -1;36694 -1;39997 -2;42576 -2;42586 -2;43390 -2;45772 -1;46887 \
    -1;46892 -1;47165 -1;44327 -1;45885 -1;45901 -1;47249 -1;45939 -2;47376 -2;47398 -2;47609 \
    -2;47266 -1;47645 -1;47651 -1;47761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15437 B17664.0;31172 B17664.1;34462 B17664.2;34468 B17664.3;36694 B17664.4;39997 B17664.5;4257\
    6 B17664.6;42586 B17664.7;43390 B17664.8;39997 B17664.9;42576 B17664.10;42586 B17664.11;43390 \
    B17664.12;45772 B17664.13;46887 B17664.14;46892 B17664.15;47165 B17664.16;44327 B17664.17;4588\
    5 B17664.18;45901 B17664.19;47249 B17664.20;45939 B17664.21;47376 B17664.22;47398 B17664.23;47\
    609 B17664.24;45939 B17664.25;47376 B17664.26;47398 B17664.27;47609 B17664.28;47266 B17664.29;\
    47645 B17664.30;47651 B17664.31;47761 B17664.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15434 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-147489) 67108864, degreeTerms% "15434 1;15436 -\
    1;30706 -1;37655 -1;37662 -1;42392 -1;39997 -1;42576 -1;42586 -1;43390 -1;34456 -1;42440 -1;42\
    446 -1;46859 -1;45772 -1;46887 -1;46892 -1;47165 -1;34504 -1;42625 -1;42633 -1;46933 -1;45939 \
    -1;47376 -1;47398 -1;47609 -1;36719 -1;43426 -1;43430 -1;47188 -1;47266 -1;47645 -1;47651 -1;4\
    7761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15436 B17664.33;30706 B17664.34;37655 B17664.35;37662 B17664.36;42392 B17664.37;39997 B17\
      664.5;42576 B17664.6;42586 B17664.7;43390 B17664.8;34456 B17664.38;42440 B17664.39;4244\
      6 B17664.40;46859 B17664.41;45772 B17664.13;46887 B17664.14;46892 B17664.15;47165 B17664\
      .16;34504 B17664.42;42625 B17664.43;42633 B17664.44;46933 B17664.45;45939 B17664.21;4737\
      6 B17664.22;47398 B17664.23;47609 B17664.24;36719 B17664.46;43426 B17664.47;43430 B17664\
      .48;47188 B17664.49;47266 B17664.29;47645 B17664.30;47651 B17664.31;47761 B17664.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-147489) 67108864, degreeTerms% "15434 1;15436 -\
    1;30706 -1;37655 -1;37662 -1;42392 -1;39997 -1;42576 -1;42586 -1;43390 -1;34456 -1;42440 -1;42\
    446 -1;46859 -1;45772 -1;46887 -1;46892 -1;47165 -1;34504 -1;42625 -1;42633 -1;46933 -1;45939 \
    -1;47376 -1;47398 -1;47609 -1;36719 -1;43426 -1;43430 -1;47188 -1;47266 -1;47645 -1;47651 -1;4\
    7761 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15434 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-25423) 67108864, degreeTerms% "15434 1;1543\
    5 -1;31158 -1;39948 -1;39957 -1;45729 -1;44327 -1;45885 -1;45901 -1;47249 -1;34504 -2;4262\
    5 -2;42633 -2;46933 -2;45939 -2;47376 -2;47398 -2;47609 -2;36719 -1;43426 -1;43430 -1;4718\
    8 -1;47266 -1;47645 -1;47651 -1;47761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15435 B17664.0;31158 B17664.50;39948 B17664.51;39957 B17664.52;45729 B17664.53;44327 B176\
      64.17;45885 B17664.18;45901 B17664.19;47249 B17664.20;34504 B17664.42;42625 B17664.43;42\
      633 B17664.44;46933 B17664.45;45939 B17664.21;47376 B17664.22;47398 B17664.23;47609 B176\
      64.24;34504 B17664.54;42625 B17664.55;42633 B17664.56;46933 B17664.57;45939 B17664.25;47\
      376 B17664.26;47398 B17664.27;47609 B17664.28;36719 B17664.46;43426 B17664.47;43430 B176\
      64.48;47188 B17664.49;47266 B17664.29;47645 B17664.30;47651 B17664.31;47761 B17664.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15440 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-357403) 33554432, degreeTerms% "15440 1;15445 -\
    1;30665 -1;34426 -1;34464 -1;36695 -1;37658 -1;42394 -1;42578 -1;43391 -1;37663 -1;42397 -1;42\
    579 -1;43392 -1;42428 -1;46860 -1;46888 -1;47166 -1;39990 -1;45734 -1;45899 -1;47250 -1;42606 \
    -1;46924 -1;47381 -1;47610 -1;42658 -1;46954 -1;47396 -1;47611 -1;43422 -1;47184 -1;47638 -1;4\
    7762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15445 B17664.58;30665 B17664.59;34426 B17664.60;34464 B17664.2;36695 B17664.4;37658 B17664.35;\
    42394 B17664.37;42578 B17664.6;43391 B17664.8;37663 B17664.61;42397 B17664.62;42579 B17664.10;\
    43392 B17664.12;42428 B17664.39;46860 B17664.41;46888 B17664.14;47166 B17664.16;39990 B17664.5\
    1;45734 B17664.53;45899 B17664.18;47250 B17664.63;42606 B17664.43;46924 B17664.45;47381 B17664\
    .64;47610 B17664.24;42658 B17664.55;46954 B17664.57;47396 B17664.26;47611 B17664.65;43422 B176\
    64.47;47184 B17664.49;47638 B17664.30;47762 B17664.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-357403) 33554432, degreeTerms% "15440 1;15445 -\
    1;30665 -1;34426 -1;34464 -1;36695 -1;37658 -1;42394 -1;42578 -1;43391 -1;37663 -1;42397 -1;42\
    579 -1;43392 -1;42428 -1;46860 -1;46888 -1;47166 -1;39990 -1;45734 -1;45899 -1;47250 -1;42606 \
    -1;46924 -1;47381 -1;47610 -1;42658 -1;46954 -1;47396 -1;47611 -1;43422 -1;47184 -1;47638 -1;4\
    7762 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15440 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-740257) 67108864, degreeTerms% "15440 1;15444 -\
    1;31154 -1;34464 -2;36695 -1;39950 -1;42578 -2;43391 -1;39959 -1;42579 -2;43392 -1;45745 -1;46\
    888 -2;47166 -1;44324 -1;45899 -2;47250 -1;45894 -1;47381 -2;47610 -1;45948 -1;47396 -2;47611 \
    -1;47262 -1;47638 -2;47762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15444 B17664.0;31154 B17664.1;34464 B17664.2;34464 B17664.3;36695 B17664.4;39950 B17664.5;4257\
    8 B17664.6;42578 B17664.7;43391 B17664.8;39959 B17664.9;42579 B17664.10;42579 B17664.11;43392 \
    B17664.12;45745 B17664.13;46888 B17664.14;46888 B17664.15;47166 B17664.16;44324 B17664.66;4589\
    9 B17664.18;45899 B17664.19;47250 B17664.63;45894 B17664.21;47381 B17664.64;47381 B17664.67;47\
    610 B17664.24;45948 B17664.25;47396 B17664.26;47396 B17664.27;47611 B17664.65;47262 B17664.68;\
    47638 B17664.30;47638 B17664.69;47762 B17664.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15440 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-484083) 33554432, degreeTerms% "15440 1;15443 -\
    1;30685 -1;37658 -2;42394 -1;39950 -1;42578 -2;43391 -1;34447 -1;42428 -2;46860 -1;45745 -1;46\
    888 -2;47166 -1;34489 -1;42606 -2;46924 -1;45894 -1;47381 -2;47610 -1;36715 -1;43422 -2;47184 \
    -1;47262 -1;47638 -2;47762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15443 B17664.0;30685 B17664.34;37658 B17664.35;37658 B17664.36;42394 B17664.37;39950 B176\
      64.5;42578 B17664.6;42578 B17664.7;43391 B17664.8;34447 B17664.38;42428 B17664.39;42428 \
      B17664.40;46860 B17664.41;45745 B17664.13;46888 B17664.14;46888 B17664.15;47166 B17664.1\
      6;34489 B17664.42;42606 B17664.43;42606 B17664.44;46924 B17664.45;45894 B17664.21;47381 \
      B17664.64;47381 B17664.67;47610 B17664.24;36715 B17664.46;43422 B17664.47;43422 B17664.4\
      8;47184 B17664.49;47262 B17664.68;47638 B17664.30;47638 B17664.69;47762 B17664.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15440 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-439953) 33554432, degreeTerms% "15440 1;15442 -\
    1;30702 -1;37663 -2;42397 -1;39959 -1;42579 -2;43392 -1;34447 -1;42428 -2;46860 -1;45745 -1;46\
    888 -2;47166 -1;34519 -1;42658 -2;46954 -1;45948 -1;47396 -2;47611 -1;36715 -1;43422 -2;47184 \
    -1;47262 -1;47638 -2;47762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15442 B17664.0;30702 B17664.70;37663 B17664.61;37663 B17664.71;42397 B17664.62;39959 B17664.9;\
    42579 B17664.10;42579 B17664.11;43392 B17664.12;34447 B17664.38;42428 B17664.39;42428 B17664.4\
    0;46860 B17664.41;45745 B17664.13;46888 B17664.14;46888 B17664.15;47166 B17664.16;34519 B17664\
    .54;42658 B17664.55;42658 B17664.56;46954 B17664.57;45948 B17664.25;47396 B17664.26;47396 B176\
    64.27;47611 B17664.65;36715 B17664.46;43422 B17664.47;43422 B17664.48;47184 B17664.49;47262 B1\
    7664.68;47638 B17664.30;47638 B17664.69;47762 B17664.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15440 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-684015) 33554432, degreeTerms% "15440 1;15441 -\
    1;31183 -1;39990 -2;45734 -1;44324 -1;45899 -2;47250 -1;34489 -1;42606 -2;46924 -1;45894 -1;47\
    381 -2;47610 -1;34519 -1;42658 -2;46954 -1;45948 -1;47396 -2;47611 -1;36715 -1;43422 -2;47184 \
    -1;47262 -1;47638 -2;47762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15441 B17664.0;31183 B17664.50;39990 B17664.51;39990 B17664.52;45734 B17664.53;44324 B176\
      64.66;45899 B17664.18;45899 B17664.19;47250 B17664.63;34489 B17664.42;42606 B17664.43;42\
      606 B17664.44;46924 B17664.45;45894 B17664.21;47381 B17664.64;47381 B17664.67;47610 B176\
      64.24;34519 B17664.54;42658 B17664.55;42658 B17664.56;46954 B17664.57;45948 B17664.25;47\
      396 B17664.26;47396 B17664.27;47611 B17664.65;36715 B17664.46;43422 B17664.47;43422 B176\
      64.48;47184 B17664.49;47262 B17664.68;47638 B17664.30;47638 B17664.69;47762 B17664.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15446 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-158361) 67108864, degreeTerms% "15446 1;15450 \
    -1;30666 -1;34427 -1;34465 -1;36696 -1;37664 -2;42398 -2;42580 -2;43393 -2;42447 -1;46861 -1;4\
    6890 -1;47167 -1;39965 -1;45732 -1;45898 -1;47250 -1;42640 -2;46945 -2;47395 -2;47611 -2;4343\
    3 -1;47191 -1;47650 -1;47763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15450 B17664.58;30666 B17664.59;34427 B17664.60;34465 B17664.2;36696 B17664.4;37664 B17664.35;\
    42398 B17664.37;42580 B17664.6;43393 B17664.8;37664 B17664.61;42398 B17664.62;42580 B17664.10;\
    43393 B17664.12;42447 B17664.39;46861 B17664.41;46890 B17664.14;47167 B17664.16;39965 B17664.5\
    1;45732 B17664.53;45898 B17664.18;47250 B17664.20;42640 B17664.43;46945 B17664.45;47395 B17664\
    .22;47611 B17664.24;42640 B17664.55;46945 B17664.57;47395 B17664.26;47611 B17664.28;43433 B176\
    64.47;47191 B17664.49;47650 B17664.30;47763 B17664.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-158361) 67108864, degreeTerms% "15446 1;15450 \
    -1;30666 -1;34427 -1;34465 -1;36696 -1;37664 -2;42398 -2;42580 -2;43393 -2;42447 -1;46861 -1;4\
    6890 -1;47167 -1;39965 -1;45732 -1;45898 -1;47250 -1;42640 -2;46945 -2;47395 -2;47611 -2;4343\
    3 -1;47191 -1;47650 -1;47763 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15446 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-5647) 524288, degreeTerms% "15446 1;15449 -1;3\
    1161 -1;34465 -2;36696 -1;39967 -2;42580 -4;43393 -2;45766 -1;46890 -2;47167 -1;44317 -1;4589\
    8 -2;47250 -1;45931 -2;47395 -4;47611 -2;47267 -1;47650 -2;47763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15449 B17664.0;31161 B17664.1;34465 B17664.2;34465 B17664.3;36696 B17664.4;39967 B17664.5;4258\
    0 B17664.6;42580 B17664.7;43393 B17664.8;39967 B17664.9;42580 B17664.10;42580 B17664.11;43393 \
    B17664.12;45766 B17664.13;46890 B17664.14;46890 B17664.15;47167 B17664.16;44317 B17664.66;4589\
    8 B17664.18;45898 B17664.19;47250 B17664.20;45931 B17664.21;47395 B17664.22;47395 B17664.23;47\
    611 B17664.24;45931 B17664.25;47395 B17664.26;47395 B17664.27;47611 B17664.28;47267 B17664.68;\
    47650 B17664.30;47650 B17664.69;47763 B17664.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15446 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (119649) 67108864, degreeTerms% "15446 1;15448 -\
    1;30708 -1;37664 -2;42398 -1;39967 -1;42580 -2;43393 -1;34458 -1;42447 -2;46861 -1;45766 -1;46\
    890 -2;47167 -1;34509 -1;42640 -2;46945 -1;45931 -1;47395 -2;47611 -1;36722 -1;43433 -2;47191 \
    -1;47267 -1;47650 -2;47763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15448 B17664.72;30708 B17664.34;37664 B17664.35;37664 B17664.36;42398 B17664.37;39967 B17\
      664.5;42580 B17664.6;42580 B17664.7;43393 B17664.8;34458 B17664.38;42447 B17664.39;4244\
      7 B17664.40;46861 B17664.41;45766 B17664.13;46890 B17664.14;46890 B17664.15;47167 B17664\
      .16;34509 B17664.42;42640 B17664.43;42640 B17664.44;46945 B17664.45;45931 B17664.21;4739\
      5 B17664.22;47395 B17664.23;47611 B17664.24;36722 B17664.46;43433 B17664.47;43433 B17664\
      .48;47191 B17664.49;47267 B17664.68;47650 B17664.30;47650 B17664.69;47763 B17664.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (119649) 67108864, degreeTerms% "15446 1;15448 -\
    1;30708 -1;37664 -2;42398 -1;39967 -1;42580 -2;43393 -1;34458 -1;42447 -2;46861 -1;45766 -1;46\
    890 -2;47167 -1;34509 -1;42640 -2;46945 -1;45931 -1;47395 -2;47611 -1;36722 -1;43433 -2;47191 \
    -1;47267 -1;47650 -2;47763 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15446 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-44991) 67108864, degreeTerms% "15446 1;15447 -\
    1;31164 -1;39965 -2;45732 -1;44317 -1;45898 -2;47250 -1;34509 -2;42640 -4;46945 -2;45931 -2;47\
    395 -4;47611 -2;36722 -1;43433 -2;47191 -1;47267 -1;47650 -2;47763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15447 B17664.0;31164 B17664.50;39965 B17664.51;39965 B17664.52;45732 B17664.53;44317 B176\
      64.66;45898 B17664.18;45898 B17664.19;47250 B17664.20;34509 B17664.42;42640 B17664.43;42\
      640 B17664.44;46945 B17664.45;45931 B17664.21;47395 B17664.22;47395 B17664.23;47611 B176\
      64.24;34509 B17664.54;42640 B17664.55;42640 B17664.56;46945 B17664.57;45931 B17664.25;47\
      395 B17664.26;47395 B17664.27;47611 B17664.28;36722 B17664.46;43433 B17664.47;43433 B176\
      64.48;47191 B17664.49;47267 B17664.68;47650 B17664.30;47650 B17664.69;47763 B17664.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17680


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15451 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-237601) 33554432, degreeTerms% "15451 1;15453 -\
    1;30667 -1;34428 -1;34469 -1;36697 -1;37659 -2;42395 -3;42583 -4;43394 -3;46862 -1;46893 -3;47\
    168 -2;39988 -1;45735 -1;45904 -1;47251 -1;47393 -2;47613 -3;47764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15453 B17664.73;30667 B17664.59;34428 B17664.60;34469 B17664.2;36697 B17664.4;37659 B17664.35;\
    42395 B17664.37;42583 B17664.6;43394 B17664.8;37659 B17664.61;42395 B17664.62;42583 B17664.10;\
    43394 B17664.12;42395 B17664.39;46862 B17664.41;46893 B17664.14;47168 B17664.16;39988 B17664.5\
    1;45735 B17664.53;45904 B17664.18;47251 B17664.63;42583 B17664.43;46893 B17664.45;47393 B17664\
    .22;47613 B17664.24;42583 B17664.55;46893 B17664.57;47393 B17664.26;47613 B17664.28;43394 B176\
    64.47;47168 B17664.49;47613 B17664.30;47764 B17664.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-237601) 33554432, degreeTerms% "15451 1;15453 -\
    1;30667 -1;34428 -1;34469 -1;36697 -1;37659 -2;42395 -3;42583 -4;43394 -3;46862 -1;46893 -3;47\
    168 -2;39988 -1;45735 -1;45904 -1;47251 -1;47393 -2;47613 -3;47764 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15451 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-587573) 67108864, degreeTerms% "15451 1;15452 -\
    1;31173 -1;34469 -2;36697 -1;39988 -2;42583 -4;43394 -2;45735 -1;46893 -2;47168 -1;44335 -1;45\
    904 -4;47251 -2;47393 -4;47613 -4;47764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15452 B17664.74;31173 B17664.1;34469 B17664.2;34469 B17664.3;36697 B17664.4;39988 B17664.5;425\
    83 B17664.6;42583 B17664.7;43394 B17664.8;39988 B17664.9;42583 B17664.10;42583 B17664.11;4339\
    4 B17664.12;45735 B17664.13;46893 B17664.14;46893 B17664.15;47168 B17664.16;44335 B17664.66;45\
    904 B17664.18;45904 B17664.19;47251 B17664.63;45904 B17664.21;47393 B17664.22;47393 B17664.23;\
    47613 B17664.24;45904 B17664.25;47393 B17664.26;47393 B17664.27;47613 B17664.28;47251 B17664.2\
    9;47613 B17664.30;47613 B17664.69;47764 B17664.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15451 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-237601) 33554432, degreeTerms% "15451 1;15453 -\
    1;30667 -1;37659 -2;42395 -3;39988 -1;42583 -4;43394 -3;34428 -1;46862 -1;45735 -1;46893 -3;47\
    168 -2;34469 -1;45904 -1;47393 -2;47613 -3;36697 -1;47251 -1;47764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15453 B17664.73;30667 B17664.59;34428 B17664.60;34469 B17664.2;36697 B17664.4;37659 B17664.35;\
    42395 B17664.37;42583 B17664.6;43394 B17664.8;37659 B17664.61;42395 B17664.62;42583 B17664.10;\
    43394 B17664.12;42395 B17664.39;46862 B17664.41;46893 B17664.14;47168 B17664.16;39988 B17664.5\
    1;45735 B17664.53;45904 B17664.18;47251 B17664.63;42583 B17664.43;46893 B17664.45;47393 B17664\
    .22;47613 B17664.24;42583 B17664.55;46893 B17664.57;47393 B17664.26;47613 B17664.28;43394 B176\
    64.47;47168 B17664.49;47613 B17664.30;47764 B17664.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-237601) 33554432, degreeTerms% "15451 1;15453 -\
    1;30667 -1;37659 -2;42395 -3;39988 -1;42583 -4;43394 -3;34428 -1;46862 -1;45735 -1;46893 -3;47\
    168 -2;34469 -1;45904 -1;47393 -2;47613 -3;36697 -1;47251 -1;47764 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15451 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-587573) 67108864, degreeTerms% "15451 1;15452 -\
    1;31173 -1;39988 -2;45735 -1;44335 -1;45904 -4;47251 -2;34469 -2;42583 -4;46893 -2;47393 -4;47\
    613 -4;36697 -1;43394 -2;47168 -1;47764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15452 B17664.74;31173 B17664.1;34469 B17664.2;34469 B17664.3;36697 B17664.4;39988 B17664.5;425\
    83 B17664.6;42583 B17664.7;43394 B17664.8;39988 B17664.9;42583 B17664.10;42583 B17664.11;4339\
    4 B17664.12;45735 B17664.13;46893 B17664.14;46893 B17664.15;47168 B17664.16;44335 B17664.66;45\
    904 B17664.18;45904 B17664.19;47251 B17664.63;45904 B17664.21;47393 B17664.22;47393 B17664.23;\
    47613 B17664.24;45904 B17664.25;47393 B17664.26;47393 B17664.27;47613 B17664.28;47251 B17664.2\
    9;47613 B17664.30;47613 B17664.69;47764 B17664.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15454 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-582145) 33554432, degreeTerms% "15454 1;15457 -\
    1;30668 -1;34429 -1;34470 -1;36698 -1;37645 -1;42399 -2;42560 -2;43395 -2;37665 -1;42412 -1;42\
    587 -1;43405 -1;46864 -1;46895 -2;47169 -2;39977 -1;45746 -1;45905 -1;47252 -1;47366 -1;47614 \
    -2;42650 -1;46947 -1;47401 -1;47629 -1;47765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15457 B17664.74;30668 B17664.59;34429 B17664.60;34470 B17664.2;36698 B17664.4;37645 B17664.35;\
    42399 B17664.37;42560 B17664.6;43395 B17664.8;37665 B17664.61;42412 B17664.62;42587 B17664.10;\
    43405 B17664.12;42399 B17664.39;46864 B17664.41;46895 B17664.14;47169 B17664.16;39977 B17664.5\
    1;45746 B17664.53;45905 B17664.18;47252 B17664.63;42560 B17664.43;46895 B17664.45;47366 B17664\
    .22;47614 B17664.24;42650 B17664.55;46947 B17664.57;47401 B17664.26;47629 B17664.65;43395 B176\
    64.47;47169 B17664.49;47614 B17664.30;47765 B17664.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15454 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1251179) 67108864, degreeTerms% "15454 1;15456 \
    -1;30692 -1;34429 -1;34514 -1;36698 -1;37665 -1;42399 -1;42650 -1;43395 -1;37689 -1;42412 -2;4\
    2662 -2;43405 -2;46864 -1;46947 -2;47169 -2;39998 -1;45746 -1;45952 -1;47252 -1;42587 -1;4689\
    5 -1;47401 -1;47614 -1;47431 -1;47629 -2;47765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15456 B17664.74;30692 B17664.75;34429 B17664.60;34514 B17664.3;36698 B17664.4;37665 B17664.76;\
    42399 B17664.37;42650 B17664.7;43395 B17664.8;37689 B17664.71;42412 B17664.62;42662 B17664.11;\
    43405 B17664.12;42412 B17664.40;46864 B17664.41;46947 B17664.15;47169 B17664.16;39998 B17664.5\
    2;45746 B17664.53;45952 B17664.19;47252 B17664.63;42587 B17664.44;46895 B17664.45;47401 B17664\
    .67;47614 B17664.24;42662 B17664.56;46947 B17664.57;47431 B17664.27;47629 B17664.65;43405 B176\
    64.48;47169 B17664.49;47629 B17664.31;47765 B17664.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15454 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-520149) 33554432, degreeTerms% "15454 1;15455 -\
    1;31174 -1;34470 -1;34514 -1;36698 -1;39977 -1;42560 -1;42650 -1;43395 -1;39998 -1;42587 -1;42\
    662 -1;43405 -1;45746 -1;46895 -1;46947 -1;47169 -1;44336 -1;45905 -2;45952 -2;47252 -2;47366 \
    -1;47401 -2;47614 -2;47431 -1;47629 -2;47765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15455 B17664.74;31174 B17664.1;34470 B17664.2;34514 B17664.3;36698 B17664.4;39977 B17664.5;425\
    60 B17664.6;42650 B17664.7;43395 B17664.8;39998 B17664.9;42587 B17664.10;42662 B17664.11;4340\
    5 B17664.12;45746 B17664.13;46895 B17664.14;46947 B17664.15;47169 B17664.16;44336 B17664.66;45\
    905 B17664.18;45952 B17664.19;47252 B17664.63;45905 B17664.21;47366 B17664.22;47401 B17664.67;\
    47614 B17664.24;45952 B17664.25;47401 B17664.26;47431 B17664.27;47629 B17664.65;47252 B17664.2\
    9;47614 B17664.30;47629 B17664.31;47765 B17664.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15454 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-582145) 33554432, degreeTerms% "15454 1;15457 -\
    1;30668 -1;37645 -1;37665 -1;42399 -2;39977 -1;42560 -2;42650 -1;43395 -2;34429 -1;42412 -1;46\
    864 -1;45746 -1;46895 -2;46947 -1;47169 -2;34470 -1;42587 -1;45905 -1;47366 -1;47401 -1;47614 \
    -2;36698 -1;43405 -1;47252 -1;47629 -1;47765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15457 B17664.74;30668 B17664.59;34429 B17664.60;34470 B17664.2;36698 B17664.4;37645 B17664.35;\
    42399 B17664.37;42560 B17664.6;43395 B17664.8;37665 B17664.61;42412 B17664.62;42587 B17664.10;\
    43405 B17664.12;42399 B17664.39;46864 B17664.41;46895 B17664.14;47169 B17664.16;39977 B17664.5\
    1;45746 B17664.53;45905 B17664.18;47252 B17664.63;42560 B17664.43;46895 B17664.45;47366 B17664\
    .22;47614 B17664.24;42650 B17664.55;46947 B17664.57;47401 B17664.26;47629 B17664.65;43395 B176\
    64.47;47169 B17664.49;47614 B17664.30;47765 B17664.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15454 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1251179) 67108864, degreeTerms% "15454 1;1\
    5456 -1;30692 -1;37665 -1;37689 -1;42412 -2;39998 -1;42587 -1;42662 -2;43405 -2;34429 -1;4\
    2399 -1;46864 -1;45746 -1;46895 -1;46947 -2;47169 -2;34514 -1;42650 -1;45952 -1;47401 -1;4\
    7431 -1;47629 -2;36698 -1;43395 -1;47252 -1;47614 -1;47765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15456 B17664.74;30692 B17664.75;34429 B17664.60;34514 B17664.3;36698 B17664.4;37665 B17664.76;\
    42399 B17664.37;42650 B17664.7;43395 B17664.8;37689 B17664.71;42412 B17664.62;42662 B17664.11;\
    43405 B17664.12;42412 B17664.40;46864 B17664.41;46947 B17664.15;47169 B17664.16;39998 B17664.5\
    2;45746 B17664.53;45952 B17664.19;47252 B17664.63;42587 B17664.44;46895 B17664.45;47401 B17664\
    .67;47614 B17664.24;42662 B17664.56;46947 B17664.57;47431 B17664.27;47629 B17664.65;43405 B176\
    64.48;47169 B17664.49;47629 B17664.31;47765 B17664.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15454 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-520149) 33554432, degreeTerms% "15454 1;15455 \
    -1;31174 -1;39977 -1;39998 -1;45746 -1;44336 -1;45905 -2;45952 -2;47252 -2;34470 -1;42560 -1;4\
    2587 -1;46895 -1;47366 -1;47401 -2;47614 -2;34514 -1;42650 -1;42662 -1;46947 -1;47431 -1;4762\
    9 -2;36698 -1;43395 -1;43405 -1;47169 -1;47765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15455 B17664.74;31174 B17664.1;34470 B17664.2;34514 B17664.3;36698 B17664.4;39977 B17664.5;425\
    60 B17664.6;42650 B17664.7;43395 B17664.8;39998 B17664.9;42587 B17664.10;42662 B17664.11;4340\
    5 B17664.12;45746 B17664.13;46895 B17664.14;46947 B17664.15;47169 B17664.16;44336 B17664.66;45\
    905 B17664.18;45952 B17664.19;47252 B17664.63;45905 B17664.21;47366 B17664.22;47401 B17664.67;\
    47614 B17664.24;45952 B17664.25;47401 B17664.26;47431 B17664.27;47629 B17664.65;47252 B17664.2\
    9;47614 B17664.30;47629 B17664.31;47765 B17664.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15458 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1100595) 67108864, degreeTerms% "15458 1;1\
    5463 -1;30669 -1;34430 -1;34471 -1;36699 -1;37647 -2;42400 -2;42562 -2;43396 -2;42403 -1;4\
    6865 -1;46896 -1;47170 -1;39978 -1;45747 -1;45906 -1;47254 -1;42569 -2;46903 -2;47369 -2;4\
    7617 -2;43398 -1;47172 -1;47618 -1;47766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15463 B17664.0;30669 B17664.59;34430 B17664.60;34471 B17664.2;36699 B17664.4;37647 B17664\
      .35;42400 B17664.37;42562 B17664.6;43396 B17664.8;37647 B17664.61;42400 B17664.62;42562 \
      B17664.10;43396 B17664.12;42403 B17664.39;46865 B17664.41;46896 B17664.14;47170 B17664.1\
      6;39978 B17664.51;45747 B17664.53;45906 B17664.18;47254 B17664.63;42569 B17664.43;46903 \
      B17664.45;47369 B17664.22;47617 B17664.24;42569 B17664.55;46903 B17664.57;47369 B17664.2\
      6;47617 B17664.28;43398 B17664.47;47172 B17664.49;47618 B17664.30;47766 B17664.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15458 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1099127) 67108864, degreeTerms% "15458 1;1\
    5462 -1;30693 -1;34430 -1;34515 -1;36699 -1;37671 -2;42400 -2;42653 -2;43396 -2;42415 -1;4\
    6865 -1;46948 -1;47170 -1;40000 -1;45747 -1;45953 -1;47254 -1;42597 -2;46903 -2;47410 -2;4\
    7617 -2;43408 -1;47172 -1;47631 -1;47766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15462 B17664.0;30693 B17664.75;34430 B17664.60;34515 B17664.3;36699 B17664.4;37671 B17664\
      .76;42400 B17664.37;42653 B17664.7;43396 B17664.8;37671 B17664.77;42400 B17664.62;42653 \
      B17664.11;43396 B17664.12;42415 B17664.40;46865 B17664.41;46948 B17664.15;47170 B17664.1\
      6;40000 B17664.52;45747 B17664.53;45953 B17664.19;47254 B17664.63;42597 B17664.44;46903 \
      B17664.45;47410 B17664.67;47617 B17664.24;42597 B17664.56;46903 B17664.57;47410 B17664.7\
      8;47617 B17664.28;43408 B17664.48;47172 B17664.49;47631 B17664.31;47766 B17664.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15458 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-279331) 16777216, degreeTerms% "15458 1;15461 \
    -1;31175 -1;34471 -1;34515 -1;36699 -1;39982 -2;42562 -2;42653 -2;43396 -2;45749 -1;46896 -1;4\
    6948 -1;47170 -1;44337 -1;45906 -1;45953 -1;47254 -1;45914 -2;47369 -2;47410 -2;47617 -2;4725\
    5 -1;47618 -1;47631 -1;47766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15461 B17664.0;31175 B17664.1;34471 B17664.2;34515 B17664.3;36699 B17664.4;39982 B17664.5;4256\
    2 B17664.6;42653 B17664.7;43396 B17664.8;39982 B17664.9;42562 B17664.10;42653 B17664.11;43396 \
    B17664.12;45749 B17664.13;46896 B17664.14;46948 B17664.15;47170 B17664.16;44337 B17664.66;4590\
    6 B17664.18;45953 B17664.19;47254 B17664.63;45914 B17664.21;47369 B17664.22;47410 B17664.67;47\
    617 B17664.24;45914 B17664.25;47369 B17664.26;47410 B17664.78;47617 B17664.28;47255 B17664.29;\
    47618 B17664.30;47631 B17664.31;47766 B17664.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15458 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-872999) 67108864, degreeTerms% "15458 1;15\
    460 -1;30672 -1;37647 -1;37671 -1;42400 -1;39982 -1;42562 -1;42653 -1;43396 -1;34433 -1;42\
    403 -1;42415 -1;46865 -1;45749 -1;46896 -1;46948 -1;47170 -1;34478 -1;42569 -1;42597 -1;46\
    903 -1;45914 -1;47369 -1;47410 -1;47617 -1;36701 -1;43398 -1;43408 -1;47172 -1;47255 -1;47\
    618 -1;47631 -1;47766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15460 B17664.33;30672 B17664.34;37647 B17664.35;37671 B17664.76;42400 B17664.37;39982 B17\
      664.5;42562 B17664.6;42653 B17664.7;43396 B17664.8;34433 B17664.38;42403 B17664.39;4241\
      5 B17664.40;46865 B17664.41;45749 B17664.13;46896 B17664.14;46948 B17664.15;47170 B17664\
      .16;34478 B17664.42;42569 B17664.43;42597 B17664.44;46903 B17664.45;45914 B17664.21;4736\
      9 B17664.22;47410 B17664.67;47617 B17664.24;36701 B17664.46;43398 B17664.47;43408 B17664\
      .48;47172 B17664.49;47255 B17664.29;47618 B17664.30;47631 B17664.31;47766 B17664.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17696


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15458 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-872999) 67108864, degreeTerms% "15458 1;15460 -\
    1;30672 -1;37647 -1;37671 -1;42400 -1;39982 -1;42562 -1;42653 -1;43396 -1;34433 -1;42403 -1;42\
    415 -1;46865 -1;45749 -1;46896 -1;46948 -1;47170 -1;34478 -1;42569 -1;42597 -1;46903 -1;45914 \
    -1;47369 -1;47410 -1;47617 -1;36701 -1;43398 -1;43408 -1;47172 -1;47255 -1;47618 -1;47631 -1;4\
    7766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15460 B17664.33;30672 B17664.34;37647 B17664.35;37671 B17664.76;42400 B17664.37;39982 B17\
      664.5;42562 B17664.6;42653 B17664.7;43396 B17664.8;34433 B17664.38;42403 B17664.39;4241\
      5 B17664.40;46865 B17664.41;45749 B17664.13;46896 B17664.14;46948 B17664.15;47170 B17664\
      .16;34478 B17664.42;42569 B17664.43;42597 B17664.44;46903 B17664.45;45914 B17664.21;4736\
      9 B17664.22;47410 B17664.67;47617 B17664.24;36701 B17664.46;43398 B17664.47;43408 B17664\
      .48;47172 B17664.49;47255 B17664.29;47618 B17664.30;47631 B17664.31;47766 B17664.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15458 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1308635) 67108864, degreeTerms% "15458 1;15459 \
    -1;31177 -1;39978 -1;40000 -1;45747 -1;44337 -1;45906 -1;45953 -1;47254 -1;34478 -2;42569 -2;4\
    2597 -2;46903 -2;45914 -2;47369 -2;47410 -2;47617 -2;36701 -1;43398 -1;43408 -1;47172 -1;4725\
    5 -1;47618 -1;47631 -1;47766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15459 B17664.0;31177 B17664.50;39978 B17664.51;40000 B17664.52;45747 B17664.53;44337 B176\
      64.66;45906 B17664.18;45953 B17664.19;47254 B17664.63;34478 B17664.42;42569 B17664.43;42\
      597 B17664.44;46903 B17664.45;45914 B17664.21;47369 B17664.22;47410 B17664.67;47617 B176\
      64.24;34478 B17664.54;42569 B17664.55;42597 B17664.56;46903 B17664.57;45914 B17664.25;47\
      369 B17664.26;47410 B17664.78;47617 B17664.28;36701 B17664.46;43398 B17664.47;43408 B176\
      64.48;47172 B17664.49;47255 B17664.29;47618 B17664.30;47631 B17664.31;47766 B17664.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15464 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1056565) 67108864, degreeTerms% "15464 1;15\
    470 -1;30670 -1;34431 -1;34472 -1;36700 -1;37648 -1;42401 -1;42563 -1;43397 -1;37666 -1;42\
    413 -1;42588 -1;43407 -1;42407 -1;46867 -1;46898 -1;47171 -1;39947 -1;45737 -1;45886 -1;47\
    253 -1;42565 -1;46899 -1;47367 -1;47616 -1;42624 -1;46930 -1;47377 -1;47630 -1;43401 -1;47\
    175 -1;47622 -1;47767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15470 B17664.0;30670 B17664.59;34431 B17664.60;34472 B17664.2;36700 B17664.4;37648 B17664\
      .35;42401 B17664.37;42563 B17664.6;43397 B17664.8;37666 B17664.61;42413 B17664.62;42588 \
      B17664.10;43407 B17664.12;42407 B17664.39;46867 B17664.41;46898 B17664.14;47171 B17664.1\
      6;39947 B17664.51;45737 B17664.53;45886 B17664.18;47253 B17664.20;42565 B17664.43;46899 \
      B17664.45;47367 B17664.22;47616 B17664.24;42624 B17664.55;46930 B17664.57;47377 B17664.2\
      6;47630 B17664.28;43401 B17664.47;47175 B17664.49;47622 B17664.30;47767 B17664.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15464 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1259045) 67108864, degreeTerms% "15464 1;15\
    469 -1;30694 -1;34431 -1;34516 -1;36700 -1;37673 -1;42401 -1;42654 -1;43397 -1;37690 -1;42\
    413 -1;42663 -1;43407 -1;42421 -1;46867 -1;46949 -1;47171 -1;39960 -1;45737 -1;45947 -1;47\
    253 -1;42591 -1;46899 -1;47406 -1;47616 -1;42635 -1;46930 -1;47427 -1;47630 -1;43412 -1;47\
    175 -1;47635 -1;47767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15469 B17664.0;30694 B17664.75;34431 B17664.60;34516 B17664.3;36700 B17664.4;37673 B17664\
      .76;42401 B17664.37;42654 B17664.7;43397 B17664.8;37690 B17664.71;42413 B17664.62;42663 \
      B17664.11;43407 B17664.12;42421 B17664.40;46867 B17664.41;46949 B17664.15;47171 B17664.1\
      6;39960 B17664.52;45737 B17664.53;45947 B17664.19;47253 B17664.20;42591 B17664.44;46899 \
      B17664.45;47406 B17664.67;47616 B17664.24;42635 B17664.56;46930 B17664.57;47427 B17664.7\
      8;47630 B17664.28;43412 B17664.48;47175 B17664.49;47635 B17664.31;47767 B17664.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15464 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-471973) 33554432, degreeTerms% "15464 1;15468 -\
    1;31176 -1;34472 -1;34516 -1;36700 -1;39983 -1;42563 -1;42654 -1;43397 -1;39999 -1;42588 -1;42\
    663 -1;43407 -1;45754 -1;46898 -1;46949 -1;47171 -1;44325 -1;45886 -1;45947 -1;47253 -1;45909 \
    -1;47367 -1;47406 -1;47616 -1;45937 -1;47377 -1;47427 -1;47630 -1;47258 -1;47622 -1;47635 -1;4\
    7767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15468 B17664.0;31176 B17664.1;34472 B17664.2;34516 B17664.3;36700 B17664.4;39983 B17664.5;4256\
    3 B17664.6;42654 B17664.7;43397 B17664.8;39999 B17664.9;42588 B17664.10;42663 B17664.11;43407 \
    B17664.12;45754 B17664.13;46898 B17664.14;46949 B17664.15;47171 B17664.16;44325 B17664.17;4588\
    6 B17664.18;45947 B17664.19;47253 B17664.20;45909 B17664.21;47367 B17664.22;47406 B17664.67;47\
    616 B17664.24;45937 B17664.25;47377 B17664.26;47427 B17664.78;47630 B17664.28;47258 B17664.29;\
    47622 B17664.30;47635 B17664.31;47767 B17664.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15464 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-935643) 67108864, degreeTerms% "15464 1;15467 -\
    1;30675 -1;37648 -1;37673 -1;42401 -1;39983 -1;42563 -1;42654 -1;43397 -1;34437 -1;42407 -1;42\
    421 -1;46867 -1;45754 -1;46898 -1;46949 -1;47171 -1;34474 -1;42565 -1;42591 -1;46899 -1;45909 \
    -1;47367 -1;47406 -1;47616 -1;36704 -1;43401 -1;43412 -1;47175 -1;47258 -1;47622 -1;47635 -1;4\
    7767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15467 B17664.0;30675 B17664.34;37648 B17664.35;37673 B17664.76;42401 B17664.37;39983 B176\
      64.5;42563 B17664.6;42654 B17664.7;43397 B17664.8;34437 B17664.38;42407 B17664.39;42421 \
      B17664.40;46867 B17664.41;45754 B17664.13;46898 B17664.14;46949 B17664.15;47171 B17664.1\
      6;34474 B17664.42;42565 B17664.43;42591 B17664.44;46899 B17664.45;45909 B17664.21;47367 \
      B17664.22;47406 B17664.67;47616 B17664.24;36704 B17664.46;43401 B17664.47;43412 B17664.4\
      8;47175 B17664.49;47258 B17664.29;47622 B17664.30;47635 B17664.31;47767 B17664.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15464 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-437197) 33554432, degreeTerms% "15464 1;15466 -\
    1;30695 -1;37666 -1;37690 -1;42413 -1;39999 -1;42588 -1;42663 -1;43407 -1;34437 -1;42407 -1;42\
    421 -1;46867 -1;45754 -1;46898 -1;46949 -1;47171 -1;34501 -1;42624 -1;42635 -1;46930 -1;45937 \
    -1;47377 -1;47427 -1;47630 -1;36704 -1;43401 -1;43412 -1;47175 -1;47258 -1;47622 -1;47635 -1;4\
    7767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15466 B17664.0;30695 B17664.70;37666 B17664.61;37690 B17664.71;42413 B17664.62;39999 B17664.9;\
    42588 B17664.10;42663 B17664.11;43407 B17664.12;34437 B17664.38;42407 B17664.39;42421 B17664.4\
    0;46867 B17664.41;45754 B17664.13;46898 B17664.14;46949 B17664.15;47171 B17664.16;34501 B17664\
    .54;42624 B17664.55;42635 B17664.56;46930 B17664.57;45937 B17664.25;47377 B17664.26;47427 B176\
    64.78;47630 B17664.28;36704 B17664.46;43401 B17664.47;43412 B17664.48;47175 B17664.49;47258 B1\
    7664.29;47622 B17664.30;47635 B17664.31;47767 B17664.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15464 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-556969) 33554432, degreeTerms% "15464 1;15465 -\
    1;31155 -1;39947 -1;39960 -1;45737 -1;44325 -1;45886 -1;45947 -1;47253 -1;34474 -1;42565 -1;42\
    591 -1;46899 -1;45909 -1;47367 -1;47406 -1;47616 -1;34501 -1;42624 -1;42635 -1;46930 -1;45937 \
    -1;47377 -1;47427 -1;47630 -1;36704 -1;43401 -1;43412 -1;47175 -1;47258 -1;47622 -1;47635 -1;4\
    7767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15465 B17664.0;31155 B17664.50;39947 B17664.51;39960 B17664.52;45737 B17664.53;44325 B176\
      64.17;45886 B17664.18;45947 B17664.19;47253 B17664.20;34474 B17664.42;42565 B17664.43;42\
      591 B17664.44;46899 B17664.45;45909 B17664.21;47367 B17664.22;47406 B17664.67;47616 B176\
      64.24;34501 B17664.54;42624 B17664.55;42635 B17664.56;46930 B17664.57;45937 B17664.25;47\
      377 B17664.26;47427 B17664.78;47630 B17664.28;36704 B17664.46;43401 B17664.47;43412 B176\
      64.48;47175 B17664.49;47258 B17664.29;47622 B17664.30;47635 B17664.31;47767 B17664.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15471 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (644053) 67108864, degreeTerms% "15471 1;1547\
    3 -1;30673 -1;34434 -1;34479 -1;36702 -1;37650 -1;42404 -3;42572 -2;43399 -3;37668 -1;4259\
    4 -2;46868 -1;46904 -3;47173 -2;39984 -1;45750 -1;45915 -1;47257 -1;47374 -1;47621 -3;4740\
    3 -1;47768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15473 B17664.79;30673 B17664.59;34434 B17664.60;34479 B17664.2;36702 B17664.4;37650 B17664.35;\
    42404 B17664.37;42572 B17664.6;43399 B17664.8;37668 B17664.61;42404 B17664.80;42594 B17664.10;\
    43399 B17664.81;42404 B17664.39;46868 B17664.41;46904 B17664.14;47173 B17664.16;39984 B17664.5\
    1;45750 B17664.53;45915 B17664.18;47257 B17664.63;42572 B17664.43;46904 B17664.45;47374 B17664\
    .22;47621 B17664.24;42594 B17664.55;46904 B17664.82;47403 B17664.26;47621 B17664.83;43399 B176\
    64.47;47173 B17664.49;47621 B17664.30;47768 B17664.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15471 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (644053) 67108864, degreeTerms% "15471 1;1547\
    3 -1;30673 -1;34434 -1;34479 -1;36702 -1;37668 -1;42404 -3;42594 -2;43399 -3;37650 -1;4257\
    2 -2;46868 -1;46904 -3;47173 -2;39984 -1;45750 -1;45915 -1;47257 -1;47403 -1;47621 -3;4737\
    4 -1;47768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15473 B17664.79;30673 B17664.59;34434 B17664.60;34479 B17664.2;36702 B17664.4;37650 B17664.35;\
    42404 B17664.37;42572 B17664.6;43399 B17664.8;37668 B17664.61;42404 B17664.80;42594 B17664.10;\
    43399 B17664.81;42404 B17664.39;46868 B17664.41;46904 B17664.14;47173 B17664.16;39984 B17664.5\
    1;45750 B17664.53;45915 B17664.18;47257 B17664.63;42572 B17664.43;46904 B17664.45;47374 B17664\
    .22;47621 B17664.24;42594 B17664.55;46904 B17664.82;47403 B17664.26;47621 B17664.83;43399 B176\
    64.47;47173 B17664.49;47621 B17664.30;47768 B17664.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15471 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-8715979) 67108864, degreeTerms% "15471 1;1\
    5472 -1;31178 -1;34479 -2;36702 -1;39984 -2;42572 -2;42594 -2;43399 -2;45750 -1;46904 -2;4\
    7173 -1;44338 -1;45915 -4;47257 -2;47374 -2;47403 -2;47621 -4;47768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15472 B17664.74;31178 B17664.1;34479 B17664.2;34479 B17664.84;36702 B17664.4;39984 B17664\
      .5;42572 B17664.6;42594 B17664.7;43399 B17664.8;39984 B17664.85;42594 B17664.10;42572 B1\
      7664.11;43399 B17664.81;45750 B17664.13;46904 B17664.14;46904 B17664.86;47173 B17664.16;\
      44338 B17664.66;45915 B17664.18;45915 B17664.87;47257 B17664.63;45915 B17664.21;47374 B1\
      7664.22;47403 B17664.23;47621 B17664.24;45915 B17664.88;47403 B17664.26;47374 B17664.27;\
      47621 B17664.83;47257 B17664.29;47621 B17664.30;47621 B17664.89;47768 B17664.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15471 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (644053) 67108864, degreeTerms% "15471 1;15473 -\
    1;30673 -1;37650 -1;37668 -1;42404 -3;39984 -1;42572 -2;42594 -2;43399 -3;34434 -1;46868 -1;45\
    750 -1;46904 -3;47173 -2;34479 -1;45915 -1;47374 -1;47403 -1;47621 -3;36702 -1;47257 -1;47768 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15473 B17664.79;30673 B17664.59;34434 B17664.60;34479 B17664.2;36702 B17664.4;37650 B17664.35;\
    42404 B17664.37;42572 B17664.6;43399 B17664.8;37668 B17664.61;42404 B17664.80;42594 B17664.10;\
    43399 B17664.81;42404 B17664.39;46868 B17664.41;46904 B17664.14;47173 B17664.16;39984 B17664.5\
    1;45750 B17664.53;45915 B17664.18;47257 B17664.63;42572 B17664.43;46904 B17664.45;47374 B17664\
    .22;47621 B17664.24;42594 B17664.55;46904 B17664.82;47403 B17664.26;47621 B17664.83;43399 B176\
    64.47;47173 B17664.49;47621 B17664.30;47768 B17664.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15471 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (644053) 67108864, degreeTerms% "15471 1;15473 -\
    1;30673 -1;37668 -1;37650 -1;42404 -3;39984 -1;42594 -2;42572 -2;43399 -3;34434 -1;46868 -1;45\
    750 -1;46904 -3;47173 -2;34479 -1;45915 -1;47403 -1;47374 -1;47621 -3;36702 -1;47257 -1;47768 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15473 B17664.79;30673 B17664.59;34434 B17664.60;34479 B17664.2;36702 B17664.4;37650 B17664.35;\
    42404 B17664.37;42572 B17664.6;43399 B17664.8;37668 B17664.61;42404 B17664.80;42594 B17664.10;\
    43399 B17664.81;42404 B17664.39;46868 B17664.41;46904 B17664.14;47173 B17664.16;39984 B17664.5\
    1;45750 B17664.53;45915 B17664.18;47257 B17664.63;42572 B17664.43;46904 B17664.45;47374 B17664\
    .22;47621 B17664.24;42594 B17664.55;46904 B17664.82;47403 B17664.26;47621 B17664.83;43399 B176\
    64.47;47173 B17664.49;47621 B17664.30;47768 B17664.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15471 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-8715979) 67108864, degreeTerms% "15471 1;1\
    5472 -1;31178 -1;39984 -2;45750 -1;44338 -1;45915 -4;47257 -2;34479 -2;42572 -2;42594 -2;4\
    6904 -2;47374 -2;47403 -2;47621 -4;36702 -1;43399 -2;47173 -1;47768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15472 B17664.74;31178 B17664.1;34479 B17664.2;34479 B17664.84;36702 B17664.4;39984 B17664\
      .5;42572 B17664.6;42594 B17664.7;43399 B17664.8;39984 B17664.85;42594 B17664.10;42572 B1\
      7664.11;43399 B17664.81;45750 B17664.13;46904 B17664.14;46904 B17664.86;47173 B17664.16;\
      44338 B17664.66;45915 B17664.18;45915 B17664.87;47257 B17664.63;45915 B17664.21;47374 B1\
      7664.22;47403 B17664.23;47621 B17664.24;45915 B17664.88;47403 B17664.26;47374 B17664.27;\
      47621 B17664.83;47257 B17664.29;47621 B17664.30;47621 B17664.89;47768 B17664.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15474 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-455565) 67108864, degreeTerms% "15474 1;15\
    480 -1;30674 -1;34435 -1;34480 -1;36703 -1;37651 -1;42405 -1;42573 -1;43400 -1;37672 -1;42\
    416 -1;42598 -1;43410 -1;42410 -1;46870 -1;46905 -1;47174 -1;39956 -1;45740 -1;45912 -1;47\
    256 -1;42566 -1;46900 -1;47372 -1;47620 -1;42632 -1;46931 -1;47408 -1;47632 -1;43402 -1;47\
    176 -1;47625 -1;47769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15480 B17664.0;30674 B17664.59;34435 B17664.60;34480 B17664.2;36703 B17664.4;37651 B17664\
      .35;42405 B17664.37;42573 B17664.6;43400 B17664.8;37672 B17664.61;42416 B17664.62;42598 \
      B17664.10;43410 B17664.12;42410 B17664.39;46870 B17664.41;46905 B17664.14;47174 B17664.1\
      6;39956 B17664.51;45740 B17664.90;45912 B17664.18;47256 B17664.63;42566 B17664.43;46900 \
      B17664.45;47372 B17664.64;47620 B17664.24;42632 B17664.55;46931 B17664.82;47408 B17664.2\
      6;47632 B17664.65;43402 B17664.47;47176 B17664.49;47625 B17664.30;47769 B17664.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15474 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-352717) 33554432, degreeTerms% "15474 1;15\
    479 -1;30681 -1;34435 -1;34487 -1;36703 -1;37669 -1;42405 -1;42605 -1;43400 -1;37679 -1;42\
    416 -1;42608 -1;43410 -1;42418 -1;46870 -1;46922 -1;47174 -1;39951 -1;45740 -1;45893 -1;47\
    256 -1;42590 -1;46900 -1;47380 -1;47620 -1;42627 -1;46931 -1;47388 -1;47632 -1;43411 -1;47\
    176 -1;47634 -1;47769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15479 B17664.0;30681 B17664.75;34435 B17664.60;34487 B17664.3;36703 B17664.4;37669 B17664\
      .76;42405 B17664.37;42605 B17664.7;43400 B17664.8;37679 B17664.71;42416 B17664.62;42608 \
      B17664.11;43410 B17664.12;42418 B17664.40;46870 B17664.41;46922 B17664.15;47174 B17664.1\
      6;39951 B17664.52;45740 B17664.90;45893 B17664.19;47256 B17664.63;42590 B17664.44;46900 \
      B17664.45;47380 B17664.23;47620 B17664.24;42627 B17664.56;46931 B17664.82;47388 B17664.2\
      7;47632 B17664.65;43411 B17664.48;47176 B17664.49;47634 B17664.31;47769 B17664.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17712


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15474 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-119261) 4194304, degreeTerms% "15474 1;1547\
    8 -1;31179 -1;34480 -1;34487 -1;36703 -1;39985 -1;42573 -1;42605 -1;43400 -1;40001 -1;4259\
    8 -1;42608 -1;43410 -1;45755 -1;46905 -1;46922 -1;47174 -1;44326 -1;45912 -1;45893 -1;4725\
    6 -1;45910 -1;47372 -1;47380 -1;47620 -1;45938 -1;47408 -1;47388 -1;47632 -1;47260 -1;4762\
    5 -1;47634 -1;47769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15478 B17664.0;31179 B17664.1;34480 B17664.2;34487 B17664.3;36703 B17664.4;39985 B17664.5;4257\
    3 B17664.6;42605 B17664.7;43400 B17664.8;40001 B17664.9;42598 B17664.10;42608 B17664.11;43410 \
    B17664.12;45755 B17664.13;46905 B17664.14;46922 B17664.15;47174 B17664.16;44326 B17664.91;4591\
    2 B17664.18;45893 B17664.19;47256 B17664.63;45910 B17664.21;47372 B17664.64;47380 B17664.23;47\
    620 B17664.24;45938 B17664.88;47408 B17664.26;47388 B17664.27;47632 B17664.65;47260 B17664.29;\
    47625 B17664.30;47634 B17664.31;47769 B17664.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15474 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-303675) 33554432, degreeTerms% "15474 1;15477 -\
    1;30676 -1;37651 -1;37669 -1;42405 -1;39985 -1;42573 -1;42605 -1;43400 -1;34438 -1;42410 -1;42\
    418 -1;46870 -1;45755 -1;46905 -1;46922 -1;47174 -1;34475 -1;42566 -1;42590 -1;46900 -1;45910 \
    -1;47372 -1;47380 -1;47620 -1;36705 -1;43402 -1;43411 -1;47176 -1;47260 -1;47625 -1;47634 -1;4\
    7769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15477 B17664.0;30676 B17664.34;37651 B17664.35;37669 B17664.76;42405 B17664.37;39985 B176\
      64.5;42573 B17664.6;42605 B17664.7;43400 B17664.8;34438 B17664.38;42410 B17664.39;42418 \
      B17664.40;46870 B17664.41;45755 B17664.13;46905 B17664.14;46922 B17664.15;47174 B17664.1\
      6;34475 B17664.42;42566 B17664.43;42590 B17664.44;46900 B17664.45;45910 B17664.21;47372 \
      B17664.64;47380 B17664.23;47620 B17664.24;36705 B17664.46;43402 B17664.47;43411 B17664.4\
      8;47176 B17664.49;47260 B17664.29;47625 B17664.30;47634 B17664.31;47769 B17664.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15474 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-728039) 67108864, degreeTerms% "15474 1;15476 -\
    1;30696 -1;37672 -1;37679 -1;42416 -1;40001 -1;42598 -1;42608 -1;43410 -1;34438 -1;42410 -1;42\
    418 -1;46870 -1;45755 -1;46905 -1;46922 -1;47174 -1;34502 -1;42632 -1;42627 -1;46931 -1;45938 \
    -1;47408 -1;47388 -1;47632 -1;36705 -1;43402 -1;43411 -1;47176 -1;47260 -1;47625 -1;47634 -1;4\
    7769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15476 B17664.0;30696 B17664.70;37672 B17664.61;37679 B17664.71;42416 B17664.62;40001 B17664.9;\
    42598 B17664.10;42608 B17664.11;43410 B17664.12;34438 B17664.38;42410 B17664.39;42418 B17664.4\
    0;46870 B17664.41;45755 B17664.13;46905 B17664.14;46922 B17664.15;47174 B17664.16;34502 B17664\
    .92;42632 B17664.55;42627 B17664.56;46931 B17664.82;45938 B17664.88;47408 B17664.26;47388 B176\
    64.27;47632 B17664.65;36705 B17664.46;43402 B17664.47;43411 B17664.48;47176 B17664.49;47260 B1\
    7664.29;47625 B17664.30;47634 B17664.31;47769 B17664.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15474 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1010537) 67108864, degreeTerms% "15474 1;15\
    475 -1;31156 -1;39956 -1;39951 -1;45740 -1;44326 -1;45912 -1;45893 -1;47256 -1;34475 -1;42\
    566 -1;42590 -1;46900 -1;45910 -1;47372 -1;47380 -1;47620 -1;34502 -1;42632 -1;42627 -1;46\
    931 -1;45938 -1;47408 -1;47388 -1;47632 -1;36705 -1;43402 -1;43411 -1;47176 -1;47260 -1;47\
    625 -1;47634 -1;47769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15475 B17664.0;31156 B17664.93;39956 B17664.51;39951 B17664.52;45740 B17664.90;44326 B176\
      64.91;45912 B17664.18;45893 B17664.19;47256 B17664.63;34475 B17664.42;42566 B17664.43;42\
      590 B17664.44;46900 B17664.45;45910 B17664.21;47372 B17664.64;47380 B17664.23;47620 B176\
      64.24;34502 B17664.92;42632 B17664.55;42627 B17664.56;46931 B17664.82;45938 B17664.88;47\
      408 B17664.26;47388 B17664.27;47632 B17664.65;36705 B17664.46;43402 B17664.47;43411 B176\
      64.48;47176 B17664.49;47260 B17664.29;47625 B17664.30;47634 B17664.31;47769 B17664.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15481 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-315163) 33554432, degreeTerms% "15481 1;15484 -\
    1;30677 -1;34439 -1;34476 -1;36706 -1;37652 -1;42411 -2;42567 -2;43403 -2;37674 -1;42422 -1;42\
    592 -1;43414 -1;46871 -1;46902 -2;47177 -2;39964 -1;45752 -1;45908 -1;47259 -1;47371 -1;47624 \
    -2;42639 -1;46943 -1;47405 -1;47636 -1;47770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15484 B17664.74;30677 B17664.59;34439 B17664.60;34476 B17664.2;36706 B17664.4;37652 B17664.35;\
    42411 B17664.37;42567 B17664.6;43403 B17664.8;37674 B17664.61;42422 B17664.62;42592 B17664.10;\
    43414 B17664.12;42411 B17664.39;46871 B17664.41;46902 B17664.14;47177 B17664.16;39964 B17664.5\
    1;45752 B17664.53;45908 B17664.18;47259 B17664.63;42567 B17664.43;46902 B17664.45;47371 B17664\
    .22;47624 B17664.24;42639 B17664.55;46943 B17664.57;47405 B17664.26;47636 B17664.65;43403 B176\
    64.47;47177 B17664.49;47624 B17664.30;47770 B17664.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15481 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-60077) 67108864, degreeTerms% "15481 1;1548\
    3 -1;30697 -1;34439 -1;34507 -1;36706 -1;37674 -1;42411 -1;42639 -1;43403 -1;37691 -1;4242\
    2 -2;42642 -2;43414 -2;46871 -1;46943 -2;47177 -2;39968 -1;45752 -1;45930 -1;47259 -1;4259\
    2 -1;46902 -1;47405 -1;47624 -1;47422 -1;47636 -2;47770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15483 B17664.74;30697 B17664.75;34439 B17664.60;34507 B17664.3;36706 B17664.4;37674 B17664.76;\
    42411 B17664.37;42639 B17664.7;43403 B17664.8;37691 B17664.71;42422 B17664.62;42642 B17664.11;\
    43414 B17664.12;42422 B17664.40;46871 B17664.41;46943 B17664.15;47177 B17664.16;39968 B17664.5\
    2;45752 B17664.53;45930 B17664.19;47259 B17664.63;42592 B17664.44;46902 B17664.45;47405 B17664\
    .67;47624 B17664.24;42642 B17664.56;46943 B17664.57;47422 B17664.27;47636 B17664.65;43414 B176\
    64.48;47177 B17664.49;47636 B17664.31;47770 B17664.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15481 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-49193) 4194304, degreeTerms% "15481 1;1548\
    2 -1;31162 -1;34476 -1;34507 -1;36706 -1;39964 -1;42567 -1;42639 -1;43403 -1;39968 -1;4259\
    2 -1;42642 -1;43414 -1;45752 -1;46902 -1;46943 -1;47177 -1;44318 -1;45908 -2;45930 -2;4725\
    9 -2;47371 -1;47405 -2;47624 -2;47422 -1;47636 -2;47770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15482 B17664.74;31162 B17664.1;34476 B17664.2;34507 B17664.3;36706 B17664.4;39964 B17664.5;425\
    67 B17664.6;42639 B17664.7;43403 B17664.8;39968 B17664.9;42592 B17664.10;42642 B17664.11;4341\
    4 B17664.12;45752 B17664.13;46902 B17664.14;46943 B17664.15;47177 B17664.16;44318 B17664.66;45\
    908 B17664.18;45930 B17664.19;47259 B17664.63;45908 B17664.21;47371 B17664.22;47405 B17664.67;\
    47624 B17664.24;45930 B17664.25;47405 B17664.26;47422 B17664.27;47636 B17664.65;47259 B17664.2\
    9;47624 B17664.30;47636 B17664.31;47770 B17664.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15481 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-315163) 33554432, degreeTerms% "15481 1;15484 -\
    1;30677 -1;37652 -1;37674 -1;42411 -2;39964 -1;42567 -2;42639 -1;43403 -2;34439 -1;42422 -1;46\
    871 -1;45752 -1;46902 -2;46943 -1;47177 -2;34476 -1;42592 -1;45908 -1;47371 -1;47405 -1;47624 \
    -2;36706 -1;43414 -1;47259 -1;47636 -1;47770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15484 B17664.74;30677 B17664.59;34439 B17664.60;34476 B17664.2;36706 B17664.4;37652 B17664.35;\
    42411 B17664.37;42567 B17664.6;43403 B17664.8;37674 B17664.61;42422 B17664.62;42592 B17664.10;\
    43414 B17664.12;42411 B17664.39;46871 B17664.41;46902 B17664.14;47177 B17664.16;39964 B17664.5\
    1;45752 B17664.53;45908 B17664.18;47259 B17664.63;42567 B17664.43;46902 B17664.45;47371 B17664\
    .22;47624 B17664.24;42639 B17664.55;46943 B17664.57;47405 B17664.26;47636 B17664.65;43403 B176\
    64.47;47177 B17664.49;47624 B17664.30;47770 B17664.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15481 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-60077) 67108864, degreeTerms% "15481 1;1548\
    3 -1;30697 -1;37674 -1;37691 -1;42422 -2;39968 -1;42592 -1;42642 -2;43414 -2;34439 -1;4241\
    1 -1;46871 -1;45752 -1;46902 -1;46943 -2;47177 -2;34507 -1;42639 -1;45930 -1;47405 -1;4742\
    2 -1;47636 -2;36706 -1;43403 -1;47259 -1;47624 -1;47770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15483 B17664.74;30697 B17664.75;34439 B17664.60;34507 B17664.3;36706 B17664.4;37674 B17664.76;\
    42411 B17664.37;42639 B17664.7;43403 B17664.8;37691 B17664.71;42422 B17664.62;42642 B17664.11;\
    43414 B17664.12;42422 B17664.40;46871 B17664.41;46943 B17664.15;47177 B17664.16;39968 B17664.5\
    2;45752 B17664.53;45930 B17664.19;47259 B17664.63;42592 B17664.44;46902 B17664.45;47405 B17664\
    .67;47624 B17664.24;42642 B17664.56;46943 B17664.57;47422 B17664.27;47636 B17664.65;43414 B176\
    64.48;47177 B17664.49;47636 B17664.31;47770 B17664.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15481 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-49193) 4194304, degreeTerms% "15481 1;1548\
    2 -1;31162 -1;39964 -1;39968 -1;45752 -1;44318 -1;45908 -2;45930 -2;47259 -2;34476 -1;4256\
    7 -1;42592 -1;46902 -1;47371 -1;47405 -2;47624 -2;34507 -1;42639 -1;42642 -1;46943 -1;4742\
    2 -1;47636 -2;36706 -1;43403 -1;43414 -1;47177 -1;47770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15482 B17664.74;31162 B17664.1;34476 B17664.2;34507 B17664.3;36706 B17664.4;39964 B17664.5;425\
    67 B17664.6;42639 B17664.7;43403 B17664.8;39968 B17664.9;42592 B17664.10;42642 B17664.11;4341\
    4 B17664.12;45752 B17664.13;46902 B17664.14;46943 B17664.15;47177 B17664.16;44318 B17664.66;45\
    908 B17664.18;45930 B17664.19;47259 B17664.63;45908 B17664.21;47371 B17664.22;47405 B17664.67;\
    47624 B17664.24;45930 B17664.25;47405 B17664.26;47422 B17664.27;47636 B17664.65;47259 B17664.2\
    9;47624 B17664.30;47636 B17664.31;47770 B17664.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15485 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-33615) 8388608, degreeTerms% "15485 1;1549\
    0 -1;30679 -1;34441 -1;34482 -1;36708 -1;37675 -2;42423 -2;42599 -2;43417 -2;42439 -1;4687\
    9 -1;46918 -1;47180 -1;39943 -1;45736 -1;45884 -1;47252 -1;42620 -2;46926 -2;47375 -2;4762\
    9 -2;43423 -1;47185 -1;47640 -1;47771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15490 B17664.0;30679 B17664.59;34441 B17664.60;34482 B17664.2;36708 B17664.4;37675 B17664\
      .35;42423 B17664.37;42599 B17664.6;43417 B17664.8;37675 B17664.61;42423 B17664.62;42599 \
      B17664.10;43417 B17664.12;42439 B17664.39;46879 B17664.41;46918 B17664.14;47180 B17664.1\
      6;39943 B17664.51;45736 B17664.53;45884 B17664.18;47252 B17664.20;42620 B17664.43;46926 \
      B17664.45;47375 B17664.22;47629 B17664.24;42620 B17664.55;46926 B17664.57;47375 B17664.2\
      6;47629 B17664.28;43423 B17664.47;47185 B17664.49;47640 B17664.30;47771 B17664.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15485 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-230157) 33554432, degreeTerms% "15485 1;15489 \
    -1;30699 -1;34441 -1;34518 -1;36708 -1;37692 -2;42423 -2;42664 -2;43417 -2;42451 -1;46879 -1;4\
    6953 -1;47180 -1;39953 -1;45736 -1;45945 -1;47252 -1;42629 -2;46926 -2;47423 -2;47629 -2;4342\
    7 -1;47185 -1;47647 -1;47771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15489 B17664.0;30699 B17664.75;34441 B17664.60;34518 B17664.3;36708 B17664.4;37692 B17664\
      .36;42423 B17664.37;42664 B17664.7;43417 B17664.8;37692 B17664.71;42423 B17664.62;42664 \
      B17664.11;43417 B17664.12;42451 B17664.40;46879 B17664.41;46953 B17664.15;47180 B17664.1\
      6;39953 B17664.52;45736 B17664.53;45945 B17664.19;47252 B17664.20;42629 B17664.44;46926 \
      B17664.45;47423 B17664.67;47629 B17664.24;42629 B17664.56;46926 B17664.57;47423 B17664.7\
      8;47629 B17664.28;43427 B17664.48;47185 B17664.49;47647 B17664.31;47771 B17664.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15485 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-122921) 8388608, degreeTerms% "15485 1;15488 -\
    1;31181 -1;34482 -1;34518 -1;36708 -1;40002 -2;42599 -2;42664 -2;43417 -2;45770 -1;46918 -1;46\
    953 -1;47180 -1;44319 -1;45884 -1;45945 -1;47252 -1;45932 -2;47375 -2;47423 -2;47629 -2;47263 \
    -1;47640 -1;47647 -1;47771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15488 B17664.0;31181 B17664.1;34482 B17664.2;34518 B17664.3;36708 B17664.4;40002 B17664.5;4259\
    9 B17664.6;42664 B17664.7;43417 B17664.8;40002 B17664.9;42599 B17664.10;42664 B17664.11;43417 \
    B17664.12;45770 B17664.13;46918 B17664.14;46953 B17664.15;47180 B17664.16;44319 B17664.17;4588\
    4 B17664.18;45945 B17664.19;47252 B17664.20;45932 B17664.21;47375 B17664.22;47423 B17664.67;47\
    629 B17664.24;45932 B17664.25;47375 B17664.26;47423 B17664.78;47629 B17664.28;47263 B17664.29;\
    47640 B17664.30;47647 B17664.31;47771 B17664.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15485 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (347295) 67108864, degreeTerms% "15485 1;15487 -\
    1;30703 -1;37675 -1;37692 -1;42423 -1;40002 -1;42599 -1;42664 -1;43417 -1;34453 -1;42439 -1;42\
    451 -1;46879 -1;45770 -1;46918 -1;46953 -1;47180 -1;34497 -1;42620 -1;42629 -1;46926 -1;45932 \
    -1;47375 -1;47423 -1;47629 -1;36716 -1;43423 -1;43427 -1;47185 -1;47263 -1;47640 -1;47647 -1;4\
    7771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15487 B17664.33;30703 B17664.34;37675 B17664.35;37692 B17664.36;42423 B17664.37;40002 B17\
      664.5;42599 B17664.6;42664 B17664.7;43417 B17664.8;34453 B17664.38;42439 B17664.39;4245\
      1 B17664.40;46879 B17664.41;45770 B17664.13;46918 B17664.14;46953 B17664.15;47180 B17664\
      .16;34497 B17664.42;42620 B17664.43;42629 B17664.44;46926 B17664.45;45932 B17664.21;4737\
      5 B17664.22;47423 B17664.67;47629 B17664.24;36716 B17664.46;43423 B17664.47;43427 B17664\
      .48;47185 B17664.49;47263 B17664.29;47640 B17664.30;47647 B17664.31;47771 B17664.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (347295) 67108864, degreeTerms% "15485 1;15487 -\
    1;30703 -1;37675 -1;37692 -1;42423 -1;40002 -1;42599 -1;42664 -1;43417 -1;34453 -1;42439 -1;42\
    451 -1;46879 -1;45770 -1;46918 -1;46953 -1;47180 -1;34497 -1;42620 -1;42629 -1;46926 -1;45932 \
    -1;47375 -1;47423 -1;47629 -1;36716 -1;43423 -1;43427 -1;47185 -1;47263 -1;47640 -1;47647 -1;4\
    7771 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15485 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-866997) 67108864, degreeTerms% "15485 1;15486 \
    -1;31150 -1;39943 -1;39953 -1;45736 -1;44319 -1;45884 -1;45945 -1;47252 -1;34497 -2;42620 -2;4\
    2629 -2;46926 -2;45932 -2;47375 -2;47423 -2;47629 -2;36716 -1;43423 -1;43427 -1;47185 -1;4726\
    3 -1;47640 -1;47647 -1;47771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15486 B17664.0;31150 B17664.50;39943 B17664.51;39953 B17664.52;45736 B17664.53;44319 B176\
      64.17;45884 B17664.18;45945 B17664.19;47252 B17664.20;34497 B17664.42;42620 B17664.43;42\
      629 B17664.44;46926 B17664.45;45932 B17664.21;47375 B17664.22;47423 B17664.67;47629 B176\
      64.24;34497 B17664.54;42620 B17664.55;42629 B17664.56;46926 B17664.57;45932 B17664.25;47\
      375 B17664.26;47423 B17664.78;47629 B17664.28;36716 B17664.46;43423 B17664.47;43427 B176\
      64.48;47185 B17664.49;47263 B17664.29;47640 B17664.30;47647 B17664.31;47771 B17664.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17712
end
end

/- ENReplay.Batches.Degree.B0277 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17728


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15491 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-300767) 16777216, degreeTerms% "15491 1;15495 -\
    1;30682 -1;34443 -1;34488 -1;36710 -1;37680 -2;42425 -2;42609 -2;43418 -2;42442 -1;46880 -1;46\
    923 -1;47181 -1;39944 -1;45739 -1;45891 -1;47255 -1;42621 -2;46927 -2;47386 -2;47631 -2;43424 \
    -1;47186 -1;47643 -1;47772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15495 B17664.58;30682 B17664.59;34443 B17664.60;34488 B17664.2;36710 B17664.4;37680 B17664.35;\
    42425 B17664.37;42609 B17664.6;43418 B17664.8;37680 B17664.61;42425 B17664.62;42609 B17664.10;\
    43418 B17664.12;42442 B17664.39;46880 B17664.41;46923 B17664.14;47181 B17664.16;39944 B17664.5\
    1;45739 B17664.53;45891 B17664.18;47255 B17664.20;42621 B17664.43;46927 B17664.45;47386 B17664\
    .22;47631 B17664.24;42621 B17664.55;46927 B17664.57;47386 B17664.26;47631 B17664.28;43424 B176\
    64.47;47186 B17664.49;47643 B17664.30;47772 B17664.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-300767) 16777216, degreeTerms% "15491 1;15495 -\
    1;30682 -1;34443 -1;34488 -1;36710 -1;37680 -2;42425 -2;42609 -2;43418 -2;42442 -1;46880 -1;46\
    923 -1;47181 -1;39944 -1;45739 -1;45891 -1;47255 -1;42621 -2;46927 -2;47386 -2;47631 -2;43424 \
    -1;47186 -1;47643 -1;47772 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15491 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1155285) 67108864, degreeTerms% "15491 1;15494 \
    -1;31182 -1;34488 -2;36710 -1;40003 -2;42609 -4;43418 -2;45771 -1;46923 -2;47181 -1;44320 -1;4\
    5891 -2;47255 -1;45933 -2;47386 -4;47631 -2;47265 -1;47643 -2;47772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15494 B17664.0;31182 B17664.1;34488 B17664.2;34488 B17664.3;36710 B17664.4;40003 B17664.5;4260\
    9 B17664.6;42609 B17664.7;43418 B17664.8;40003 B17664.9;42609 B17664.10;42609 B17664.11;43418 \
    B17664.12;45771 B17664.13;46923 B17664.14;46923 B17664.15;47181 B17664.16;44320 B17664.17;4589\
    1 B17664.18;45891 B17664.19;47255 B17664.20;45933 B17664.21;47386 B17664.22;47386 B17664.23;47\
    631 B17664.24;45933 B17664.25;47386 B17664.26;47386 B17664.27;47631 B17664.28;47265 B17664.29;\
    47643 B17664.30;47643 B17664.69;47772 B17664.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15491 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1034375) 67108864, degreeTerms% "15491 1;15493 \
    -1;30704 -1;37680 -2;42425 -1;40003 -1;42609 -2;43418 -1;34454 -1;42442 -2;46880 -1;45771 -1;4\
    6923 -2;47181 -1;34498 -1;42621 -2;46927 -1;45933 -1;47386 -2;47631 -1;36717 -1;43424 -2;4718\
    6 -1;47265 -1;47643 -2;47772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15493 B17664.72;30704 B17664.34;37680 B17664.35;37680 B17664.36;42425 B17664.37;40003 B17\
      664.5;42609 B17664.6;42609 B17664.7;43418 B17664.8;34454 B17664.38;42442 B17664.39;4244\
      2 B17664.40;46880 B17664.41;45771 B17664.13;46923 B17664.14;46923 B17664.15;47181 B17664\
      .16;34498 B17664.42;42621 B17664.43;42621 B17664.44;46927 B17664.45;45933 B17664.21;4738\
      6 B17664.22;47386 B17664.23;47631 B17664.24;36717 B17664.46;43424 B17664.47;43424 B17664\
      .48;47186 B17664.49;47265 B17664.29;47643 B17664.30;47643 B17664.69;47772 B17664.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1034375) 67108864, degreeTerms% "15491 1;15493 \
    -1;30704 -1;37680 -2;42425 -1;40003 -1;42609 -2;43418 -1;34454 -1;42442 -2;46880 -1;45771 -1;4\
    6923 -2;47181 -1;34498 -1;42621 -2;46927 -1;45933 -1;47386 -2;47631 -1;36717 -1;43424 -2;4718\
    6 -1;47265 -1;47643 -2;47772 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15491 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-469765) 33554432, degreeTerms% "15491 1;15492 -\
    1;31151 -1;39944 -2;45739 -1;44320 -1;45891 -2;47255 -1;34498 -2;42621 -4;46927 -2;45933 -2;47\
    386 -4;47631 -2;36717 -1;43424 -2;47186 -1;47265 -1;47643 -2;47772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15492 B17664.0;31151 B17664.50;39944 B17664.51;39944 B17664.52;45739 B17664.53;44320 B176\
      64.17;45891 B17664.18;45891 B17664.19;47255 B17664.20;34498 B17664.42;42621 B17664.43;42\
      621 B17664.44;46927 B17664.45;45933 B17664.21;47386 B17664.22;47386 B17664.23;47631 B176\
      64.24;34498 B17664.54;42621 B17664.55;42621 B17664.56;46927 B17664.57;45933 B17664.25;47\
      386 B17664.26;47386 B17664.27;47631 B17664.28;36717 B17664.46;43424 B17664.47;43424 B176\
      64.48;47186 B17664.49;47265 B17664.29;47643 B17664.30;47643 B17664.69;47772 B17664.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15496 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-566613) 67108864, degreeTerms% "15496 1;15499 -\
    1;30683 -1;34445 -1;34484 -1;36712 -1;37677 -1;42427 -2;42601 -2;43419 -2;37681 -1;42430 -1;42\
    602 -1;43420 -1;46881 -1;46919 -2;47182 -2;39952 -1;45744 -1;45889 -1;47259 -1;47379 -1;47633 \
    -2;42628 -1;46932 -1;47384 -1;47636 -1;47773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15499 B17664.74;30683 B17664.59;34445 B17664.60;34484 B17664.2;36712 B17664.4;37677 B17664.35;\
    42427 B17664.37;42601 B17664.6;43419 B17664.8;37681 B17664.61;42430 B17664.62;42602 B17664.10;\
    43420 B17664.12;42427 B17664.39;46881 B17664.41;46919 B17664.14;47182 B17664.16;39952 B17664.5\
    1;45744 B17664.53;45889 B17664.18;47259 B17664.20;42601 B17664.43;46919 B17664.45;47379 B17664\
    .22;47633 B17664.24;42628 B17664.55;46932 B17664.57;47384 B17664.26;47636 B17664.28;43419 B176\
    64.47;47182 B17664.49;47633 B17664.30;47773 B17664.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15496 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-769849) 67108864, degreeTerms% "15496 1;15498 -\
    1;30700 -1;34445 -1;34503 -1;36712 -1;37681 -1;42427 -1;42628 -1;43419 -1;37693 -1;42430 -2;42\
    636 -2;43420 -2;46881 -1;46932 -2;47182 -2;39961 -1;45744 -1;45935 -1;47259 -1;42602 -1;46919 \
    -1;47384 -1;47633 -1;47425 -1;47636 -2;47773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15498 B17664.74;30700 B17664.75;34445 B17664.60;34503 B17664.3;36712 B17664.4;37681 B17664.76;\
    42427 B17664.37;42628 B17664.7;43419 B17664.8;37693 B17664.71;42430 B17664.62;42636 B17664.11;\
    43420 B17664.12;42430 B17664.40;46881 B17664.41;46932 B17664.15;47182 B17664.16;39961 B17664.5\
    2;45744 B17664.53;45935 B17664.19;47259 B17664.20;42602 B17664.44;46919 B17664.45;47384 B17664\
    .67;47633 B17664.24;42636 B17664.56;46932 B17664.57;47425 B17664.27;47636 B17664.28;43420 B176\
    64.48;47182 B17664.49;47636 B17664.69;47773 B17664.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15496 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-757407) 67108864, degreeTerms% "15496 1;15497 -\
    1;31157 -1;34484 -1;34503 -1;36712 -1;39952 -1;42601 -1;42628 -1;43419 -1;39961 -1;42602 -1;42\
    636 -1;43420 -1;45744 -1;46919 -1;46932 -1;47182 -1;44322 -1;45889 -2;45935 -2;47259 -2;47379 \
    -1;47384 -2;47633 -2;47425 -1;47636 -2;47773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15497 B17664.74;31157 B17664.1;34484 B17664.2;34503 B17664.3;36712 B17664.4;39952 B17664.5;426\
    01 B17664.6;42628 B17664.7;43419 B17664.8;39961 B17664.9;42602 B17664.10;42636 B17664.11;4342\
    0 B17664.12;45744 B17664.13;46919 B17664.14;46932 B17664.15;47182 B17664.16;44322 B17664.66;45\
    889 B17664.18;45935 B17664.19;47259 B17664.20;45889 B17664.21;47379 B17664.22;47384 B17664.67;\
    47633 B17664.24;45935 B17664.25;47384 B17664.26;47425 B17664.27;47636 B17664.28;47259 B17664.6\
    8;47633 B17664.30;47636 B17664.69;47773 B17664.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15496 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-566613) 67108864, degreeTerms% "15496 1;15499 -\
    1;30683 -1;37677 -1;37681 -1;42427 -2;39952 -1;42601 -2;42628 -1;43419 -2;34445 -1;42430 -1;46\
    881 -1;45744 -1;46919 -2;46932 -1;47182 -2;34484 -1;42602 -1;45889 -1;47379 -1;47384 -1;47633 \
    -2;36712 -1;43420 -1;47259 -1;47636 -1;47773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15499 B17664.74;30683 B17664.59;34445 B17664.60;34484 B17664.2;36712 B17664.4;37677 B17664.35;\
    42427 B17664.37;42601 B17664.6;43419 B17664.8;37681 B17664.61;42430 B17664.62;42602 B17664.10;\
    43420 B17664.12;42427 B17664.39;46881 B17664.41;46919 B17664.14;47182 B17664.16;39952 B17664.5\
    1;45744 B17664.53;45889 B17664.18;47259 B17664.20;42601 B17664.43;46919 B17664.45;47379 B17664\
    .22;47633 B17664.24;42628 B17664.55;46932 B17664.57;47384 B17664.26;47636 B17664.28;43419 B176\
    64.47;47182 B17664.49;47633 B17664.30;47773 B17664.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15496 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-769849) 67108864, degreeTerms% "15496 1;15498 \
    -1;30700 -1;37681 -1;37693 -1;42430 -2;39961 -1;42602 -1;42636 -2;43420 -2;34445 -1;42427 -1;4\
    6881 -1;45744 -1;46919 -1;46932 -2;47182 -2;34503 -1;42628 -1;45935 -1;47384 -1;47425 -1;4763\
    6 -2;36712 -1;43419 -1;47259 -1;47633 -1;47773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15498 B17664.74;30700 B17664.75;34445 B17664.60;34503 B17664.3;36712 B17664.4;37681 B17664.76;\
    42427 B17664.37;42628 B17664.7;43419 B17664.8;37693 B17664.71;42430 B17664.62;42636 B17664.11;\
    43420 B17664.12;42430 B17664.40;46881 B17664.41;46932 B17664.15;47182 B17664.16;39961 B17664.5\
    2;45744 B17664.53;45935 B17664.19;47259 B17664.20;42602 B17664.44;46919 B17664.45;47384 B17664\
    .67;47633 B17664.24;42636 B17664.56;46932 B17664.57;47425 B17664.27;47636 B17664.28;43420 B176\
    64.48;47182 B17664.49;47636 B17664.69;47773 B17664.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15496 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-757407) 67108864, degreeTerms% "15496 1;15497 \
    -1;31157 -1;39952 -1;39961 -1;45744 -1;44322 -1;45889 -2;45935 -2;47259 -2;34484 -1;42601 -1;4\
    2602 -1;46919 -1;47379 -1;47384 -2;47633 -2;34503 -1;42628 -1;42636 -1;46932 -1;47425 -1;4763\
    6 -2;36712 -1;43419 -1;43420 -1;47182 -1;47773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15497 B17664.74;31157 B17664.1;34484 B17664.2;34503 B17664.3;36712 B17664.4;39952 B17664.5;426\
    01 B17664.6;42628 B17664.7;43419 B17664.8;39961 B17664.9;42602 B17664.10;42636 B17664.11;4342\
    0 B17664.12;45744 B17664.13;46919 B17664.14;46932 B17664.15;47182 B17664.16;44322 B17664.66;45\
    889 B17664.18;45935 B17664.19;47259 B17664.20;45889 B17664.21;47379 B17664.22;47384 B17664.67;\
    47633 B17664.24;45935 B17664.25;47384 B17664.26;47425 B17664.27;47636 B17664.28;47259 B17664.6\
    8;47633 B17664.30;47636 B17664.69;47773 B17664.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15500 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-265541) 67108864, degreeTerms% "15500 1;15505 \
    -1;30684 -1;34446 -1;34485 -1;36713 -1;37682 -2;42431 -2;42603 -2;43421 -2;42443 -1;46882 -1;4\
    6921 -1;47183 -1;39945 -1;45742 -1;45888 -1;47258 -1;42622 -2;46929 -2;47383 -2;47635 -2;4342\
    5 -1;47187 -1;47642 -1;47774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15505 B17664.0;30684 B17664.59;34446 B17664.60;34485 B17664.2;36713 B17664.4;37682 B17664\
      .35;42431 B17664.37;42603 B17664.6;43421 B17664.8;37682 B17664.61;42431 B17664.62;42603 \
      B17664.10;43421 B17664.12;42443 B17664.39;46882 B17664.41;46921 B17664.14;47183 B17664.1\
      6;39945 B17664.51;45742 B17664.53;45888 B17664.18;47258 B17664.20;42622 B17664.43;46929 \
      B17664.45;47383 B17664.22;47635 B17664.24;42622 B17664.55;46929 B17664.57;47383 B17664.2\
      6;47635 B17664.28;43425 B17664.47;47187 B17664.49;47642 B17664.30;47774 B17664.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15500 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-549839) 67108864, degreeTerms% "15500 1;15504 \
    -1;30701 -1;34446 -1;34508 -1;36713 -1;37694 -2;42431 -2;42643 -2;43421 -2;42452 -1;46882 -1;4\
    6944 -1;47183 -1;39954 -1;45742 -1;45928 -1;47258 -1;42630 -2;46929 -2;47420 -2;47635 -2;4342\
    9 -1;47187 -1;47648 -1;47774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15504 B17664.0;30701 B17664.75;34446 B17664.60;34508 B17664.3;36713 B17664.4;37694 B17664\
      .36;42431 B17664.37;42643 B17664.7;43421 B17664.8;37694 B17664.71;42431 B17664.62;42643 \
      B17664.11;43421 B17664.12;42452 B17664.40;46882 B17664.41;46944 B17664.15;47183 B17664.1\
      6;39954 B17664.52;45742 B17664.53;45928 B17664.19;47258 B17664.20;42630 B17664.44;46929 \
      B17664.45;47420 B17664.67;47635 B17664.24;42630 B17664.56;46929 B17664.57;47420 B17664.7\
      8;47635 B17664.28;43429 B17664.48;47187 B17664.49;47648 B17664.69;47774 B17664.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15500 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-461433) 67108864, degreeTerms% "15500 1;15503 \
    -1;31163 -1;34485 -1;34508 -1;36713 -1;39969 -2;42603 -2;42643 -2;43421 -2;45765 -1;46921 -1;4\
    6944 -1;47183 -1;44315 -1;45888 -1;45928 -1;47258 -1;45926 -2;47383 -2;47420 -2;47635 -2;4726\
    4 -1;47642 -1;47648 -1;47774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15503 B17664.0;31163 B17664.1;34485 B17664.2;34508 B17664.3;36713 B17664.4;39969 B17664.5;4260\
    3 B17664.6;42643 B17664.7;43421 B17664.8;39969 B17664.9;42603 B17664.10;42643 B17664.11;43421 \
    B17664.12;45765 B17664.13;46921 B17664.14;46944 B17664.15;47183 B17664.16;44315 B17664.17;4588\
    8 B17664.18;45928 B17664.19;47258 B17664.20;45926 B17664.21;47383 B17664.22;47420 B17664.67;47\
    635 B17664.24;45926 B17664.25;47383 B17664.26;47420 B17664.78;47635 B17664.28;47264 B17664.68;\
    47642 B17664.30;47648 B17664.69;47774 B17664.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15500 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-381843) 67108864, degreeTerms% "15500 1;15\
    502 -1;30705 -1;37682 -1;37694 -1;42431 -1;39969 -1;42603 -1;42643 -1;43421 -1;34455 -1;42\
    443 -1;42452 -1;46882 -1;45765 -1;46921 -1;46944 -1;47183 -1;34499 -1;42622 -1;42630 -1;46\
    929 -1;45926 -1;47383 -1;47420 -1;47635 -1;36718 -1;43425 -1;43429 -1;47187 -1;47264 -1;47\
    642 -1;47648 -1;47774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15502 B17664.33;30705 B17664.34;37682 B17664.35;37694 B17664.36;42431 B17664.37;39969 B17\
      664.5;42603 B17664.6;42643 B17664.7;43421 B17664.8;34455 B17664.38;42443 B17664.39;4245\
      2 B17664.40;46882 B17664.41;45765 B17664.13;46921 B17664.14;46944 B17664.15;47183 B17664\
      .16;34499 B17664.42;42622 B17664.43;42630 B17664.44;46929 B17664.45;45926 B17664.21;4738\
      3 B17664.22;47420 B17664.67;47635 B17664.24;36718 B17664.46;43425 B17664.47;43429 B17664\
      .48;47187 B17664.49;47264 B17664.68;47642 B17664.30;47648 B17664.69;47774 B17664.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17744


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15500 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-381843) 67108864, degreeTerms% "15500 1;15502 -\
    1;30705 -1;37682 -1;37694 -1;42431 -1;39969 -1;42603 -1;42643 -1;43421 -1;34455 -1;42443 -1;42\
    452 -1;46882 -1;45765 -1;46921 -1;46944 -1;47183 -1;34499 -1;42622 -1;42630 -1;46929 -1;45926 \
    -1;47383 -1;47420 -1;47635 -1;36718 -1;43425 -1;43429 -1;47187 -1;47264 -1;47642 -1;47648 -1;4\
    7774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15502 B17664.33;30705 B17664.34;37682 B17664.35;37694 B17664.36;42431 B17664.37;39969 B17\
      664.5;42603 B17664.6;42643 B17664.7;43421 B17664.8;34455 B17664.38;42443 B17664.39;4245\
      2 B17664.40;46882 B17664.41;45765 B17664.13;46921 B17664.14;46944 B17664.15;47183 B17664\
      .16;34499 B17664.42;42622 B17664.43;42630 B17664.44;46929 B17664.45;45926 B17664.21;4738\
      3 B17664.22;47420 B17664.67;47635 B17664.24;36718 B17664.46;43425 B17664.47;43429 B17664\
      .48;47187 B17664.49;47264 B17664.68;47642 B17664.30;47648 B17664.69;47774 B17664.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15500 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-396945) 33554432, degreeTerms% "15500 1;15501 -\
    1;31152 -1;39945 -1;39954 -1;45742 -1;44315 -1;45888 -1;45928 -1;47258 -1;34499 -2;42622 -2;42\
    630 -2;46929 -2;45926 -2;47383 -2;47420 -2;47635 -2;36718 -1;43425 -1;43429 -1;47187 -1;47264 \
    -1;47642 -1;47648 -1;47774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15501 B17664.0;31152 B17664.50;39945 B17664.51;39954 B17664.52;45742 B17664.53;44315 B176\
      64.17;45888 B17664.18;45928 B17664.19;47258 B17664.20;34499 B17664.42;42622 B17664.43;42\
      630 B17664.44;46929 B17664.45;45926 B17664.21;47383 B17664.22;47420 B17664.67;47635 B176\
      64.24;34499 B17664.54;42622 B17664.55;42630 B17664.56;46929 B17664.57;45926 B17664.25;47\
      383 B17664.26;47420 B17664.78;47635 B17664.28;36718 B17664.46;43425 B17664.47;43429 B176\
      64.48;47187 B17664.49;47264 B17664.68;47642 B17664.30;47648 B17664.69;47774 B17664.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15506 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-199103) 16777216, degreeTerms% "15506 1;15508 -\
    1;30707 -1;34457 -1;34505 -1;36720 -1;37695 -2;42453 -3;42637 -4;43432 -3;46883 -1;46942 -3;47\
    190 -2;39962 -1;45763 -1;45925 -1;47263 -1;47419 -2;47647 -3;47775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15508 B17664.73;30707 B17664.59;34457 B17664.60;34505 B17664.2;36720 B17664.4;37695 B17664.35;\
    42453 B17664.37;42637 B17664.6;43432 B17664.8;37695 B17664.61;42453 B17664.62;42637 B17664.10;\
    43432 B17664.12;42453 B17664.39;46883 B17664.41;46942 B17664.14;47190 B17664.16;39962 B17664.5\
    1;45763 B17664.53;45925 B17664.18;47263 B17664.20;42637 B17664.43;46942 B17664.45;47419 B17664\
    .22;47647 B17664.24;42637 B17664.55;46942 B17664.57;47419 B17664.26;47647 B17664.28;43432 B176\
    64.47;47190 B17664.49;47647 B17664.30;47775 B17664.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-199103) 16777216, degreeTerms% "15506 1;15508 -\
    1;30707 -1;34457 -1;34505 -1;36720 -1;37695 -2;42453 -3;42637 -4;43432 -3;46883 -1;46942 -3;47\
    190 -2;39962 -1;45763 -1;45925 -1;47263 -1;47419 -2;47647 -3;47775 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15506 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1152815) 33554432, degreeTerms% "15506 1;15507 \
    -1;31159 -1;34505 -2;36720 -1;39962 -2;42637 -4;43432 -2;45763 -1;46942 -2;47190 -1;44314 -1;4\
    5925 -4;47263 -2;47419 -4;47647 -4;47775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15507 B17664.74;31159 B17664.1;34505 B17664.2;34505 B17664.3;36720 B17664.4;39962 B17664.5;426\
    37 B17664.6;42637 B17664.7;43432 B17664.8;39962 B17664.9;42637 B17664.10;42637 B17664.11;4343\
    2 B17664.12;45763 B17664.13;46942 B17664.14;46942 B17664.15;47190 B17664.16;44314 B17664.66;45\
    925 B17664.18;45925 B17664.19;47263 B17664.20;45925 B17664.21;47419 B17664.22;47419 B17664.23;\
    47647 B17664.24;45925 B17664.25;47419 B17664.26;47419 B17664.27;47647 B17664.28;47263 B17664.6\
    8;47647 B17664.30;47647 B17664.69;47775 B17664.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15506 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-199103) 16777216, degreeTerms% "15506 1;15508 -\
    1;30707 -1;37695 -2;42453 -3;39962 -1;42637 -4;43432 -3;34457 -1;46883 -1;45763 -1;46942 -3;47\
    190 -2;34505 -1;45925 -1;47419 -2;47647 -3;36720 -1;47263 -1;47775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15508 B17664.73;30707 B17664.59;34457 B17664.60;34505 B17664.2;36720 B17664.4;37695 B17664.35;\
    42453 B17664.37;42637 B17664.6;43432 B17664.8;37695 B17664.61;42453 B17664.62;42637 B17664.10;\
    43432 B17664.12;42453 B17664.39;46883 B17664.41;46942 B17664.14;47190 B17664.16;39962 B17664.5\
    1;45763 B17664.53;45925 B17664.18;47263 B17664.20;42637 B17664.43;46942 B17664.45;47419 B17664\
    .22;47647 B17664.24;42637 B17664.55;46942 B17664.57;47419 B17664.26;47647 B17664.28;43432 B176\
    64.47;47190 B17664.49;47647 B17664.30;47775 B17664.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-199103) 16777216, degreeTerms% "15506 1;15508 -\
    1;30707 -1;37695 -2;42453 -3;39962 -1;42637 -4;43432 -3;34457 -1;46883 -1;45763 -1;46942 -3;47\
    190 -2;34505 -1;45925 -1;47419 -2;47647 -3;36720 -1;47263 -1;47775 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15506 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1152815) 33554432, degreeTerms% "15506 1;15507 \
    -1;31159 -1;39962 -2;45763 -1;44314 -1;45925 -4;47263 -2;34505 -2;42637 -4;46942 -2;47419 -4;4\
    7647 -4;36720 -1;43432 -2;47190 -1;47775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15507 B17664.74;31159 B17664.1;34505 B17664.2;34505 B17664.3;36720 B17664.4;39962 B17664.5;426\
    37 B17664.6;42637 B17664.7;43432 B17664.8;39962 B17664.9;42637 B17664.10;42637 B17664.11;4343\
    2 B17664.12;45763 B17664.13;46942 B17664.14;46942 B17664.15;47190 B17664.16;44314 B17664.66;45\
    925 B17664.18;45925 B17664.19;47263 B17664.20;45925 B17664.21;47419 B17664.22;47419 B17664.23;\
    47647 B17664.24;45925 B17664.25;47419 B17664.26;47419 B17664.27;47647 B17664.28;47263 B17664.6\
    8;47647 B17664.30;47647 B17664.69;47775 B17664.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15509 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1071093) 33554432, degreeTerms% "15509 1;15514 \
    -1;30710 -1;34521 -1;34532 -1;36724 -1;37761 -2;42665 -2;42694 -2;43436 -2;43036 -1;46960 -1;4\
    6972 -1;47194 -1;40521 -1;45956 -1;45979 -1;47270 -1;43223 -2;47432 -2;47448 -2;47656 -2;4358\
    4 -1;47738 -1;47751 -1;47806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15514 B17664.94;30710 B17664.95;34521 B17664.96;34532 B17664.97;36724 B17664.98;37761 B17\
      664.99;42665 B17664.100;42694 B17664.101;43436 B17664.102;37761 B17664.103;42665 B17664.\
      104;42694 B17664.105;43436 B17664.106;43036 B17664.107;46960 B17664.108;46972 B17664.109\
      \x3b47194 B17664.110;40521 B17664.111;45956 B17664.112;45979 B17664.113;47270 B17664.114\
      \x3b43223 B17664.115;47432 B17664.116;47448 B17664.117;47656 B17664.118;43223 B17664.119\
      \x3b47432 B17664.120;47448 B17664.121;47656 B17664.122;43584 B17664.123;47738 B17664.124\
      \x3b47751 B17664.125;47806 B17664.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15509 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1665875) 67108864, degreeTerms% "15509 1;15513 \
    -1;31185 -1;34521 -1;34593 -1;36724 -1;40109 -2;42665 -2;42785 -2;43436 -2;46271 -1;46960 -1;4\
    7048 -1;47194 -1;44411 -1;45956 -1;46102 -1;47270 -1;46735 -2;47432 -2;47505 -2;47656 -2;4765\
    2 -1;47738 -1;47776 -1;47806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15513 B17664.94;31185 B17664.127;34521 B17664.96;34593 B17664.128;36724 B17664.98;40109 B17664\
    .129;42665 B17664.100;42785 B17664.130;43436 B17664.102;40109 B17664.131;42665 B17664.104;4278\
    5 B17664.132;43436 B17664.106;46271 B17664.133;46960 B17664.108;47048 B17664.134;47194 B17664.\
    110;44411 B17664.135;45956 B17664.112;46102 B17664.136;47270 B17664.114;46735 B17664.137;4743\
    2 B17664.116;47505 B17664.138;47656 B17664.118;46735 B17664.139;47432 B17664.120;47505 B17664.\
    140;47656 B17664.122;47652 B17664.141;47738 B17664.124;47776 B17664.142;47806 B17664.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15509 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-488803) 16777216, degreeTerms% "15509 1;15512 \
    -1;31222 -1;34532 -1;34593 -1;36724 -1;40185 -2;42694 -2;42785 -2;43436 -2;46326 -1;46972 -1;4\
    7048 -1;47194 -1;44459 -1;45979 -1;46102 -1;47270 -1;46774 -2;47448 -2;47505 -2;47656 -2;4765\
    4 -1;47751 -1;47776 -1;47806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15512 B17664.94;31222 B17664.143;34532 B17664.97;34593 B17664.128;36724 B17664.98;40185 B17664\
    .144;42694 B17664.101;42785 B17664.130;43436 B17664.102;40185 B17664.145;42694 B17664.105;4278\
    5 B17664.132;43436 B17664.106;46326 B17664.146;46972 B17664.109;47048 B17664.134;47194 B17664.\
    110;44459 B17664.147;45979 B17664.113;46102 B17664.136;47270 B17664.114;46774 B17664.148;4744\
    8 B17664.117;47505 B17664.138;47656 B17664.118;46774 B17664.149;47448 B17664.121;47505 B17664.\
    140;47656 B17664.122;47654 B17664.150;47751 B17664.125;47776 B17664.142;47806 B17664.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15509 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1418449) 67108864, degreeTerms% "15509 1;1\
    5511 -1;36943 -1;37761 -1;40109 -1;42665 -1;40185 -1;42694 -1;42785 -1;43436 -1;40619 -1;4\
    3036 -1;46271 -1;46960 -1;46326 -1;46972 -1;47048 -1;47194 -1;40752 -1;43223 -1;46735 -1;4\
    7432 -1;46774 -1;47448 -1;47505 -1;47656 -1;43434 -1;43584 -1;47652 -1;47738 -1;47654 -1;4\
    7751 -1;47776 -1;47806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15511 B17664.151;36943 B17664.152;37761 B17664.99;40109 B17664.129;42665 B17664.100;40185 B176\
    64.144;42694 B17664.101;42785 B17664.130;43436 B17664.102;40619 B17664.153;43036 B17664.107;46\
    271 B17664.133;46960 B17664.108;46326 B17664.146;46972 B17664.109;47048 B17664.134;47194 B1766\
    4.110;40752 B17664.154;43223 B17664.115;46735 B17664.137;47432 B17664.116;46774 B17664.148;474\
    48 B17664.117;47505 B17664.138;47656 B17664.118;43434 B17664.155;43584 B17664.123;47652 B17664\
    .141;47738 B17664.124;47654 B17664.150;47751 B17664.125;47776 B17664.142;47806 B17664.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1418449) 67108864, degreeTerms% "15509 1;1\
    5511 -1;36943 -1;37761 -1;40109 -1;42665 -1;40185 -1;42694 -1;42785 -1;43436 -1;40619 -1;4\
    3036 -1;46271 -1;46960 -1;46326 -1;46972 -1;47048 -1;47194 -1;40752 -1;43223 -1;46735 -1;4\
    7432 -1;46774 -1;47448 -1;47505 -1;47656 -1;43434 -1;43584 -1;47652 -1;47738 -1;47654 -1;4\
    7751 -1;47776 -1;47806 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15509 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-811423) 33554432, degreeTerms% "15509 1;15510 \
    -1;38054 -1;40521 -1;44411 -1;45956 -1;44459 -1;45979 -1;46102 -1;47270 -1;40752 -2;43223 -2;4\
    6735 -2;47432 -2;46774 -2;47448 -2;47505 -2;47656 -2;43434 -1;43584 -1;47652 -1;47738 -1;4765\
    4 -1;47751 -1;47776 -1;47806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15510 B17664.94;38054 B17664.156;40521 B17664.111;44411 B17664.135;45956 B17664.112;44459 B176\
    64.147;45979 B17664.113;46102 B17664.136;47270 B17664.114;40752 B17664.154;43223 B17664.115;46\
    735 B17664.137;47432 B17664.116;46774 B17664.148;47448 B17664.117;47505 B17664.138;47656 B1766\
    4.118;40752 B17664.157;43223 B17664.119;46735 B17664.139;47432 B17664.120;46774 B17664.149;474\
    48 B17664.121;47505 B17664.140;47656 B17664.122;43434 B17664.155;43584 B17664.123;47652 B17664\
    .141;47738 B17664.124;47654 B17664.150;47751 B17664.125;47776 B17664.142;47806 B17664.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15515 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (120851) 67108864, degreeTerms% "15515 1;15519 -\
    1;30711 -1;34522 -2;36725 -1;37762 -2;42667 -4;43437 -2;43037 -1;46961 -2;47195 -1;40522 -1;45\
    958 -2;47271 -1;43224 -2;47434 -4;47657 -2;43585 -1;47740 -2;47807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15519 B17664.94;30711 B17664.95;34522 B17664.96;34522 B17664.97;36725 B17664.98;37762 B17\
      664.99;42667 B17664.100;42667 B17664.101;43437 B17664.102;37762 B17664.103;42667 B17664.\
      104;42667 B17664.105;43437 B17664.106;43037 B17664.107;46961 B17664.108;46961 B17664.109\
      \x3b47195 B17664.110;40522 B17664.111;45958 B17664.112;45958 B17664.113;47271 B17664.114\
      \x3b43224 B17664.115;47434 B17664.116;47434 B17664.117;47657 B17664.118;43224 B17664.119\
      \x3b47434 B17664.120;47434 B17664.121;47657 B17664.122;43585 B17664.123;47740 B17664.124\
      \x3b47740 B17664.125;47807 B17664.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15515 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (143319) 67108864, degreeTerms% "15515 1;15518 -\
    1;31189 -1;34522 -1;34597 -1;36725 -1;40117 -2;42667 -2;42790 -2;43437 -2;46278 -1;46961 -1;47\
    052 -1;47195 -1;44417 -1;45958 -1;46105 -1;47271 -1;46741 -2;47434 -2;47510 -2;47657 -2;47653 \
    -1;47740 -1;47777 -1;47807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15518 B17664.158;31189 B17664.127;34522 B17664.96;34597 B17664.128;36725 B17664.98;40117 B1766\
    4.129;42667 B17664.100;42790 B17664.130;43437 B17664.102;40117 B17664.131;42667 B17664.104;427\
    90 B17664.132;43437 B17664.106;46278 B17664.133;46961 B17664.108;47052 B17664.134;47195 B17664\
    .110;44417 B17664.135;45958 B17664.112;46105 B17664.136;47271 B17664.114;46741 B17664.137;4743\
    4 B17664.116;47510 B17664.138;47657 B17664.118;46741 B17664.139;47434 B17664.120;47510 B17664.\
    140;47657 B17664.122;47653 B17664.141;47740 B17664.124;47777 B17664.159;47807 B17664.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17760


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15515 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (143319) 67108864, degreeTerms% "15515 1;1551\
    8 -1;31189 -1;34522 -1;34597 -1;36725 -1;40117 -2;42667 -2;42790 -2;43437 -2;46278 -1;4696\
    1 -1;47052 -1;47195 -1;44417 -1;45958 -1;46105 -1;47271 -1;46741 -2;47434 -2;47510 -2;4765\
    7 -2;47653 -1;47740 -1;47777 -1;47807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15518 B17664.158;31189 B17664.127;34522 B17664.96;34597 B17664.128;36725 B17664.98;40117 B1766\
    4.129;42667 B17664.100;42790 B17664.130;43437 B17664.102;40117 B17664.131;42667 B17664.104;427\
    90 B17664.132;43437 B17664.106;46278 B17664.133;46961 B17664.108;47052 B17664.134;47195 B17664\
    .110;44417 B17664.135;45958 B17664.112;46105 B17664.136;47271 B17664.114;46741 B17664.137;4743\
    4 B17664.116;47510 B17664.138;47657 B17664.118;46741 B17664.139;47434 B17664.120;47510 B17664.\
    140;47657 B17664.122;47653 B17664.141;47740 B17664.124;47777 B17664.159;47807 B17664.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15515 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (34939) 33554432, degreeTerms% "15515 1;1551\
    7 -1;36944 -1;37762 -1;40117 -2;42667 -2;42790 -1;43437 -1;40620 -1;43037 -1;46278 -2;4696\
    1 -2;47052 -1;47195 -1;40753 -1;43224 -1;46741 -2;47434 -2;47510 -1;47657 -1;43435 -1;4358\
    5 -1;47653 -2;47740 -2;47777 -1;47807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15517 B17664.151;36944 B17664.152;37762 B17664.99;40117 B17664.129;42667 B17664.100;40117 B176\
    64.144;42667 B17664.101;42790 B17664.130;43437 B17664.102;40620 B17664.153;43037 B17664.107;46\
    278 B17664.133;46961 B17664.108;46278 B17664.146;46961 B17664.109;47052 B17664.134;47195 B1766\
    4.110;40753 B17664.154;43224 B17664.115;46741 B17664.137;47434 B17664.116;46741 B17664.148;474\
    34 B17664.117;47510 B17664.138;47657 B17664.118;43435 B17664.155;43585 B17664.123;47653 B17664\
    .141;47740 B17664.124;47653 B17664.150;47740 B17664.125;47777 B17664.159;47807 B17664.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (34939) 33554432, degreeTerms% "15515 1;1551\
    7 -1;36944 -1;37762 -1;40117 -2;42667 -2;42790 -1;43437 -1;40620 -1;43037 -1;46278 -2;4696\
    1 -2;47052 -1;47195 -1;40753 -1;43224 -1;46741 -2;47434 -2;47510 -1;47657 -1;43435 -1;4358\
    5 -1;47653 -2;47740 -2;47777 -1;47807 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15515 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1009329) 67108864, degreeTerms% "15515 1;15516 \
    -1;38055 -1;40522 -1;44417 -2;45958 -2;46105 -1;47271 -1;40753 -2;43224 -2;46741 -4;47434 -4;4\
    7510 -2;47657 -2;43435 -1;43585 -1;47653 -2;47740 -2;47777 -1;47807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15516 B17664.94;38055 B17664.156;40522 B17664.111;44417 B17664.135;45958 B17664.112;44417 B176\
    64.147;45958 B17664.113;46105 B17664.136;47271 B17664.114;40753 B17664.154;43224 B17664.115;46\
    741 B17664.137;47434 B17664.116;46741 B17664.148;47434 B17664.117;47510 B17664.138;47657 B1766\
    4.118;40753 B17664.157;43224 B17664.119;46741 B17664.139;47434 B17664.120;46741 B17664.149;474\
    34 B17664.121;47510 B17664.140;47657 B17664.122;43435 B17664.155;43585 B17664.123;47653 B17664\
    .141;47740 B17664.124;47653 B17664.150;47740 B17664.125;47777 B17664.159;47807 B17664.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15520 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1433895) 67108864, degreeTerms% "15520 1;15\
    526 -1;30712 -1;34523 -1;34533 -1;36726 -1;37752 -1;42666 -1;42681 -1;43438 -1;37763 -1;42\
    668 -1;42695 -1;43439 -1;43021 -1;46962 -1;46973 -1;47196 -1;40514 -1;45959 -1;45980 -1;47\
    272 -1;43196 -1;47433 -1;47435 -1;47658 -1;43215 -1;47437 -1;47451 -1;47659 -1;43574 -1;47\
    741 -1;47742 -1;47808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15526 B17664.94;30712 B17664.95;34523 B17664.96;34533 B17664.97;36726 B17664.98;37752 B17\
      664.99;42666 B17664.100;42681 B17664.101;43438 B17664.102;37763 B17664.103;42668 B17664.\
      104;42695 B17664.105;43439 B17664.106;43021 B17664.107;46962 B17664.108;46973 B17664.109\
      \x3b47196 B17664.110;40514 B17664.111;45959 B17664.112;45980 B17664.113;47272 B17664.160\
      \x3b43196 B17664.115;47433 B17664.116;47435 B17664.161;47658 B17664.118;43215 B17664.119\
      \x3b47437 B17664.120;47451 B17664.121;47659 B17664.162;43574 B17664.123;47741 B17664.163\
      \x3b47742 B17664.164;47808 B17664.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15520 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1597579) 67108864, degreeTerms% "15520 1;15\
    525 -1;31190 -1;34523 -1;34601 -1;36726 -1;40113 -1;42666 -1;42795 -1;43438 -1;40118 -1;42\
    668 -1;42796 -1;43439 -1;46275 -1;46962 -1;47056 -1;47196 -1;44418 -1;45959 -1;46110 -1;47\
    272 -1;46680 -1;47433 -1;47515 -1;47658 -1;46742 -1;47437 -1;47517 -1;47659 -1;47626 -1;47\
    741 -1;47778 -1;47808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15525 B17664.94;31190 B17664.127;34523 B17664.96;34601 B17664.128;36726 B17664.98;40113 B17664\
    .129;42666 B17664.100;42795 B17664.130;43438 B17664.102;40118 B17664.131;42668 B17664.104;4279\
    6 B17664.132;43439 B17664.106;46275 B17664.133;46962 B17664.108;47056 B17664.134;47196 B17664.\
    110;44418 B17664.135;45959 B17664.112;46110 B17664.136;47272 B17664.160;46680 B17664.137;4743\
    3 B17664.116;47515 B17664.138;47658 B17664.118;46742 B17664.139;47437 B17664.120;47517 B17664.\
    140;47659 B17664.162;47626 B17664.141;47741 B17664.163;47778 B17664.159;47808 B17664.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15520 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1872641) 67108864, degreeTerms% "15520 1;15\
    524 -1;31223 -1;34533 -1;34601 -1;36726 -1;40159 -1;42681 -1;42795 -1;43438 -1;40186 -1;42\
    695 -1;42796 -1;43439 -1;46311 -1;46973 -1;47056 -1;47196 -1;44460 -1;45980 -1;46110 -1;47\
    272 -1;46686 -1;47435 -1;47515 -1;47658 -1;46775 -1;47451 -1;47517 -1;47659 -1;47627 -1;47\
    742 -1;47778 -1;47808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15524 B17664.94;31223 B17664.143;34533 B17664.97;34601 B17664.128;36726 B17664.98;40159 B17664\
    .144;42681 B17664.101;42795 B17664.130;43438 B17664.102;40186 B17664.145;42695 B17664.105;4279\
    6 B17664.132;43439 B17664.106;46311 B17664.146;46973 B17664.109;47056 B17664.134;47196 B17664.\
    110;44460 B17664.147;45980 B17664.113;46110 B17664.136;47272 B17664.160;46686 B17664.148;4743\
    5 B17664.161;47515 B17664.138;47658 B17664.118;46775 B17664.149;47451 B17664.121;47517 B17664.\
    140;47659 B17664.162;47627 B17664.150;47742 B17664.164;47778 B17664.159;47808 B17664.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15520 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1134479) 67108864, degreeTerms% "15520 1;15\
    523 -1;36913 -1;37752 -1;40113 -1;42666 -1;40159 -1;42681 -1;42795 -1;43438 -1;40598 -1;43\
    021 -1;46275 -1;46962 -1;46311 -1;46973 -1;47056 -1;47196 -1;40701 -1;43196 -1;46680 -1;47\
    433 -1;46686 -1;47435 -1;47515 -1;47658 -1;43404 -1;43574 -1;47626 -1;47741 -1;47627 -1;47\
    742 -1;47778 -1;47808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15523 B17664.94;36913 B17664.152;37752 B17664.99;40113 B17664.129;42666 B17664.100;40159 B1766\
    4.144;42681 B17664.101;42795 B17664.130;43438 B17664.102;40598 B17664.153;43021 B17664.107;462\
    75 B17664.133;46962 B17664.108;46311 B17664.146;46973 B17664.109;47056 B17664.134;47196 B17664\
    .110;40701 B17664.154;43196 B17664.115;46680 B17664.137;47433 B17664.116;46686 B17664.148;4743\
    5 B17664.161;47515 B17664.138;47658 B17664.118;43404 B17664.155;43574 B17664.123;47626 B17664.\
    141;47741 B17664.163;47627 B17664.150;47742 B17664.164;47778 B17664.159;47808 B17664.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15520 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-831907) 33554432, degreeTerms% "15520 1;15522 -\
    1;36945 -1;37763 -1;40118 -1;42668 -1;40186 -1;42695 -1;42796 -1;43439 -1;40598 -1;43021 -1;46\
    275 -1;46962 -1;46311 -1;46973 -1;47056 -1;47196 -1;40750 -1;43215 -1;46742 -1;47437 -1;46775 \
    -1;47451 -1;47517 -1;47659 -1;43404 -1;43574 -1;47626 -1;47741 -1;47627 -1;47742 -1;47778 -1;4\
    7808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15522 B17664.94;36945 B17664.165;37763 B17664.103;40118 B17664.131;42668 B17664.104;40186 B176\
    64.145;42695 B17664.105;42796 B17664.132;43439 B17664.106;40598 B17664.153;43021 B17664.107;46\
    275 B17664.133;46962 B17664.108;46311 B17664.146;46973 B17664.109;47056 B17664.134;47196 B1766\
    4.110;40750 B17664.157;43215 B17664.119;46742 B17664.139;47437 B17664.120;46775 B17664.149;474\
    51 B17664.121;47517 B17664.140;47659 B17664.162;43404 B17664.155;43574 B17664.123;47626 B17664\
    .141;47741 B17664.163;47627 B17664.150;47742 B17664.164;47778 B17664.159;47808 B17664.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15520 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1959375) 67108864, degreeTerms% "15520 1;15\
    521 -1;38050 -1;40514 -1;44418 -1;45959 -1;44460 -1;45980 -1;46110 -1;47272 -1;40701 -1;43\
    196 -1;46680 -1;47433 -1;46686 -1;47435 -1;47515 -1;47658 -1;40750 -1;43215 -1;46742 -1;47\
    437 -1;46775 -1;47451 -1;47517 -1;47659 -1;43404 -1;43574 -1;47626 -1;47741 -1;47627 -1;47\
    742 -1;47778 -1;47808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15521 B17664.94;38050 B17664.156;40514 B17664.111;44418 B17664.135;45959 B17664.112;44460 B176\
    64.147;45980 B17664.113;46110 B17664.136;47272 B17664.160;40701 B17664.154;43196 B17664.115;46\
    680 B17664.137;47433 B17664.116;46686 B17664.148;47435 B17664.161;47515 B17664.138;47658 B1766\
    4.118;40750 B17664.157;43215 B17664.119;46742 B17664.139;47437 B17664.120;46775 B17664.149;474\
    51 B17664.121;47517 B17664.140;47659 B17664.162;43404 B17664.155;43574 B17664.123;47626 B17664\
    .141;47741 B17664.163;47627 B17664.150;47742 B17664.164;47778 B17664.159;47808 B17664.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15527 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-955583) 67108864, degreeTerms% "15527 1;15532 \
    -1;30713 -1;34524 -1;34534 -1;36727 -1;37764 -2;42669 -2;42696 -2;43440 -2;43030 -1;46964 -1;4\
    6975 -1;47197 -1;40506 -1;45957 -1;45969 -1;47272 -1;43206 -2;47435 -2;47449 -2;47659 -2;4358\
    0 -1;47742 -1;47752 -1;47809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15532 B17664.94;30713 B17664.95;34524 B17664.96;34534 B17664.97;36727 B17664.98;37764 B17\
      664.99;42669 B17664.100;42696 B17664.101;43440 B17664.102;37764 B17664.103;42669 B17664.\
      104;42696 B17664.105;43440 B17664.106;43030 B17664.107;46964 B17664.108;46975 B17664.109\
      \x3b47197 B17664.110;40506 B17664.111;45957 B17664.112;45969 B17664.113;47272 B17664.114\
      \x3b43206 B17664.115;47435 B17664.116;47449 B17664.117;47659 B17664.118;43206 B17664.119\
      \x3b47435 B17664.120;47449 B17664.121;47659 B17664.122;43580 B17664.123;47742 B17664.124\
      \x3b47752 B17664.164;47809 B17664.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15527 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-498391) 67108864, degreeTerms% "15527 1;15531 \
    -1;31191 -1;34524 -1;34602 -1;36727 -1;40119 -2;42669 -2;42797 -2;43440 -2;46279 -1;46964 -1;4\
    7057 -1;47197 -1;44414 -1;45957 -1;46108 -1;47272 -1;46738 -2;47435 -2;47516 -2;47659 -2;4764\
    4 -1;47742 -1;47779 -1;47809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15531 B17664.94;31191 B17664.127;34524 B17664.96;34602 B17664.128;36727 B17664.98;40119 B17664\
    .129;42669 B17664.100;42797 B17664.130;43440 B17664.102;40119 B17664.131;42669 B17664.104;4279\
    7 B17664.132;43440 B17664.106;46279 B17664.133;46964 B17664.108;47057 B17664.134;47197 B17664.\
    110;44414 B17664.135;45957 B17664.112;46108 B17664.136;47272 B17664.114;46738 B17664.137;4743\
    5 B17664.116;47516 B17664.138;47659 B17664.118;46738 B17664.139;47435 B17664.120;47516 B17664.\
    140;47659 B17664.122;47644 B17664.141;47742 B17664.124;47779 B17664.159;47809 B17664.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15527 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-456849) 67108864, degreeTerms% "15527 1;15530 \
    -1;31224 -1;34534 -1;34602 -1;36727 -1;40187 -2;42696 -2;42797 -2;43440 -2;46327 -1;46975 -1;4\
    7057 -1;47197 -1;44444 -1;45969 -1;46108 -1;47272 -1;46762 -2;47449 -2;47516 -2;47659 -2;4764\
    5 -1;47752 -1;47779 -1;47809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15530 B17664.94;31224 B17664.143;34534 B17664.97;34602 B17664.128;36727 B17664.98;40187 B17664\
    .144;42696 B17664.101;42797 B17664.130;43440 B17664.102;40187 B17664.145;42696 B17664.105;4279\
    7 B17664.132;43440 B17664.106;46327 B17664.146;46975 B17664.109;47057 B17664.134;47197 B17664.\
    110;44444 B17664.147;45969 B17664.113;46108 B17664.136;47272 B17664.114;46762 B17664.148;4744\
    9 B17664.117;47516 B17664.138;47659 B17664.118;46762 B17664.149;47449 B17664.121;47516 B17664.\
    140;47659 B17664.122;47645 B17664.150;47752 B17664.164;47779 B17664.159;47809 B17664.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15527 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-47331) 4194304, degreeTerms% "15527 1;1552\
    9 -1;36946 -1;37764 -1;40119 -1;42669 -1;40187 -1;42696 -1;42797 -1;43440 -1;40617 -1;4303\
    0 -1;46279 -1;46964 -1;46327 -1;46975 -1;47057 -1;47197 -1;40735 -1;43206 -1;46738 -1;4743\
    5 -1;46762 -1;47449 -1;47516 -1;47659 -1;43426 -1;43580 -1;47644 -1;47742 -1;47645 -1;4775\
    2 -1;47779 -1;47809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15529 B17664.151;36946 B17664.152;37764 B17664.99;40119 B17664.129;42669 B17664.100;40187 B176\
    64.144;42696 B17664.101;42797 B17664.130;43440 B17664.102;40617 B17664.153;43030 B17664.107;46\
    279 B17664.133;46964 B17664.108;46327 B17664.146;46975 B17664.109;47057 B17664.134;47197 B1766\
    4.110;40735 B17664.154;43206 B17664.115;46738 B17664.137;47435 B17664.116;46762 B17664.148;474\
    49 B17664.117;47516 B17664.138;47659 B17664.118;43426 B17664.155;43580 B17664.123;47644 B17664\
    .141;47742 B17664.124;47645 B17664.150;47752 B17664.164;47779 B17664.159;47809 B17664.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-47331) 4194304, degreeTerms% "15527 1;1552\
    9 -1;36946 -1;37764 -1;40119 -1;42669 -1;40187 -1;42696 -1;42797 -1;43440 -1;40617 -1;4303\
    0 -1;46279 -1;46964 -1;46327 -1;46975 -1;47057 -1;47197 -1;40735 -1;43206 -1;46738 -1;4743\
    5 -1;46762 -1;47449 -1;47516 -1;47659 -1;43426 -1;43580 -1;47644 -1;47742 -1;47645 -1;4775\
    2 -1;47779 -1;47809 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15527 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-217943) 33554432, degreeTerms% "15527 1;15528 \
    -1;38031 -1;40506 -1;44414 -1;45957 -1;44444 -1;45969 -1;46108 -1;47272 -1;40735 -2;43206 -2;4\
    6738 -2;47435 -2;46762 -2;47449 -2;47516 -2;47659 -2;43426 -1;43580 -1;47644 -1;47742 -1;4764\
    5 -1;47752 -1;47779 -1;47809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15528 B17664.94;38031 B17664.156;40506 B17664.111;44414 B17664.135;45957 B17664.112;44444 B176\
    64.147;45969 B17664.113;46108 B17664.136;47272 B17664.114;40735 B17664.154;43206 B17664.115;46\
    738 B17664.137;47435 B17664.116;46762 B17664.148;47449 B17664.117;47516 B17664.138;47659 B1766\
    4.118;40735 B17664.157;43206 B17664.119;46738 B17664.139;47435 B17664.120;46762 B17664.149;474\
    49 B17664.121;47516 B17664.140;47659 B17664.122;43426 B17664.155;43580 B17664.123;47644 B17664\
    .141;47742 B17664.124;47645 B17664.150;47752 B17664.164;47779 B17664.159;47809 B17664.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17776


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15533 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1131565) 33554432, degreeTerms% "15533 1;15\
    539 -1;30715 -1;34526 -1;34539 -1;36728 -1;37766 -1;42671 -1;42702 -1;43441 -1;37770 -1;42\
    672 -1;42705 -1;43442 -1;43040 -1;46965 -1;46979 -1;47198 -1;40528 -1;45962 -1;45987 -1;47\
    273 -1;43227 -1;47438 -1;47456 -1;47660 -1;43233 -1;47441 -1;47460 -1;47661 -1;43587 -1;47\
    744 -1;47756 -1;47814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15539 B17664.94;30715 B17664.95;34526 B17664.96;34539 B17664.97;36728 B17664.98;37766 B17\
      664.99;42671 B17664.100;42702 B17664.101;43441 B17664.102;37770 B17664.103;42672 B17664.\
      104;42705 B17664.105;43442 B17664.106;43040 B17664.107;46965 B17664.108;46979 B17664.109\
      \x3b47198 B17664.110;40528 B17664.111;45962 B17664.112;45987 B17664.113;47273 B17664.160\
      \x3b43227 B17664.115;47438 B17664.116;47456 B17664.117;47660 B17664.118;43233 B17664.119\
      \x3b47441 B17664.120;47460 B17664.121;47661 B17664.162;43587 B17664.123;47744 B17664.124\
      \x3b47756 B17664.125;47814 B17664.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15533 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-109597) 4194304, degreeTerms% "15533 1;1553\
    8 -1;31186 -1;34526 -1;34594 -1;36728 -1;40096 -1;42671 -1;42786 -1;43441 -1;40110 -1;4267\
    2 -1;42787 -1;43442 -1;46258 -1;46965 -1;47049 -1;47198 -1;44412 -1;45962 -1;46103 -1;4727\
    3 -1;46666 -1;47438 -1;47506 -1;47660 -1;46736 -1;47441 -1;47509 -1;47661 -1;47626 -1;4774\
    4 -1;47778 -1;47814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15538 B17664.94;31186 B17664.127;34526 B17664.96;34594 B17664.128;36728 B17664.98;40096 B17664\
    .129;42671 B17664.100;42786 B17664.130;43441 B17664.102;40110 B17664.131;42672 B17664.104;4278\
    7 B17664.132;43442 B17664.106;46258 B17664.133;46965 B17664.108;47049 B17664.134;47198 B17664.\
    110;44412 B17664.135;45962 B17664.112;46103 B17664.136;47273 B17664.160;46666 B17664.137;4743\
    8 B17664.116;47506 B17664.138;47660 B17664.118;46736 B17664.139;47441 B17664.120;47509 B17664.\
    140;47661 B17664.162;47626 B17664.166;47744 B17664.124;47778 B17664.142;47814 B17664.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15533 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-85061) 4194304, degreeTerms% "15533 1;1553\
    7 -1;31225 -1;34539 -1;34594 -1;36728 -1;40167 -1;42702 -1;42786 -1;43441 -1;40188 -1;4270\
    5 -1;42787 -1;43442 -1;46318 -1;46979 -1;47049 -1;47198 -1;44461 -1;45987 -1;46103 -1;4727\
    3 -1;46699 -1;47456 -1;47506 -1;47660 -1;46776 -1;47460 -1;47509 -1;47661 -1;47639 -1;4775\
    6 -1;47778 -1;47814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15537 B17664.94;31225 B17664.143;34539 B17664.97;34594 B17664.128;36728 B17664.98;40167 B17664\
    .144;42702 B17664.101;42786 B17664.130;43441 B17664.102;40188 B17664.145;42705 B17664.105;4278\
    7 B17664.132;43442 B17664.106;46318 B17664.146;46979 B17664.109;47049 B17664.134;47198 B17664.\
    110;44461 B17664.147;45987 B17664.113;46103 B17664.136;47273 B17664.160;46699 B17664.148;4745\
    6 B17664.117;47506 B17664.138;47660 B17664.118;46776 B17664.149;47460 B17664.121;47509 B17664.\
    140;47661 B17664.162;47639 B17664.167;47756 B17664.125;47778 B17664.142;47814 B17664.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15533 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1816567) 67108864, degreeTerms% "15533 1;15\
    536 -1;36922 -1;37766 -1;40096 -1;42671 -1;40167 -1;42702 -1;42786 -1;43441 -1;40607 -1;43\
    040 -1;46258 -1;46965 -1;46318 -1;46979 -1;47049 -1;47198 -1;40720 -1;43227 -1;46666 -1;47\
    438 -1;46699 -1;47456 -1;47506 -1;47660 -1;43415 -1;43587 -1;47626 -1;47744 -1;47639 -1;47\
    756 -1;47778 -1;47814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15536 B17664.94;36922 B17664.152;37766 B17664.99;40096 B17664.129;42671 B17664.100;40167 B1766\
    4.144;42702 B17664.101;42786 B17664.130;43441 B17664.102;40607 B17664.153;43040 B17664.107;462\
    58 B17664.133;46965 B17664.108;46318 B17664.146;46979 B17664.109;47049 B17664.134;47198 B17664\
    .110;40720 B17664.154;43227 B17664.115;46666 B17664.137;47438 B17664.116;46699 B17664.148;4745\
    6 B17664.117;47506 B17664.138;47660 B17664.118;43415 B17664.155;43587 B17664.123;47626 B17664.\
    166;47744 B17664.124;47639 B17664.167;47756 B17664.125;47778 B17664.142;47814 B17664.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15533 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1068549) 33554432, degreeTerms% "15533 1;15\
    535 -1;36947 -1;37770 -1;40110 -1;42672 -1;40188 -1;42705 -1;42787 -1;43442 -1;40607 -1;43\
    040 -1;46258 -1;46965 -1;46318 -1;46979 -1;47049 -1;47198 -1;40754 -1;43233 -1;46736 -1;47\
    441 -1;46776 -1;47460 -1;47509 -1;47661 -1;43415 -1;43587 -1;47626 -1;47744 -1;47639 -1;47\
    756 -1;47778 -1;47814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15535 B17664.94;36947 B17664.165;37770 B17664.103;40110 B17664.131;42672 B17664.104;40188 B176\
    64.145;42705 B17664.105;42787 B17664.132;43442 B17664.106;40607 B17664.153;43040 B17664.107;46\
    258 B17664.133;46965 B17664.108;46318 B17664.146;46979 B17664.109;47049 B17664.134;47198 B1766\
    4.110;40754 B17664.157;43233 B17664.119;46736 B17664.139;47441 B17664.120;46776 B17664.149;474\
    60 B17664.121;47509 B17664.140;47661 B17664.162;43415 B17664.155;43587 B17664.123;47626 B17664\
    .166;47744 B17664.124;47639 B17664.167;47756 B17664.125;47778 B17664.142;47814 B17664.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15533 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-696901) 33554432, degreeTerms% "15533 1;15534 -\
    1;38057 -1;40528 -1;44412 -1;45962 -1;44461 -1;45987 -1;46103 -1;47273 -1;40720 -1;43227 -1;46\
    666 -1;47438 -1;46699 -1;47456 -1;47506 -1;47660 -1;40754 -1;43233 -1;46736 -1;47441 -1;46776 \
    -1;47460 -1;47509 -1;47661 -1;43415 -1;43587 -1;47626 -1;47744 -1;47639 -1;47756 -1;47778 -1;4\
    7814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15534 B17664.94;38057 B17664.156;40528 B17664.111;44412 B17664.135;45962 B17664.112;44461 B176\
    64.147;45987 B17664.113;46103 B17664.136;47273 B17664.160;40720 B17664.154;43227 B17664.115;46\
    666 B17664.137;47438 B17664.116;46699 B17664.148;47456 B17664.117;47506 B17664.138;47660 B1766\
    4.118;40754 B17664.157;43233 B17664.119;46736 B17664.139;47441 B17664.120;46776 B17664.149;474\
    60 B17664.121;47509 B17664.140;47661 B17664.162;43415 B17664.155;43587 B17664.123;47626 B17664\
    .166;47744 B17664.124;47639 B17664.167;47756 B17664.125;47778 B17664.142;47814 B17664.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15540 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-745719) 33554432, degreeTerms% "15540 1;15545 -\
    1;30716 -1;34527 -1;34540 -1;36729 -1;37771 -2;42673 -2;42706 -2;43443 -2;43043 -1;46967 -1;46\
    980 -1;47199 -1;40524 -1;45961 -1;45985 -1;47273 -1;43230 -2;47439 -2;47459 -2;47661 -2;43589 \
    -1;47745 -1;47757 -1;47815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15545 B17664.94;30716 B17664.95;34527 B17664.96;34540 B17664.97;36729 B17664.98;37771 B17\
      664.99;42673 B17664.100;42706 B17664.101;43443 B17664.102;37771 B17664.103;42673 B17664.\
      104;42706 B17664.105;43443 B17664.106;43043 B17664.107;46967 B17664.108;46980 B17664.109\
      \x3b47199 B17664.110;40524 B17664.111;45961 B17664.112;45985 B17664.113;47273 B17664.114\
      \x3b43230 B17664.115;47439 B17664.116;47459 B17664.117;47661 B17664.118;43230 B17664.119\
      \x3b47439 B17664.120;47459 B17664.121;47661 B17664.122;43589 B17664.123;47745 B17664.124\
      \x3b47757 B17664.125;47815 B17664.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15540 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1177891) 67108864, degreeTerms% "15540 1;15544 \
    -1;31187 -1;34527 -1;34595 -1;36729 -1;40111 -2;42673 -2;42789 -2;43443 -2;46272 -1;46967 -1;4\
    7051 -1;47199 -1;44401 -1;45961 -1;46091 -1;47273 -1;46726 -2;47439 -2;47508 -2;47661 -2;4764\
    4 -1;47745 -1;47779 -1;47815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15544 B17664.94;31187 B17664.127;34527 B17664.96;34595 B17664.128;36729 B17664.98;40111 B17664\
    .129;42673 B17664.100;42789 B17664.130;43443 B17664.102;40111 B17664.131;42673 B17664.104;4278\
    9 B17664.132;43443 B17664.106;46272 B17664.133;46967 B17664.108;47051 B17664.134;47199 B17664.\
    110;44401 B17664.135;45961 B17664.112;46091 B17664.136;47273 B17664.114;46726 B17664.137;4743\
    9 B17664.116;47508 B17664.138;47661 B17664.118;46726 B17664.139;47439 B17664.120;47508 B17664.\
    140;47661 B17664.122;47644 B17664.166;47745 B17664.124;47779 B17664.142;47815 B17664.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15540 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1082965) 67108864, degreeTerms% "15540 1;15543 \
    -1;31226 -1;34540 -1;34595 -1;36729 -1;40189 -2;42706 -2;42789 -2;43443 -2;46328 -1;46980 -1;4\
    7051 -1;47199 -1;44450 -1;45985 -1;46091 -1;47273 -1;46767 -2;47459 -2;47508 -2;47661 -2;4765\
    1 -1;47757 -1;47779 -1;47815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15543 B17664.94;31226 B17664.143;34540 B17664.97;34595 B17664.128;36729 B17664.98;40189 B17664\
    .144;42706 B17664.101;42789 B17664.130;43443 B17664.102;40189 B17664.145;42706 B17664.105;4278\
    9 B17664.132;43443 B17664.106;46328 B17664.146;46980 B17664.109;47051 B17664.134;47199 B17664.\
    110;44450 B17664.147;45985 B17664.113;46091 B17664.136;47273 B17664.114;46767 B17664.148;4745\
    9 B17664.117;47508 B17664.138;47661 B17664.118;46767 B17664.149;47459 B17664.121;47508 B17664.\
    140;47661 B17664.122;47651 B17664.167;47757 B17664.125;47779 B17664.142;47815 B17664.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15540 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-930321) 67108864, degreeTerms% "15540 1;15542 -\
    1;36948 -1;37771 -1;40111 -1;42673 -1;40189 -1;42706 -1;42789 -1;43443 -1;40621 -1;43043 -1;46\
    272 -1;46967 -1;46328 -1;46980 -1;47051 -1;47199 -1;40741 -1;43230 -1;46726 -1;47439 -1;46767 \
    -1;47459 -1;47508 -1;47661 -1;43430 -1;43589 -1;47644 -1;47745 -1;47651 -1;47757 -1;47779 -1;4\
    7815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15542 B17664.151;36948 B17664.152;37771 B17664.99;40111 B17664.129;42673 B17664.100;40189 B176\
    64.144;42706 B17664.101;42789 B17664.130;43443 B17664.102;40621 B17664.153;43043 B17664.107;46\
    272 B17664.133;46967 B17664.108;46328 B17664.146;46980 B17664.109;47051 B17664.134;47199 B1766\
    4.110;40741 B17664.154;43230 B17664.115;46726 B17664.137;47439 B17664.116;46767 B17664.148;474\
    59 B17664.117;47508 B17664.138;47661 B17664.118;43430 B17664.155;43589 B17664.123;47644 B17664\
    .166;47745 B17664.124;47651 B17664.167;47757 B17664.125;47779 B17664.142;47815 B17664.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-930321) 67108864, degreeTerms% "15540 1;15\
    542 -1;36948 -1;37771 -1;40111 -1;42673 -1;40189 -1;42706 -1;42789 -1;43443 -1;40621 -1;43\
    043 -1;46272 -1;46967 -1;46328 -1;46980 -1;47051 -1;47199 -1;40741 -1;43230 -1;46726 -1;47\
    439 -1;46767 -1;47459 -1;47508 -1;47661 -1;43430 -1;43589 -1;47644 -1;47745 -1;47651 -1;47\
    757 -1;47779 -1;47815 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15540 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-531893) 33554432, degreeTerms% "15540 1;15541 \
    -1;38038 -1;40524 -1;44401 -1;45961 -1;44450 -1;45985 -1;46091 -1;47273 -1;40741 -2;43230 -2;4\
    6726 -2;47439 -2;46767 -2;47459 -2;47508 -2;47661 -2;43430 -1;43589 -1;47644 -1;47745 -1;4765\
    1 -1;47757 -1;47779 -1;47815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15541 B17664.94;38038 B17664.156;40524 B17664.111;44401 B17664.135;45961 B17664.112;44450 B176\
    64.147;45985 B17664.113;46091 B17664.136;47273 B17664.114;40741 B17664.154;43230 B17664.115;46\
    726 B17664.137;47439 B17664.116;46767 B17664.148;47459 B17664.117;47508 B17664.138;47661 B1766\
    4.118;40741 B17664.157;43230 B17664.119;46726 B17664.139;47439 B17664.120;46767 B17664.149;474\
    59 B17664.121;47508 B17664.140;47661 B17664.122;43430 B17664.155;43589 B17664.123;47644 B17664\
    .166;47745 B17664.124;47651 B17664.167;47757 B17664.125;47779 B17664.142;47815 B17664.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15546 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-318975) 16777216, degreeTerms% "15546 1;15\
    552 -1;30717 -1;34529 -1;34536 -1;36730 -1;37767 -1;42675 -1;42698 -1;43444 -1;37772 -1;42\
    678 -1;42699 -1;43445 -1;43041 -1;46968 -1;46976 -1;47200 -1;40529 -1;45966 -1;45983 -1;47\
    274 -1;43228 -1;47442 -1;47452 -1;47662 -1;43234 -1;47446 -1;47455 -1;47663 -1;43588 -1;47\
    748 -1;47754 -1;47816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15552 B17664.94;30717 B17664.95;34529 B17664.96;34536 B17664.97;36730 B17664.98;37767 B17\
      664.99;42675 B17664.100;42698 B17664.101;43444 B17664.102;37772 B17664.103;42678 B17664.\
      104;42699 B17664.105;43445 B17664.106;43041 B17664.107;46968 B17664.108;46976 B17664.109\
      \x3b47200 B17664.110;40529 B17664.111;45966 B17664.112;45983 B17664.113;47274 B17664.160\
      \x3b43228 B17664.115;47442 B17664.116;47452 B17664.117;47662 B17664.118;43234 B17664.119\
      \x3b47446 B17664.120;47455 B17664.121;47663 B17664.162;43588 B17664.123;47748 B17664.124\
      \x3b47754 B17664.125;47816 B17664.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15546 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-512861) 33554432, degreeTerms% "15546 1;15\
    551 -1;31192 -1;34529 -1;34598 -1;36730 -1;40114 -1;42675 -1;42791 -1;43444 -1;40120 -1;42\
    678 -1;42792 -1;43445 -1;46276 -1;46968 -1;47053 -1;47200 -1;44419 -1;45966 -1;46106 -1;47\
    274 -1;46693 -1;47442 -1;47511 -1;47662 -1;46743 -1;47446 -1;47514 -1;47663 -1;47637 -1;47\
    748 -1;47781 -1;47816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15551 B17664.94;31192 B17664.127;34529 B17664.96;34598 B17664.128;36730 B17664.98;40114 B17664\
    .129;42675 B17664.100;42791 B17664.130;43444 B17664.102;40120 B17664.131;42678 B17664.104;4279\
    2 B17664.132;43445 B17664.106;46276 B17664.133;46968 B17664.108;47053 B17664.134;47200 B17664.\
    110;44419 B17664.135;45966 B17664.112;46106 B17664.136;47274 B17664.160;46693 B17664.137;4744\
    2 B17664.116;47511 B17664.138;47662 B17664.118;46743 B17664.139;47446 B17664.120;47514 B17664.\
    140;47663 B17664.162;47637 B17664.166;47748 B17664.124;47781 B17664.142;47816 B17664.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15546 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1337267) 67108864, degreeTerms% "15546 1;1\
    5550 -1;31199 -1;34536 -1;34598 -1;36730 -1;40104 -1;42698 -1;42791 -1;43444 -1;40129 -1;4\
    2699 -1;42792 -1;43445 -1;46268 -1;46976 -1;47053 -1;47200 -1;44427 -1;45983 -1;46106 -1;4\
    7274 -1;46672 -1;47452 -1;47511 -1;47662 -1;46749 -1;47455 -1;47514 -1;47663 -1;47628 -1;4\
    7754 -1;47781 -1;47816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15550 B17664.94;31199 B17664.143;34536 B17664.97;34598 B17664.128;36730 B17664.98;40104 B17664\
    .144;42698 B17664.101;42791 B17664.130;43444 B17664.102;40129 B17664.145;42699 B17664.105;4279\
    2 B17664.132;43445 B17664.106;46268 B17664.146;46976 B17664.109;47053 B17664.134;47200 B17664.\
    110;44427 B17664.147;45983 B17664.113;46106 B17664.136;47274 B17664.160;46672 B17664.148;4745\
    2 B17664.117;47511 B17664.138;47662 B17664.118;46749 B17664.149;47455 B17664.121;47514 B17664.\
    140;47663 B17664.162;47628 B17664.167;47754 B17664.125;47781 B17664.142;47816 B17664.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15546 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-407163) 16777216, degreeTerms% "15546 1;15\
    549 -1;36923 -1;37767 -1;40114 -1;42675 -1;40104 -1;42698 -1;42791 -1;43444 -1;40608 -1;43\
    041 -1;46276 -1;46968 -1;46268 -1;46976 -1;47053 -1;47200 -1;40721 -1;43228 -1;46693 -1;47\
    442 -1;46672 -1;47452 -1;47511 -1;47662 -1;43416 -1;43588 -1;47637 -1;47748 -1;47628 -1;47\
    754 -1;47781 -1;47816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15549 B17664.94;36923 B17664.168;37767 B17664.99;40114 B17664.129;42675 B17664.100;40104 B1766\
    4.144;42698 B17664.101;42791 B17664.130;43444 B17664.102;40608 B17664.169;43041 B17664.107;462\
    76 B17664.133;46968 B17664.108;46268 B17664.146;46976 B17664.109;47053 B17664.134;47200 B17664\
    .110;40721 B17664.170;43228 B17664.115;46693 B17664.137;47442 B17664.116;46672 B17664.148;4745\
    2 B17664.117;47511 B17664.138;47662 B17664.118;43416 B17664.171;43588 B17664.123;47637 B17664.\
    166;47748 B17664.124;47628 B17664.167;47754 B17664.125;47781 B17664.142;47816 B17664.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17776
end
end

/- ENReplay.Batches.Degree.B0278 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17792


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15546 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1700511) 67108864, degreeTerms% "15546 1;15\
    548 -1;36949 -1;37772 -1;40120 -1;42678 -1;40129 -1;42699 -1;42792 -1;43445 -1;40608 -1;43\
    041 -1;46276 -1;46968 -1;46268 -1;46976 -1;47053 -1;47200 -1;40755 -1;43234 -1;46743 -1;47\
    446 -1;46749 -1;47455 -1;47514 -1;47663 -1;43416 -1;43588 -1;47637 -1;47748 -1;47628 -1;47\
    754 -1;47781 -1;47816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15548 B17664.94;36949 B17664.165;37772 B17664.103;40120 B17664.131;42678 B17664.104;40129 B176\
    64.145;42699 B17664.105;42792 B17664.132;43445 B17664.106;40608 B17664.169;43041 B17664.107;46\
    276 B17664.133;46968 B17664.108;46268 B17664.146;46976 B17664.109;47053 B17664.134;47200 B1766\
    4.110;40755 B17664.157;43234 B17664.119;46743 B17664.139;47446 B17664.120;46749 B17664.149;474\
    55 B17664.121;47514 B17664.140;47663 B17664.162;43416 B17664.171;43588 B17664.123;47637 B17664\
    .166;47748 B17664.124;47628 B17664.167;47754 B17664.125;47781 B17664.142;47816 B17664.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15546 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2046541) 67108864, degreeTerms% "15546 1;15\
    547 -1;38058 -1;40529 -1;44419 -1;45966 -1;44427 -1;45983 -1;46106 -1;47274 -1;40721 -1;43\
    228 -1;46693 -1;47442 -1;46672 -1;47452 -1;47511 -1;47662 -1;40755 -1;43234 -1;46743 -1;47\
    446 -1;46749 -1;47455 -1;47514 -1;47663 -1;43416 -1;43588 -1;47637 -1;47748 -1;47628 -1;47\
    754 -1;47781 -1;47816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15547 B17664.94;38058 B17664.156;40529 B17664.111;44419 B17664.135;45966 B17664.112;44427 B176\
    64.147;45983 B17664.113;46106 B17664.136;47274 B17664.160;40721 B17664.170;43228 B17664.115;46\
    693 B17664.137;47442 B17664.116;46672 B17664.148;47452 B17664.117;47511 B17664.138;47662 B1766\
    4.118;40755 B17664.157;43234 B17664.119;46743 B17664.139;47446 B17664.120;46749 B17664.149;474\
    55 B17664.121;47514 B17664.140;47663 B17664.162;43416 B17664.171;43588 B17664.123;47637 B17664\
    .166;47748 B17664.124;47628 B17664.167;47754 B17664.125;47781 B17664.142;47816 B17664.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15553 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-259403) 16777216, degreeTerms% "15553 1;15558 -\
    1;30718 -1;34530 -1;34537 -1;36731 -1;37773 -2;42679 -2;42700 -2;43446 -2;43044 -1;46969 -1;46\
    978 -1;47201 -1;40525 -1;45964 -1;45982 -1;47274 -1;43231 -2;47445 -2;47453 -2;47663 -2;43590 \
    -1;47749 -1;47755 -1;47817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15558 B17664.94;30718 B17664.95;34530 B17664.96;34537 B17664.97;36731 B17664.98;37773 B17\
      664.99;42679 B17664.100;42700 B17664.101;43446 B17664.102;37773 B17664.103;42679 B17664.\
      104;42700 B17664.105;43446 B17664.106;43044 B17664.107;46969 B17664.108;46978 B17664.109\
      \x3b47201 B17664.110;40525 B17664.111;45964 B17664.112;45982 B17664.113;47274 B17664.114\
      \x3b43231 B17664.115;47445 B17664.116;47453 B17664.117;47663 B17664.118;43231 B17664.119\
      \x3b47445 B17664.120;47453 B17664.121;47663 B17664.122;43590 B17664.123;47749 B17664.124\
      \x3b47755 B17664.125;47817 B17664.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15553 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-322739) 33554432, degreeTerms% "15553 1;15557 -\
    1;31193 -1;34530 -1;34599 -1;36731 -1;40121 -2;42679 -2;42794 -2;43446 -2;46280 -1;46969 -1;47\
    055 -1;47201 -1;44415 -1;45964 -1;46095 -1;47274 -1;46739 -2;47445 -2;47513 -2;47663 -2;47649 \
    -1;47749 -1;47782 -1;47817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15557 B17664.94;31193 B17664.127;34530 B17664.96;34599 B17664.128;36731 B17664.98;40121 B17664\
    .129;42679 B17664.100;42794 B17664.130;43446 B17664.102;40121 B17664.131;42679 B17664.104;4279\
    4 B17664.132;43446 B17664.106;46280 B17664.133;46969 B17664.108;47055 B17664.134;47201 B17664.\
    110;44415 B17664.135;45964 B17664.112;46095 B17664.172;47274 B17664.114;46739 B17664.137;4744\
    5 B17664.116;47513 B17664.138;47663 B17664.118;46739 B17664.139;47445 B17664.120;47513 B17664.\
    140;47663 B17664.122;47649 B17664.166;47749 B17664.124;47782 B17664.142;47817 B17664.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15553 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-80195) 4194304, degreeTerms% "15553 1;1555\
    6 -1;31209 -1;34537 -1;34599 -1;36731 -1;40140 -2;42700 -2;42794 -2;43446 -2;46287 -1;4697\
    8 -1;47055 -1;47201 -1;44407 -1;45982 -1;46095 -1;47274 -1;46732 -2;47453 -2;47513 -2;4766\
    3 -2;47646 -1;47755 -1;47782 -1;47817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15556 B17664.94;31209 B17664.143;34537 B17664.97;34599 B17664.128;36731 B17664.98;40140 B17664\
    .144;42700 B17664.101;42794 B17664.130;43446 B17664.102;40140 B17664.145;42700 B17664.105;4279\
    4 B17664.132;43446 B17664.106;46287 B17664.146;46978 B17664.109;47055 B17664.134;47201 B17664.\
    110;44407 B17664.147;45982 B17664.113;46095 B17664.172;47274 B17664.114;46732 B17664.148;4745\
    3 B17664.117;47513 B17664.138;47663 B17664.118;46732 B17664.149;47453 B17664.121;47513 B17664.\
    140;47663 B17664.122;47646 B17664.167;47755 B17664.125;47782 B17664.142;47817 B17664.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15553 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-25871) 1048576, degreeTerms% "15553 1;1555\
    5 -1;36950 -1;37773 -1;40121 -1;42679 -1;40140 -1;42700 -1;42794 -1;43446 -1;40622 -1;4304\
    4 -1;46280 -1;46969 -1;46287 -1;46978 -1;47055 -1;47201 -1;40742 -1;43231 -1;46739 -1;4744\
    5 -1;46732 -1;47453 -1;47513 -1;47663 -1;43431 -1;43590 -1;47649 -1;47749 -1;47646 -1;4775\
    5 -1;47782 -1;47817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15555 B17664.151;36950 B17664.152;37773 B17664.99;40121 B17664.129;42679 B17664.100;40140 B176\
    64.144;42700 B17664.101;42794 B17664.130;43446 B17664.102;40622 B17664.153;43044 B17664.107;46\
    280 B17664.133;46969 B17664.108;46287 B17664.146;46978 B17664.109;47055 B17664.134;47201 B1766\
    4.110;40742 B17664.170;43231 B17664.115;46739 B17664.137;47445 B17664.116;46732 B17664.148;474\
    53 B17664.117;47513 B17664.138;47663 B17664.118;43431 B17664.171;43590 B17664.123;47649 B17664\
    .166;47749 B17664.124;47646 B17664.167;47755 B17664.125;47782 B17664.142;47817 B17664.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-25871) 1048576, degreeTerms% "15553 1;1555\
    5 -1;36950 -1;37773 -1;40121 -1;42679 -1;40140 -1;42700 -1;42794 -1;43446 -1;40622 -1;4304\
    4 -1;46280 -1;46969 -1;46287 -1;46978 -1;47055 -1;47201 -1;40742 -1;43231 -1;46739 -1;4744\
    5 -1;46732 -1;47453 -1;47513 -1;47663 -1;43431 -1;43590 -1;47649 -1;47749 -1;47646 -1;4775\
    5 -1;47782 -1;47817 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15553 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1844873) 67108864, degreeTerms% "15553 1;15554 \
    -1;38039 -1;40525 -1;44415 -1;45964 -1;44407 -1;45982 -1;46095 -1;47274 -1;40742 -2;43231 -2;4\
    6739 -2;47445 -2;46732 -2;47453 -2;47513 -2;47663 -2;43431 -1;43590 -1;47649 -1;47749 -1;4764\
    6 -1;47755 -1;47782 -1;47817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15554 B17664.94;38039 B17664.173;40525 B17664.111;44415 B17664.135;45964 B17664.112;44407 B176\
    64.147;45982 B17664.113;46095 B17664.172;47274 B17664.114;40742 B17664.170;43231 B17664.115;46\
    739 B17664.137;47445 B17664.116;46732 B17664.148;47453 B17664.117;47513 B17664.138;47663 B1766\
    4.118;40742 B17664.174;43231 B17664.119;46739 B17664.139;47445 B17664.120;46732 B17664.149;474\
    53 B17664.121;47513 B17664.140;47663 B17664.122;43431 B17664.171;43590 B17664.123;47649 B17664\
    .166;47749 B17664.124;47646 B17664.167;47755 B17664.125;47782 B17664.142;47817 B17664.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15559 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-780229) 33554432, degreeTerms% "15559 1;15564 -\
    1;30719 -1;34531 -1;34541 -1;36732 -1;37768 -2;42676 -2;42703 -2;43447 -2;43039 -1;46970 -1;46\
    981 -1;47202 -1;40527 -1;45967 -1;45988 -1;47275 -1;43226 -2;47444 -2;47458 -2;47665 -2;43586 \
    -1;47750 -1;47758 -1;47818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15564 B17664.94;30719 B17664.95;34531 B17664.96;34541 B17664.97;36732 B17664.98;37768 B17\
      664.99;42676 B17664.100;42703 B17664.101;43447 B17664.102;37768 B17664.103;42676 B17664.\
      104;42703 B17664.105;43447 B17664.106;43039 B17664.107;46970 B17664.108;46981 B17664.109\
      \x3b47202 B17664.110;40527 B17664.111;45967 B17664.112;45988 B17664.113;47275 B17664.160\
      \x3b43226 B17664.115;47444 B17664.116;47458 B17664.117;47665 B17664.118;43226 B17664.119\
      \x3b47444 B17664.120;47458 B17664.121;47665 B17664.122;43586 B17664.123;47750 B17664.124\
      \x3b47758 B17664.125;47818 B17664.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15559 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-981955) 67108864, degreeTerms% "15559 1;15563 -\
    1;31194 -1;34531 -1;34603 -1;36732 -1;40115 -2;42676 -2;42798 -2;43447 -2;46274 -1;46970 -1;47\
    058 -1;47202 -1;44420 -1;45967 -1;46111 -1;47275 -1;46705 -2;47444 -2;47519 -2;47665 -2;47612 \
    -1;47750 -1;47783 -1;47818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15563 B17664.94;31194 B17664.127;34531 B17664.96;34603 B17664.128;36732 B17664.98;40115 B17664\
    .129;42676 B17664.100;42798 B17664.130;43447 B17664.102;40115 B17664.131;42676 B17664.104;4279\
    8 B17664.132;43447 B17664.106;46274 B17664.133;46970 B17664.108;47058 B17664.134;47202 B17664.\
    110;44420 B17664.135;45967 B17664.112;46111 B17664.136;47275 B17664.160;46705 B17664.137;4744\
    4 B17664.116;47519 B17664.138;47665 B17664.118;46705 B17664.139;47444 B17664.120;47519 B17664.\
    140;47665 B17664.122;47612 B17664.141;47750 B17664.124;47783 B17664.142;47818 B17664.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15559 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2030601) 67108864, degreeTerms% "15559 1;1\
    5562 -1;31227 -1;34541 -1;34603 -1;36732 -1;40174 -2;42703 -2;42798 -2;43447 -2;46302 -1;4\
    6981 -1;47058 -1;47202 -1;44462 -1;45988 -1;46111 -1;47275 -1;46711 -2;47458 -2;47519 -2;4\
    7665 -2;47613 -1;47758 -1;47783 -1;47818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15562 B17664.94;31227 B17664.143;34541 B17664.97;34603 B17664.128;36732 B17664.98;40174 B17664\
    .144;42703 B17664.101;42798 B17664.130;43447 B17664.102;40174 B17664.145;42703 B17664.105;4279\
    8 B17664.132;43447 B17664.106;46302 B17664.146;46981 B17664.109;47058 B17664.134;47202 B17664.\
    110;44462 B17664.147;45988 B17664.113;46111 B17664.136;47275 B17664.160;46711 B17664.148;4745\
    8 B17664.117;47519 B17664.138;47665 B17664.118;46711 B17664.149;47458 B17664.121;47519 B17664.\
    140;47665 B17664.122;47613 B17664.150;47758 B17664.125;47783 B17664.142;47818 B17664.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15559 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-306371) 16777216, degreeTerms% "15559 1;15\
    561 -1;36932 -1;37768 -1;40115 -1;42676 -1;40174 -1;42703 -1;42798 -1;43447 -1;40589 -1;43\
    039 -1;46274 -1;46970 -1;46302 -1;46981 -1;47058 -1;47202 -1;40710 -1;43226 -1;46705 -1;47\
    444 -1;46711 -1;47458 -1;47519 -1;47665 -1;43394 -1;43586 -1;47612 -1;47750 -1;47613 -1;47\
    758 -1;47783 -1;47818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15561 B17664.151;36932 B17664.152;37768 B17664.99;40115 B17664.129;42676 B17664.100;40174 B176\
    64.144;42703 B17664.101;42798 B17664.130;43447 B17664.102;40589 B17664.153;43039 B17664.107;46\
    274 B17664.133;46970 B17664.108;46302 B17664.146;46981 B17664.109;47058 B17664.134;47202 B1766\
    4.110;40710 B17664.154;43226 B17664.115;46705 B17664.137;47444 B17664.116;46711 B17664.148;474\
    58 B17664.117;47519 B17664.138;47665 B17664.118;43394 B17664.155;43586 B17664.123;47612 B17664\
    .141;47750 B17664.124;47613 B17664.150;47758 B17664.125;47783 B17664.142;47818 B17664.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-306371) 16777216, degreeTerms% "15559 1;15\
    561 -1;36932 -1;37768 -1;40115 -1;42676 -1;40174 -1;42703 -1;42798 -1;43447 -1;40589 -1;43\
    039 -1;46274 -1;46970 -1;46302 -1;46981 -1;47058 -1;47202 -1;40710 -1;43226 -1;46705 -1;47\
    444 -1;46711 -1;47458 -1;47519 -1;47665 -1;43394 -1;43586 -1;47612 -1;47750 -1;47613 -1;47\
    758 -1;47783 -1;47818 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15559 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-505941) 33554432, degreeTerms% "15559 1;15560 \
    -1;38056 -1;40527 -1;44420 -1;45967 -1;44462 -1;45988 -1;46111 -1;47275 -1;40710 -2;43226 -2;4\
    6705 -2;47444 -2;46711 -2;47458 -2;47519 -2;47665 -2;43394 -1;43586 -1;47612 -1;47750 -1;4761\
    3 -1;47758 -1;47783 -1;47818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15560 B17664.94;38056 B17664.156;40527 B17664.111;44420 B17664.135;45967 B17664.112;44462 B176\
    64.147;45988 B17664.113;46111 B17664.136;47275 B17664.160;40710 B17664.154;43226 B17664.115;46\
    705 B17664.137;47444 B17664.116;46711 B17664.148;47458 B17664.117;47519 B17664.138;47665 B1766\
    4.118;40710 B17664.157;43226 B17664.119;46705 B17664.139;47444 B17664.120;46711 B17664.149;474\
    58 B17664.121;47519 B17664.140;47665 B17664.122;43394 B17664.155;43586 B17664.123;47612 B17664\
    .141;47750 B17664.124;47613 B17664.150;47758 B17664.125;47783 B17664.142;47818 B17664.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15565 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2273001) 67108864, degreeTerms% "15565 1;1\
    5570 -1;30720 -1;34542 -2;36733 -1;37751 -1;42680 -2;43448 -1;37774 -1;42707 -2;43455 -1;4\
    3018 -1;46983 -2;47203 -1;40512 -1;45989 -2;47276 -1;43193 -1;47432 -2;47666 -1;43214 -1;4\
    7462 -2;47677 -1;43571 -1;47738 -2;47819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15570 B17664.94;30720 B17664.95;34542 B17664.96;34542 B17664.97;36733 B17664.98;37751 B17\
      664.99;42680 B17664.100;42680 B17664.101;43448 B17664.102;37774 B17664.103;42707 B17664.\
      104;42707 B17664.105;43455 B17664.106;43018 B17664.107;46983 B17664.108;46983 B17664.109\
      \x3b47203 B17664.110;40512 B17664.111;45989 B17664.112;45989 B17664.113;47276 B17664.160\
      \x3b43193 B17664.115;47432 B17664.175;47432 B17664.161;47666 B17664.118;43214 B17664.119\
      \x3b47462 B17664.176;47462 B17664.177;47677 B17664.162;43571 B17664.123;47738 B17664.163\
      \x3b47738 B17664.164;47819 B17664.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15565 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-780961) 33554432, degreeTerms% "15565 1;15\
    569 -1;31228 -1;34542 -1;34628 -1;36733 -1;40155 -1;42680 -1;42816 -1;43448 -1;40190 -1;42\
    707 -1;42819 -1;43455 -1;46305 -1;46983 -1;47088 -1;47203 -1;44463 -1;45989 -1;46136 -1;47\
    276 -1;46675 -1;47432 -1;47539 -1;47666 -1;46777 -1;47462 -1;47548 -1;47677 -1;47614 -1;47\
    738 -1;47784 -1;47819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15569 B17664.158;31228 B17664.127;34542 B17664.96;34628 B17664.128;36733 B17664.98;40155 B1766\
    4.129;42680 B17664.100;42816 B17664.130;43448 B17664.102;40190 B17664.131;42707 B17664.104;428\
    19 B17664.132;43455 B17664.106;46305 B17664.133;46983 B17664.108;47088 B17664.134;47203 B17664\
    .110;44463 B17664.135;45989 B17664.112;46136 B17664.136;47276 B17664.160;46675 B17664.137;4743\
    2 B17664.175;47539 B17664.138;47666 B17664.118;46777 B17664.139;47462 B17664.176;47548 B17664.\
    140;47677 B17664.162;47614 B17664.141;47738 B17664.163;47784 B17664.159;47819 B17664.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17808


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15565 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-780961) 33554432, degreeTerms% "15565 1;15569 -\
    1;31228 -1;34542 -1;34628 -1;36733 -1;40155 -1;42680 -1;42816 -1;43448 -1;40190 -1;42707 -1;42\
    819 -1;43455 -1;46305 -1;46983 -1;47088 -1;47203 -1;44463 -1;45989 -1;46136 -1;47276 -1;46675 \
    -1;47432 -1;47539 -1;47666 -1;46777 -1;47462 -1;47548 -1;47677 -1;47614 -1;47738 -1;47784 -1;4\
    7819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15569 B17664.158;31228 B17664.127;34542 B17664.96;34628 B17664.128;36733 B17664.98;40155 B1766\
    4.129;42680 B17664.100;42816 B17664.130;43448 B17664.102;40190 B17664.131;42707 B17664.104;428\
    19 B17664.132;43455 B17664.106;46305 B17664.133;46983 B17664.108;47088 B17664.134;47203 B17664\
    .110;44463 B17664.135;45989 B17664.112;46136 B17664.136;47276 B17664.160;46675 B17664.137;4743\
    2 B17664.175;47539 B17664.138;47666 B17664.118;46777 B17664.139;47462 B17664.176;47548 B17664.\
    140;47677 B17664.162;47614 B17664.141;47738 B17664.163;47784 B17664.159;47819 B17664.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15565 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1727239) 67108864, degreeTerms% "15565 1;15568 \
    -1;36909 -1;37751 -1;40155 -2;42680 -2;42816 -1;43448 -1;40591 -1;43018 -1;46305 -2;46983 -2;4\
    7088 -1;47203 -1;40693 -1;43193 -1;46675 -2;47432 -2;47539 -1;47666 -1;43395 -1;43571 -1;4761\
    4 -2;47738 -2;47784 -1;47819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15568 B17664.94;36909 B17664.152;37751 B17664.99;40155 B17664.129;42680 B17664.100;40155 B1766\
    4.144;42680 B17664.101;42816 B17664.130;43448 B17664.102;40591 B17664.153;43018 B17664.107;463\
    05 B17664.133;46983 B17664.108;46305 B17664.146;46983 B17664.109;47088 B17664.134;47203 B17664\
    .110;40693 B17664.154;43193 B17664.115;46675 B17664.137;47432 B17664.175;46675 B17664.148;4743\
    2 B17664.161;47539 B17664.138;47666 B17664.118;43395 B17664.155;43571 B17664.123;47614 B17664.\
    141;47738 B17664.163;47614 B17664.150;47738 B17664.164;47784 B17664.159;47819 B17664.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15565 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-838785) 33554432, degreeTerms% "15565 1;15567 -\
    1;36951 -1;37774 -1;40190 -2;42707 -2;42819 -1;43455 -1;40591 -1;43018 -1;46305 -2;46983 -2;47\
    088 -1;47203 -1;40749 -1;43214 -1;46777 -2;47462 -2;47548 -1;47677 -1;43395 -1;43571 -1;47614 \
    -2;47738 -2;47784 -1;47819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15567 B17664.94;36951 B17664.165;37774 B17664.103;40190 B17664.131;42707 B17664.104;40190 B176\
    64.145;42707 B17664.105;42819 B17664.132;43455 B17664.106;40591 B17664.153;43018 B17664.107;46\
    305 B17664.133;46983 B17664.108;46305 B17664.146;46983 B17664.109;47088 B17664.134;47203 B1766\
    4.110;40749 B17664.157;43214 B17664.119;46777 B17664.139;47462 B17664.176;46777 B17664.149;474\
    62 B17664.177;47548 B17664.140;47677 B17664.162;43395 B17664.155;43571 B17664.123;47614 B17664\
    .141;47738 B17664.163;47614 B17664.150;47738 B17664.164;47784 B17664.159;47819 B17664.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15565 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1609617) 67108864, degreeTerms% "15565 1;15566 \
    -1;38048 -1;40512 -1;44463 -2;45989 -2;46136 -1;47276 -1;40693 -1;43193 -1;46675 -2;47432 -2;4\
    7539 -1;47666 -1;40749 -1;43214 -1;46777 -2;47462 -2;47548 -1;47677 -1;43395 -1;43571 -1;4761\
    4 -2;47738 -2;47784 -1;47819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15566 B17664.94;38048 B17664.156;40512 B17664.111;44463 B17664.135;45989 B17664.112;44463 B176\
    64.147;45989 B17664.113;46136 B17664.136;47276 B17664.160;40693 B17664.154;43193 B17664.115;46\
    675 B17664.137;47432 B17664.175;46675 B17664.148;47432 B17664.161;47539 B17664.138;47666 B1766\
    4.118;40749 B17664.157;43214 B17664.119;46777 B17664.139;47462 B17664.176;46777 B17664.149;474\
    62 B17664.177;47548 B17664.140;47677 B17664.162;43395 B17664.155;43571 B17664.123;47614 B17664\
    .141;47738 B17664.163;47614 B17664.150;47738 B17664.164;47784 B17664.159;47819 B17664.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15571 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1889303) 67108864, degreeTerms% "15571 1;15575 \
    -1;30721 -1;34543 -2;36734 -1;37753 -2;42682 -4;43449 -2;43019 -1;46984 -2;47204 -1;40513 -1;4\
    5990 -2;47278 -1;43195 -2;47436 -4;47669 -2;43572 -1;47739 -2;47820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15575 B17664.94;30721 B17664.95;34543 B17664.96;34543 B17664.97;36734 B17664.98;37753 B17\
      664.99;42682 B17664.100;42682 B17664.101;43449 B17664.102;37753 B17664.103;42682 B17664.\
      104;42682 B17664.105;43449 B17664.106;43019 B17664.107;46984 B17664.108;46984 B17664.109\
      \x3b47204 B17664.110;40513 B17664.111;45990 B17664.112;45990 B17664.113;47278 B17664.160\
      \x3b43195 B17664.115;47436 B17664.175;47436 B17664.161;47669 B17664.118;43195 B17664.119\
      \x3b47436 B17664.176;47436 B17664.177;47669 B17664.122;43572 B17664.123;47739 B17664.163\
      \x3b47739 B17664.164;47820 B17664.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15571 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1734149) 67108864, degreeTerms% "15571 1;15574 \
    -1;31229 -1;34543 -1;34629 -1;36734 -1;40160 -2;42682 -2;42817 -2;43449 -2;46308 -1;46984 -1;4\
    7089 -1;47204 -1;44464 -1;45990 -1;46137 -1;47278 -1;46687 -2;47436 -2;47541 -2;47669 -2;4761\
    8 -1;47739 -1;47785 -1;47820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15574 B17664.158;31229 B17664.127;34543 B17664.96;34629 B17664.128;36734 B17664.98;40160 B1766\
    4.129;42682 B17664.100;42817 B17664.130;43449 B17664.102;40160 B17664.131;42682 B17664.104;428\
    17 B17664.132;43449 B17664.106;46308 B17664.133;46984 B17664.108;47089 B17664.134;47204 B17664\
    .110;44464 B17664.135;45990 B17664.112;46137 B17664.136;47278 B17664.160;46687 B17664.137;4743\
    6 B17664.175;47541 B17664.138;47669 B17664.118;46687 B17664.139;47436 B17664.176;47541 B17664.\
    140;47669 B17664.122;47618 B17664.141;47739 B17664.163;47785 B17664.159;47820 B17664.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1734149) 67108864, degreeTerms% "15571 1;15574 \
    -1;31229 -1;34543 -1;34629 -1;36734 -1;40160 -2;42682 -2;42817 -2;43449 -2;46308 -1;46984 -1;4\
    7089 -1;47204 -1;44464 -1;45990 -1;46137 -1;47278 -1;46687 -2;47436 -2;47541 -2;47669 -2;4761\
    8 -1;47739 -1;47785 -1;47820 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15571 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1425299) 67108864, degreeTerms% "15571 1;15573 \
    -1;36914 -1;37753 -1;40160 -2;42682 -2;42817 -1;43449 -1;40594 -1;43019 -1;46308 -2;46984 -2;4\
    7089 -1;47204 -1;40700 -1;43195 -1;46687 -2;47436 -2;47541 -1;47669 -1;43398 -1;43572 -1;4761\
    8 -2;47739 -2;47785 -1;47820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15573 B17664.151;36914 B17664.152;37753 B17664.99;40160 B17664.129;42682 B17664.100;40160 B176\
    64.144;42682 B17664.101;42817 B17664.130;43449 B17664.102;40594 B17664.153;43019 B17664.107;46\
    308 B17664.133;46984 B17664.108;46308 B17664.146;46984 B17664.109;47089 B17664.134;47204 B1766\
    4.110;40700 B17664.154;43195 B17664.115;46687 B17664.137;47436 B17664.175;46687 B17664.148;474\
    36 B17664.161;47541 B17664.138;47669 B17664.118;43398 B17664.155;43572 B17664.123;47618 B17664\
    .141;47739 B17664.163;47618 B17664.150;47739 B17664.164;47785 B17664.159;47820 B17664.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1425299) 67108864, degreeTerms% "15571 1;15573 \
    -1;36914 -1;37753 -1;40160 -2;42682 -2;42817 -1;43449 -1;40594 -1;43019 -1;46308 -2;46984 -2;4\
    7089 -1;47204 -1;40700 -1;43195 -1;46687 -2;47436 -2;47541 -1;47669 -1;43398 -1;43572 -1;4761\
    8 -2;47739 -2;47785 -1;47820 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15571 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1369485) 67108864, degreeTerms% "15571 1;15572 \
    -1;38049 -1;40513 -1;44464 -2;45990 -2;46137 -1;47278 -1;40700 -2;43195 -2;46687 -4;47436 -4;4\
    7541 -2;47669 -2;43398 -1;43572 -1;47618 -2;47739 -2;47785 -1;47820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15572 B17664.94;38049 B17664.156;40513 B17664.111;44464 B17664.135;45990 B17664.112;44464 B176\
    64.147;45990 B17664.113;46137 B17664.136;47278 B17664.160;40700 B17664.154;43195 B17664.115;46\
    687 B17664.137;47436 B17664.175;46687 B17664.148;47436 B17664.161;47541 B17664.138;47669 B1766\
    4.118;40700 B17664.157;43195 B17664.119;46687 B17664.139;47436 B17664.176;46687 B17664.149;474\
    36 B17664.177;47541 B17664.140;47669 B17664.122;43398 B17664.155;43572 B17664.123;47618 B17664\
    .141;47739 B17664.163;47618 B17664.150;47739 B17664.164;47785 B17664.159;47820 B17664.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15576 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-489775) 33554432, degreeTerms% "15576 1;15581 \
    -1;30722 -1;34544 -2;36735 -1;37754 -1;42683 -2;43450 -1;37775 -1;42708 -2;43457 -1;43020 -1;4\
    6986 -2;47205 -1;40505 -1;45970 -2;47277 -1;43194 -1;47434 -2;47668 -1;43205 -1;47450 -2;4767\
    8 -1;43573 -1;47740 -2;47821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15581 B17664.94;30722 B17664.95;34544 B17664.96;34544 B17664.97;36735 B17664.98;37754 B17\
      664.99;42683 B17664.100;42683 B17664.101;43450 B17664.102;37775 B17664.103;42708 B17664.\
      104;42708 B17664.105;43457 B17664.106;43020 B17664.107;46986 B17664.108;46986 B17664.109\
      \x3b47205 B17664.110;40505 B17664.111;45970 B17664.112;45970 B17664.113;47277 B17664.114\
      \x3b43194 B17664.115;47434 B17664.175;47434 B17664.161;47668 B17664.118;43205 B17664.119\
      \x3b47450 B17664.176;47450 B17664.177;47678 B17664.122;43573 B17664.123;47740 B17664.163\
      \x3b47740 B17664.164;47821 B17664.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15576 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-307205) 16777216, degreeTerms% "15576 1;15\
    580 -1;31230 -1;34544 -1;34630 -1;36735 -1;40161 -1;42683 -1;42818 -1;43450 -1;40191 -1;42\
    708 -1;42820 -1;43457 -1;46312 -1;46986 -1;47090 -1;47205 -1;44445 -1;45970 -1;46131 -1;47\
    277 -1;46683 -1;47434 -1;47540 -1;47668 -1;46763 -1;47450 -1;47544 -1;47678 -1;47622 -1;47\
    740 -1;47786 -1;47821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15580 B17664.158;31230 B17664.127;34544 B17664.96;34630 B17664.128;36735 B17664.98;40161 B1766\
    4.129;42683 B17664.100;42818 B17664.130;43450 B17664.102;40191 B17664.131;42708 B17664.104;428\
    20 B17664.132;43457 B17664.106;46312 B17664.133;46986 B17664.108;47090 B17664.134;47205 B17664\
    .110;44445 B17664.135;45970 B17664.112;46131 B17664.136;47277 B17664.114;46683 B17664.137;4743\
    4 B17664.175;47540 B17664.138;47668 B17664.118;46763 B17664.139;47450 B17664.176;47544 B17664.\
    140;47678 B17664.122;47622 B17664.141;47740 B17664.163;47786 B17664.159;47821 B17664.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-307205) 16777216, degreeTerms% "15576 1;15\
    580 -1;31230 -1;34544 -1;34630 -1;36735 -1;40161 -1;42683 -1;42818 -1;43450 -1;40191 -1;42\
    708 -1;42820 -1;43457 -1;46312 -1;46986 -1;47090 -1;47205 -1;44445 -1;45970 -1;46131 -1;47\
    277 -1;46683 -1;47434 -1;47540 -1;47668 -1;46763 -1;47450 -1;47544 -1;47678 -1;47622 -1;47\
    740 -1;47786 -1;47821 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15576 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-403695) 33554432, degreeTerms% "15576 1;15579 \
    -1;36915 -1;37754 -1;40161 -2;42683 -2;42818 -1;43450 -1;40597 -1;43020 -1;46312 -2;46986 -2;4\
    7090 -1;47205 -1;40697 -1;43194 -1;46683 -2;47434 -2;47540 -1;47668 -1;43401 -1;43573 -1;4762\
    2 -2;47740 -2;47786 -1;47821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15579 B17664.94;36915 B17664.152;37754 B17664.99;40161 B17664.129;42683 B17664.100;40161 B1766\
    4.144;42683 B17664.101;42818 B17664.130;43450 B17664.102;40597 B17664.153;43020 B17664.107;463\
    12 B17664.133;46986 B17664.108;46312 B17664.146;46986 B17664.109;47090 B17664.134;47205 B17664\
    .110;40697 B17664.154;43194 B17664.115;46683 B17664.137;47434 B17664.175;46683 B17664.148;4743\
    4 B17664.161;47540 B17664.138;47668 B17664.118;43401 B17664.155;43573 B17664.123;47622 B17664.\
    141;47740 B17664.163;47622 B17664.150;47740 B17664.164;47786 B17664.159;47821 B17664.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15576 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-417221) 33554432, degreeTerms% "15576 1;15578 \
    -1;36952 -1;37775 -1;40191 -2;42708 -2;42820 -1;43457 -1;40597 -1;43020 -1;46312 -2;46986 -2;4\
    7090 -1;47205 -1;40734 -1;43205 -1;46763 -2;47450 -2;47544 -1;47678 -1;43401 -1;43573 -1;4762\
    2 -2;47740 -2;47786 -1;47821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15578 B17664.94;36952 B17664.165;37775 B17664.103;40191 B17664.131;42708 B17664.104;40191 B176\
    64.145;42708 B17664.105;42820 B17664.132;43457 B17664.106;40597 B17664.153;43020 B17664.107;46\
    312 B17664.133;46986 B17664.108;46312 B17664.146;46986 B17664.109;47090 B17664.134;47205 B1766\
    4.110;40734 B17664.157;43205 B17664.119;46763 B17664.139;47450 B17664.176;46763 B17664.149;474\
    50 B17664.177;47544 B17664.140;47678 B17664.122;43401 B17664.155;43573 B17664.123;47622 B17664\
    .141;47740 B17664.163;47622 B17664.150;47740 B17664.164;47786 B17664.159;47821 B17664.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15576 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-966371) 67108864, degreeTerms% "15576 1;15577 \
    -1;38030 -1;40505 -1;44445 -2;45970 -2;46131 -1;47277 -1;40697 -1;43194 -1;46683 -2;47434 -2;4\
    7540 -1;47668 -1;40734 -1;43205 -1;46763 -2;47450 -2;47544 -1;47678 -1;43401 -1;43573 -1;4762\
    2 -2;47740 -2;47786 -1;47821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15577 B17664.94;38030 B17664.156;40505 B17664.111;44445 B17664.135;45970 B17664.112;44445 B176\
    64.147;45970 B17664.113;46131 B17664.136;47277 B17664.114;40697 B17664.154;43194 B17664.115;46\
    683 B17664.137;47434 B17664.175;46683 B17664.148;47434 B17664.161;47540 B17664.138;47668 B1766\
    4.118;40734 B17664.157;43205 B17664.119;46763 B17664.139;47450 B17664.176;46763 B17664.149;474\
    50 B17664.177;47544 B17664.140;47678 B17664.122;43401 B17664.155;43573 B17664.123;47622 B17664\
    .141;47740 B17664.163;47622 B17664.150;47740 B17664.164;47786 B17664.159;47821 B17664.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17824


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15582 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1171849) 33554432, degreeTerms% "15582 1;15\
    588 -1;30724 -1;34546 -1;34550 -1;36736 -1;37756 -1;42685 -1;42689 -1;43451 -1;37780 -1;42\
    711 -1;42717 -1;43459 -1;43024 -1;46987 -1;46991 -1;47206 -1;40519 -1;45993 -1;45998 -1;47\
    279 -1;43199 -1;47438 -1;47439 -1;47670 -1;43222 -1;47469 -1;47473 -1;47681 -1;43576 -1;47\
    744 -1;47745 -1;47825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15588 B17664.94;30724 B17664.95;34546 B17664.96;34550 B17664.97;36736 B17664.98;37756 B17\
      664.99;42685 B17664.100;42689 B17664.101;43451 B17664.102;37780 B17664.103;42711 B17664.\
      104;42717 B17664.105;43459 B17664.106;43024 B17664.107;46987 B17664.108;46991 B17664.109\
      \x3b47206 B17664.110;40519 B17664.111;45993 B17664.112;45998 B17664.113;47279 B17664.160\
      \x3b43199 B17664.115;47438 B17664.175;47439 B17664.161;47670 B17664.118;43222 B17664.119\
      \x3b47469 B17664.176;47473 B17664.177;47681 B17664.162;43576 B17664.123;47744 B17664.163\
      \x3b47745 B17664.164;47825 B17664.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15582 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1050967) 33554432, degreeTerms% "15582 1;15\
    587 -1;31200 -1;34546 -1;34612 -1;36736 -1;40100 -1;42685 -1;42795 -1;43451 -1;40130 -1;42\
    711 -1;42805 -1;43459 -1;46262 -1;46987 -1;47068 -1;47206 -1;44428 -1;45993 -1;46120 -1;47\
    279 -1;46661 -1;47438 -1;47515 -1;47670 -1;46750 -1;47469 -1;47537 -1;47681 -1;47615 -1;47\
    744 -1;47790 -1;47825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15587 B17664.94;31200 B17664.127;34546 B17664.96;34612 B17664.128;36736 B17664.98;40100 B17664\
    .129;42685 B17664.100;42795 B17664.178;43451 B17664.102;40130 B17664.131;42711 B17664.104;4280\
    5 B17664.132;43459 B17664.106;46262 B17664.133;46987 B17664.108;47068 B17664.134;47206 B17664.\
    110;44428 B17664.135;45993 B17664.112;46120 B17664.136;47279 B17664.160;46661 B17664.137;4743\
    8 B17664.175;47515 B17664.179;47670 B17664.118;46750 B17664.139;47469 B17664.176;47537 B17664.\
    140;47681 B17664.162;47615 B17664.141;47744 B17664.163;47790 B17664.142;47825 B17664.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15582 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-701121) 33554432, degreeTerms% "15582 1;15586 -\
    1;31231 -1;34550 -1;34612 -1;36736 -1;40156 -1;42689 -1;42795 -1;43451 -1;40192 -1;42717 -1;42\
    805 -1;43459 -1;46306 -1;46991 -1;47068 -1;47206 -1;44465 -1;45998 -1;46120 -1;47279 -1;46676 \
    -1;47439 -1;47515 -1;47670 -1;46778 -1;47473 -1;47537 -1;47681 -1;47617 -1;47745 -1;47790 -1;4\
    7825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15586 B17664.94;31231 B17664.143;34550 B17664.97;34612 B17664.128;36736 B17664.98;40156 B17664\
    .144;42689 B17664.101;42795 B17664.178;43451 B17664.102;40192 B17664.145;42717 B17664.105;4280\
    5 B17664.132;43459 B17664.106;46306 B17664.146;46991 B17664.109;47068 B17664.134;47206 B17664.\
    110;44465 B17664.147;45998 B17664.113;46120 B17664.136;47279 B17664.160;46676 B17664.148;4743\
    9 B17664.161;47515 B17664.179;47670 B17664.118;46778 B17664.149;47473 B17664.177;47537 B17664.\
    140;47681 B17664.162;47617 B17664.150;47745 B17664.164;47790 B17664.142;47825 B17664.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15582 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-119591) 4194304, degreeTerms% "15582 1;1558\
    5 -1;36910 -1;37756 -1;40100 -1;42685 -1;40156 -1;42689 -1;42795 -1;43451 -1;40592 -1;4302\
    4 -1;46262 -1;46987 -1;46306 -1;46991 -1;47068 -1;47206 -1;40695 -1;43199 -1;46661 -1;4743\
    8 -1;46676 -1;47439 -1;47515 -1;47670 -1;43396 -1;43576 -1;47615 -1;47744 -1;47617 -1;4774\
    5 -1;47790 -1;47825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15585 B17664.94;36910 B17664.152;37756 B17664.99;40100 B17664.129;42685 B17664.100;40156 B1766\
    4.144;42689 B17664.101;42795 B17664.178;43451 B17664.102;40592 B17664.153;43024 B17664.107;462\
    62 B17664.133;46987 B17664.108;46306 B17664.146;46991 B17664.109;47068 B17664.134;47206 B17664\
    .110;40695 B17664.154;43199 B17664.115;46661 B17664.137;47438 B17664.175;46676 B17664.148;4743\
    9 B17664.161;47515 B17664.179;47670 B17664.118;43396 B17664.155;43576 B17664.123;47615 B17664.\
    141;47744 B17664.163;47617 B17664.150;47745 B17664.164;47790 B17664.142;47825 B17664.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15582 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2076617) 67108864, degreeTerms% "15582 1;15\
    584 -1;36953 -1;37780 -1;40130 -1;42711 -1;40192 -1;42717 -1;42805 -1;43459 -1;40592 -1;43\
    024 -1;46262 -1;46987 -1;46306 -1;46991 -1;47068 -1;47206 -1;40751 -1;43222 -1;46750 -1;47\
    469 -1;46778 -1;47473 -1;47537 -1;47681 -1;43396 -1;43576 -1;47615 -1;47744 -1;47617 -1;47\
    745 -1;47790 -1;47825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15584 B17664.94;36953 B17664.165;37780 B17664.103;40130 B17664.131;42711 B17664.104;40192 B176\
    64.145;42717 B17664.105;42805 B17664.132;43459 B17664.106;40592 B17664.153;43024 B17664.107;46\
    262 B17664.133;46987 B17664.108;46306 B17664.146;46991 B17664.109;47068 B17664.134;47206 B1766\
    4.110;40751 B17664.157;43222 B17664.119;46750 B17664.139;47469 B17664.176;46778 B17664.149;474\
    73 B17664.177;47537 B17664.140;47681 B17664.162;43396 B17664.155;43576 B17664.123;47615 B17664\
    .141;47744 B17664.163;47617 B17664.150;47745 B17664.164;47790 B17664.142;47825 B17664.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15582 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1697195) 67108864, degreeTerms% "15582 1;15\
    583 -1;38052 -1;40519 -1;44428 -1;45993 -1;44465 -1;45998 -1;46120 -1;47279 -1;40695 -1;43\
    199 -1;46661 -1;47438 -1;46676 -1;47439 -1;47515 -1;47670 -1;40751 -1;43222 -1;46750 -1;47\
    469 -1;46778 -1;47473 -1;47537 -1;47681 -1;43396 -1;43576 -1;47615 -1;47744 -1;47617 -1;47\
    745 -1;47790 -1;47825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15583 B17664.94;38052 B17664.156;40519 B17664.111;44428 B17664.135;45993 B17664.112;44465 B176\
    64.147;45998 B17664.113;46120 B17664.136;47279 B17664.160;40695 B17664.154;43199 B17664.115;46\
    661 B17664.137;47438 B17664.175;46676 B17664.148;47439 B17664.161;47515 B17664.179;47670 B1766\
    4.118;40751 B17664.157;43222 B17664.119;46750 B17664.139;47469 B17664.176;46778 B17664.149;474\
    73 B17664.177;47537 B17664.140;47681 B17664.162;43396 B17664.155;43576 B17664.123;47615 B17664\
    .141;47744 B17664.163;47617 B17664.150;47745 B17664.164;47790 B17664.142;47825 B17664.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15589 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-775975) 33554432, degreeTerms% "15589 1;15595 -\
    1;30725 -1;34547 -1;34551 -1;36737 -1;37759 -1;42686 -1;42692 -1;43452 -1;37777 -1;42710 -1;42\
    714 -1;43458 -1;43026 -1;46988 -1;46992 -1;47207 -1;40520 -1;45994 -1;45999 -1;47281 -1;43203 \
    -1;47443 -1;47447 -1;47673 -1;43218 -1;47464 -1;47465 -1;47680 -1;43577 -1;47746 -1;47747 -1;4\
    7826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15595 B17664.94;30725 B17664.95;34547 B17664.96;34551 B17664.97;36737 B17664.98;37759 B17\
      664.99;42686 B17664.100;42692 B17664.101;43452 B17664.102;37777 B17664.103;42710 B17664.\
      104;42714 B17664.105;43458 B17664.106;43026 B17664.107;46988 B17664.108;46992 B17664.109\
      \x3b47207 B17664.110;40520 B17664.111;45994 B17664.112;45999 B17664.113;47281 B17664.160\
      \x3b43203 B17664.115;47443 B17664.175;47447 B17664.161;47673 B17664.118;43218 B17664.119\
      \x3b47464 B17664.176;47465 B17664.177;47680 B17664.162;43577 B17664.123;47746 B17664.163\
      \x3b47747 B17664.164;47826 B17664.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15589 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1687343) 67108864, degreeTerms% "15589 1;15\
    594 -1;31201 -1;34547 -1;34613 -1;36737 -1;40125 -1;42686 -1;42804 -1;43452 -1;40105 -1;42\
    710 -1;42798 -1;43458 -1;46265 -1;46988 -1;47069 -1;47207 -1;44429 -1;45994 -1;46121 -1;47\
    281 -1;46681 -1;47443 -1;47535 -1;47673 -1;46673 -1;47464 -1;47519 -1;47680 -1;47619 -1;47\
    746 -1;47791 -1;47826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15594 B17664.94;31201 B17664.180;34547 B17664.96;34613 B17664.181;36737 B17664.98;40125 B17664\
    .129;42686 B17664.100;42804 B17664.130;43452 B17664.102;40105 B17664.131;42710 B17664.104;4279\
    8 B17664.182;43458 B17664.106;46265 B17664.183;46988 B17664.108;47069 B17664.184;47207 B17664.\
    110;44429 B17664.185;45994 B17664.112;46121 B17664.186;47281 B17664.160;46681 B17664.137;4744\
    3 B17664.175;47535 B17664.138;47673 B17664.118;46673 B17664.139;47464 B17664.176;47519 B17664.\
    187;47680 B17664.162;47619 B17664.141;47746 B17664.163;47791 B17664.188;47826 B17664.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15589 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-266339) 16777216, degreeTerms% "15589 1;15593 -\
    1;31232 -1;34551 -1;34613 -1;36737 -1;40162 -1;42692 -1;42804 -1;43452 -1;40168 -1;42714 -1;42\
    798 -1;43458 -1;46309 -1;46992 -1;47069 -1;47207 -1;44466 -1;45999 -1;46121 -1;47281 -1;46688 \
    -1;47447 -1;47535 -1;47673 -1;46700 -1;47465 -1;47519 -1;47680 -1;47621 -1;47747 -1;47791 -1;4\
    7826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15593 B17664.94;31232 B17664.143;34551 B17664.97;34613 B17664.181;36737 B17664.98;40162 B17664\
    .144;42692 B17664.101;42804 B17664.130;43452 B17664.102;40168 B17664.145;42714 B17664.105;4279\
    8 B17664.182;43458 B17664.106;46309 B17664.146;46992 B17664.109;47069 B17664.184;47207 B17664.\
    110;44466 B17664.147;45999 B17664.113;46121 B17664.186;47281 B17664.160;46688 B17664.148;4744\
    7 B17664.161;47535 B17664.138;47673 B17664.118;46700 B17664.149;47465 B17664.177;47519 B17664.\
    187;47680 B17664.162;47621 B17664.150;47747 B17664.164;47791 B17664.188;47826 B17664.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15589 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-686687) 33554432, degreeTerms% "15589 1;15592 -\
    1;36916 -1;37759 -1;40125 -1;42686 -1;40162 -1;42692 -1;42804 -1;43452 -1;40595 -1;43026 -1;46\
    265 -1;46988 -1;46309 -1;46992 -1;47069 -1;47207 -1;40702 -1;43203 -1;46681 -1;47443 -1;46688 \
    -1;47447 -1;47535 -1;47673 -1;43399 -1;43577 -1;47619 -1;47746 -1;47621 -1;47747 -1;47791 -1;4\
    7826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15592 B17664.94;36916 B17664.152;37759 B17664.99;40125 B17664.129;42686 B17664.100;40162 B1766\
    4.144;42692 B17664.101;42804 B17664.130;43452 B17664.102;40595 B17664.153;43026 B17664.107;462\
    65 B17664.183;46988 B17664.108;46309 B17664.146;46992 B17664.109;47069 B17664.184;47207 B17664\
    .110;40702 B17664.154;43203 B17664.115;46681 B17664.137;47443 B17664.175;46688 B17664.148;4744\
    7 B17664.161;47535 B17664.138;47673 B17664.118;43399 B17664.155;43577 B17664.123;47619 B17664.\
    141;47746 B17664.163;47621 B17664.150;47747 B17664.164;47791 B17664.188;47826 B17664.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15589 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1120181) 67108864, degreeTerms% "15589 1;1\
    5591 -1;36924 -1;37777 -1;40105 -1;42710 -1;40168 -1;42714 -1;42798 -1;43458 -1;40595 -1;4\
    3026 -1;46265 -1;46988 -1;46309 -1;46992 -1;47069 -1;47207 -1;40719 -1;43218 -1;46673 -1;4\
    7464 -1;46700 -1;47465 -1;47519 -1;47680 -1;43399 -1;43577 -1;47619 -1;47746 -1;47621 -1;4\
    7747 -1;47791 -1;47826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15591 B17664.94;36924 B17664.165;37777 B17664.103;40105 B17664.131;42710 B17664.104;40168 B176\
    64.145;42714 B17664.105;42798 B17664.182;43458 B17664.106;40595 B17664.153;43026 B17664.107;46\
    265 B17664.183;46988 B17664.108;46309 B17664.146;46992 B17664.109;47069 B17664.184;47207 B1766\
    4.110;40719 B17664.157;43218 B17664.119;46673 B17664.139;47464 B17664.176;46700 B17664.149;474\
    65 B17664.177;47519 B17664.187;47680 B17664.162;43399 B17664.155;43577 B17664.123;47619 B17664\
    .141;47746 B17664.163;47621 B17664.150;47747 B17664.164;47791 B17664.188;47826 B17664.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15589 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1048975) 33554432, degreeTerms% "15589 1;1\
    5590 -1;38053 -1;40520 -1;44429 -1;45994 -1;44466 -1;45999 -1;46121 -1;47281 -1;40702 -1;4\
    3203 -1;46681 -1;47443 -1;46688 -1;47447 -1;47535 -1;47673 -1;40719 -1;43218 -1;46673 -1;4\
    7464 -1;46700 -1;47465 -1;47519 -1;47680 -1;43399 -1;43577 -1;47619 -1;47746 -1;47621 -1;4\
    7747 -1;47791 -1;47826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15590 B17664.94;38053 B17664.156;40520 B17664.111;44429 B17664.185;45994 B17664.112;44466 B176\
    64.147;45999 B17664.113;46121 B17664.186;47281 B17664.160;40702 B17664.154;43203 B17664.115;46\
    681 B17664.137;47443 B17664.175;46688 B17664.148;47447 B17664.161;47535 B17664.138;47673 B1766\
    4.118;40719 B17664.157;43218 B17664.119;46673 B17664.139;47464 B17664.176;46700 B17664.149;474\
    65 B17664.177;47519 B17664.187;47680 B17664.162;43399 B17664.155;43577 B17664.123;47619 B17664\
    .141;47746 B17664.163;47621 B17664.150;47747 B17664.164;47791 B17664.188;47826 B17664.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15596 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1620273) 67108864, degreeTerms% "15596 1;1\
    5602 -1;30726 -1;34548 -1;34552 -1;36738 -1;37760 -1;42687 -1;42693 -1;43453 -1;37781 -1;4\
    2712 -1;42718 -1;43461 -1;43028 -1;46990 -1;46993 -1;47208 -1;40516 -1;45992 -1;45996 -1;4\
    7280 -1;43201 -1;47442 -1;47445 -1;47672 -1;43220 -1;47468 -1;47471 -1;47682 -1;43578 -1;4\
    7748 -1;47749 -1;47827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15602 B17664.94;30726 B17664.95;34548 B17664.96;34552 B17664.97;36738 B17664.98;37760 B17\
      664.99;42687 B17664.100;42693 B17664.101;43453 B17664.102;37781 B17664.103;42712 B17664.\
      104;42718 B17664.105;43461 B17664.106;43028 B17664.107;46990 B17664.108;46993 B17664.109\
      \x3b47208 B17664.110;40516 B17664.111;45992 B17664.112;45996 B17664.113;47280 B17664.160\
      \x3b43201 B17664.115;47442 B17664.175;47445 B17664.161;47672 B17664.118;43220 B17664.119\
      \x3b47468 B17664.176;47471 B17664.177;47682 B17664.162;43578 B17664.123;47748 B17664.163\
      \x3b47749 B17664.164;47827 B17664.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15596 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-627681) 33554432, degreeTerms% "15596 1;15\
    601 -1;31210 -1;34548 -1;34620 -1;36738 -1;40136 -1;42687 -1;42811 -1;43453 -1;40141 -1;42\
    712 -1;42814 -1;43461 -1;46284 -1;46990 -1;47084 -1;47208 -1;44408 -1;45992 -1;46100 -1;47\
    280 -1;46679 -1;47442 -1;47527 -1;47672 -1;46733 -1;47468 -1;47531 -1;47682 -1;47623 -1;47\
    748 -1;47792 -1;47827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15601 B17664.94;31210 B17664.127;34548 B17664.96;34620 B17664.128;36738 B17664.98;40136 B17664\
    .129;42687 B17664.100;42811 B17664.178;43453 B17664.102;40141 B17664.131;42712 B17664.104;4281\
    4 B17664.182;43461 B17664.106;46284 B17664.133;46990 B17664.108;47084 B17664.134;47208 B17664.\
    110;44408 B17664.135;45992 B17664.112;46100 B17664.136;47280 B17664.160;46679 B17664.137;4744\
    2 B17664.175;47527 B17664.179;47672 B17664.118;46733 B17664.139;47468 B17664.176;47531 B17664.\
    187;47682 B17664.162;47623 B17664.141;47748 B17664.163;47792 B17664.159;47827 B17664.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15596 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-144969) 8388608, degreeTerms% "15596 1;15600 -\
    1;31233 -1;34552 -1;34620 -1;36738 -1;40163 -1;42693 -1;42811 -1;43453 -1;40193 -1;42718 -1;42\
    814 -1;43461 -1;46313 -1;46993 -1;47084 -1;47208 -1;44451 -1;45996 -1;46100 -1;47280 -1;46684 \
    -1;47445 -1;47527 -1;47672 -1;46768 -1;47471 -1;47531 -1;47682 -1;47625 -1;47749 -1;47792 -1;4\
    7827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15600 B17664.94;31233 B17664.143;34552 B17664.97;34620 B17664.128;36738 B17664.98;40163 B17664\
    .144;42693 B17664.101;42811 B17664.178;43453 B17664.102;40193 B17664.145;42718 B17664.105;4281\
    4 B17664.182;43461 B17664.106;46313 B17664.146;46993 B17664.109;47084 B17664.134;47208 B17664.\
    110;44451 B17664.147;45996 B17664.113;46100 B17664.136;47280 B17664.160;46684 B17664.148;4744\
    5 B17664.161;47527 B17664.179;47672 B17664.118;46768 B17664.149;47471 B17664.177;47531 B17664.\
    187;47682 B17664.162;47625 B17664.150;47749 B17664.164;47792 B17664.159;47827 B17664.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15596 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-297937) 16777216, degreeTerms% "15596 1;15\
    599 -1;36917 -1;37760 -1;40136 -1;42687 -1;40163 -1;42693 -1;42811 -1;43453 -1;40599 -1;43\
    028 -1;46284 -1;46990 -1;46313 -1;46993 -1;47084 -1;47208 -1;40698 -1;43201 -1;46679 -1;47\
    442 -1;46684 -1;47445 -1;47527 -1;47672 -1;43402 -1;43578 -1;47623 -1;47748 -1;47625 -1;47\
    749 -1;47792 -1;47827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15599 B17664.94;36917 B17664.152;37760 B17664.99;40136 B17664.129;42687 B17664.100;40163 B1766\
    4.144;42693 B17664.101;42811 B17664.178;43453 B17664.102;40599 B17664.153;43028 B17664.107;462\
    84 B17664.133;46990 B17664.108;46313 B17664.146;46993 B17664.109;47084 B17664.134;47208 B17664\
    .110;40698 B17664.154;43201 B17664.115;46679 B17664.137;47442 B17664.175;46684 B17664.148;4744\
    5 B17664.161;47527 B17664.179;47672 B17664.118;43402 B17664.155;43578 B17664.123;47623 B17664.\
    141;47748 B17664.163;47625 B17664.150;47749 B17664.164;47792 B17664.159;47827 B17664.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17840


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15596 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-953681) 33554432, degreeTerms% "15596 1;15598 -\
    1;36954 -1;37781 -1;40141 -1;42712 -1;40193 -1;42718 -1;42814 -1;43461 -1;40599 -1;43028 -1;46\
    284 -1;46990 -1;46313 -1;46993 -1;47084 -1;47208 -1;40740 -1;43220 -1;46733 -1;47468 -1;46768 \
    -1;47471 -1;47531 -1;47682 -1;43402 -1;43578 -1;47623 -1;47748 -1;47625 -1;47749 -1;47792 -1;4\
    7827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15598 B17664.94;36954 B17664.165;37781 B17664.103;40141 B17664.131;42712 B17664.104;40193 B176\
    64.145;42718 B17664.105;42814 B17664.182;43461 B17664.106;40599 B17664.153;43028 B17664.107;46\
    284 B17664.133;46990 B17664.108;46313 B17664.146;46993 B17664.109;47084 B17664.134;47208 B1766\
    4.110;40740 B17664.157;43220 B17664.119;46733 B17664.139;47468 B17664.176;46768 B17664.149;474\
    71 B17664.177;47531 B17664.187;47682 B17664.162;43402 B17664.155;43578 B17664.123;47623 B17664\
    .141;47748 B17664.163;47625 B17664.150;47749 B17664.164;47792 B17664.159;47827 B17664.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15596 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-63237) 4194304, degreeTerms% "15596 1;1559\
    7 -1;38037 -1;40516 -1;44408 -1;45992 -1;44451 -1;45996 -1;46100 -1;47280 -1;40698 -1;4320\
    1 -1;46679 -1;47442 -1;46684 -1;47445 -1;47527 -1;47672 -1;40740 -1;43220 -1;46733 -1;4746\
    8 -1;46768 -1;47471 -1;47531 -1;47682 -1;43402 -1;43578 -1;47623 -1;47748 -1;47625 -1;4774\
    9 -1;47792 -1;47827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15597 B17664.94;38037 B17664.156;40516 B17664.111;44408 B17664.135;45992 B17664.112;44451 B176\
    64.147;45996 B17664.113;46100 B17664.136;47280 B17664.160;40698 B17664.154;43201 B17664.115;46\
    679 B17664.137;47442 B17664.175;46684 B17664.148;47445 B17664.161;47527 B17664.179;47672 B1766\
    4.118;40740 B17664.157;43220 B17664.119;46733 B17664.139;47468 B17664.176;46768 B17664.149;474\
    71 B17664.177;47531 B17664.187;47682 B17664.162;43402 B17664.155;43578 B17664.123;47623 B17664\
    .141;47748 B17664.163;47625 B17664.150;47749 B17664.164;47792 B17664.159;47827 B17664.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15603 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1627641) 67108864, degreeTerms% "15603 1;15608 \
    -1;30727 -1;34553 -2;36739 -1;37757 -1;42690 -2;43454 -1;37778 -1;42715 -2;43462 -1;43023 -1;4\
    6994 -2;47209 -1;40518 -1;46000 -2;47282 -1;43198 -1;47440 -2;47675 -1;43217 -1;47466 -2;4768\
    5 -1;43575 -1;47743 -2;47828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15608 B17664.94;30727 B17664.95;34553 B17664.96;34553 B17664.97;36739 B17664.98;37757 B17\
      664.99;42690 B17664.100;42690 B17664.101;43454 B17664.102;37778 B17664.103;42715 B17664.\
      104;42715 B17664.105;43462 B17664.106;43023 B17664.107;46994 B17664.108;46994 B17664.109\
      \x3b47209 B17664.110;40518 B17664.111;46000 B17664.112;46000 B17664.113;47282 B17664.160\
      \x3b43198 B17664.115;47440 B17664.175;47440 B17664.161;47675 B17664.118;43217 B17664.119\
      \x3b47466 B17664.176;47466 B17664.177;47685 B17664.162;43575 B17664.123;47743 B17664.163\
      \x3b47743 B17664.164;47828 B17664.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15603 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-729571) 33554432, degreeTerms% "15603 1;15607 -\
    1;31234 -1;34553 -1;34631 -1;36739 -1;40157 -1;42690 -1;42817 -1;43454 -1;40175 -1;42715 -1;42\
    821 -1;43462 -1;46299 -1;46994 -1;47091 -1;47209 -1;44467 -1;46000 -1;46138 -1;47282 -1;46677 \
    -1;47440 -1;47541 -1;47675 -1;46712 -1;47466 -1;47549 -1;47685 -1;47608 -1;47743 -1;47793 -1;4\
    7828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15607 B17664.158;31234 B17664.127;34553 B17664.96;34631 B17664.128;36739 B17664.98;40157 B1766\
    4.129;42690 B17664.100;42817 B17664.178;43454 B17664.102;40175 B17664.131;42715 B17664.104;428\
    21 B17664.132;43462 B17664.106;46299 B17664.133;46994 B17664.108;47091 B17664.134;47209 B17664\
    .110;44467 B17664.135;46000 B17664.112;46138 B17664.136;47282 B17664.160;46677 B17664.137;4744\
    0 B17664.175;47541 B17664.179;47675 B17664.118;46712 B17664.139;47466 B17664.176;47549 B17664.\
    140;47685 B17664.162;47608 B17664.141;47743 B17664.163;47793 B17664.159;47828 B17664.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-729571) 33554432, degreeTerms% "15603 1;15607 -\
    1;31234 -1;34553 -1;34631 -1;36739 -1;40157 -1;42690 -1;42817 -1;43454 -1;40175 -1;42715 -1;42\
    821 -1;43462 -1;46299 -1;46994 -1;47091 -1;47209 -1;44467 -1;46000 -1;46138 -1;47282 -1;46677 \
    -1;47440 -1;47541 -1;47675 -1;46712 -1;47466 -1;47549 -1;47685 -1;47608 -1;47743 -1;47793 -1;4\
    7828 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15603 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1175013) 67108864, degreeTerms% "15603 1;15606 \
    -1;36911 -1;37757 -1;40157 -2;42690 -2;42817 -1;43454 -1;40585 -1;43023 -1;46299 -2;46994 -2;4\
    7091 -1;47209 -1;40694 -1;43198 -1;46677 -2;47440 -2;47541 -1;47675 -1;43388 -1;43575 -1;4760\
    8 -2;47743 -2;47793 -1;47828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15606 B17664.94;36911 B17664.152;37757 B17664.99;40157 B17664.129;42690 B17664.100;40157 B1766\
    4.144;42690 B17664.101;42817 B17664.178;43454 B17664.102;40585 B17664.153;43023 B17664.107;462\
    99 B17664.133;46994 B17664.108;46299 B17664.146;46994 B17664.109;47091 B17664.134;47209 B17664\
    .110;40694 B17664.154;43198 B17664.115;46677 B17664.137;47440 B17664.175;46677 B17664.148;4744\
    0 B17664.161;47541 B17664.179;47675 B17664.118;43388 B17664.155;43575 B17664.123;47608 B17664.\
    141;47743 B17664.163;47608 B17664.150;47743 B17664.164;47793 B17664.159;47828 B17664.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15603 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-865963) 67108864, degreeTerms% "15603 1;15605 -\
    1;36933 -1;37778 -1;40175 -2;42715 -2;42821 -1;43462 -1;40585 -1;43023 -1;46299 -2;46994 -2;47\
    091 -1;47209 -1;40709 -1;43217 -1;46712 -2;47466 -2;47549 -1;47685 -1;43388 -1;43575 -1;47608 \
    -2;47743 -2;47793 -1;47828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15605 B17664.94;36933 B17664.165;37778 B17664.103;40175 B17664.131;42715 B17664.104;40175 B176\
    64.145;42715 B17664.105;42821 B17664.132;43462 B17664.106;40585 B17664.153;43023 B17664.107;46\
    299 B17664.133;46994 B17664.108;46299 B17664.146;46994 B17664.109;47091 B17664.134;47209 B1766\
    4.110;40709 B17664.157;43217 B17664.119;46712 B17664.139;47466 B17664.176;46712 B17664.149;474\
    66 B17664.177;47549 B17664.140;47685 B17664.162;43388 B17664.155;43575 B17664.123;47608 B17664\
    .141;47743 B17664.163;47608 B17664.150;47743 B17664.164;47793 B17664.159;47828 B17664.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15603 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1659615) 67108864, degreeTerms% "15603 1;15604 \
    -1;38051 -1;40518 -1;44467 -2;46000 -2;46138 -1;47282 -1;40694 -1;43198 -1;46677 -2;47440 -2;4\
    7541 -1;47675 -1;40709 -1;43217 -1;46712 -2;47466 -2;47549 -1;47685 -1;43388 -1;43575 -1;4760\
    8 -2;47743 -2;47793 -1;47828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15604 B17664.94;38051 B17664.156;40518 B17664.111;44467 B17664.135;46000 B17664.112;44467 B176\
    64.147;46000 B17664.113;46138 B17664.136;47282 B17664.160;40694 B17664.154;43198 B17664.115;46\
    677 B17664.137;47440 B17664.175;46677 B17664.148;47440 B17664.161;47541 B17664.179;47675 B1766\
    4.118;40709 B17664.157;43217 B17664.119;46712 B17664.139;47466 B17664.176;46712 B17664.149;474\
    66 B17664.177;47549 B17664.140;47685 B17664.162;43388 B17664.155;43575 B17664.123;47608 B17664\
    .141;47743 B17664.163;47608 B17664.150;47743 B17664.164;47793 B17664.159;47828 B17664.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15609 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-56305) 8388608, degreeTerms% "15609 1;15613 -1;\
    30728 -1;34554 -2;36740 -1;37782 -2;42719 -4;43464 -2;43029 -1;47006 -2;47211 -1;40504 -1;4596\
    8 -2;47276 -1;43204 -2;47448 -4;47677 -2;43579 -1;47751 -2;47829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15613 B17664.94;30728 B17664.95;34554 B17664.96;34554 B17664.97;36740 B17664.98;37782 B17\
      664.99;42719 B17664.100;42719 B17664.101;43464 B17664.102;37782 B17664.103;42719 B17664.\
      104;42719 B17664.105;43464 B17664.106;43029 B17664.107;47006 B17664.108;47006 B17664.109\
      \x3b47211 B17664.110;40504 B17664.111;45968 B17664.112;45968 B17664.113;47276 B17664.114\
      \x3b43204 B17664.115;47448 B17664.175;47448 B17664.161;47677 B17664.118;43204 B17664.119\
      \x3b47448 B17664.176;47448 B17664.177;47677 B17664.122;43579 B17664.123;47751 B17664.163\
      \x3b47751 B17664.164;47829 B17664.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15609 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-503451) 33554432, degreeTerms% "15609 1;15612 -\
    1;31235 -1;34554 -1;34632 -1;36740 -1;40194 -2;42719 -2;42823 -2;43464 -2;46329 -1;47006 -1;47\
    094 -1;47211 -1;44441 -1;45968 -1;46129 -1;47276 -1;46759 -2;47448 -2;47543 -2;47677 -2;47640 \
    -1;47751 -1;47794 -1;47829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15612 B17664.158;31235 B17664.127;34554 B17664.96;34632 B17664.128;36740 B17664.98;40194 B1766\
    4.129;42719 B17664.100;42823 B17664.130;43464 B17664.102;40194 B17664.131;42719 B17664.104;428\
    23 B17664.132;43464 B17664.106;46329 B17664.133;47006 B17664.108;47094 B17664.134;47211 B17664\
    .110;44441 B17664.135;45968 B17664.112;46129 B17664.136;47276 B17664.114;46759 B17664.137;4744\
    8 B17664.175;47543 B17664.138;47677 B17664.118;46759 B17664.139;47448 B17664.176;47543 B17664.\
    140;47677 B17664.122;47640 B17664.141;47751 B17664.163;47794 B17664.159;47829 B17664.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-503451) 33554432, degreeTerms% "15609 1;15612 \
    -1;31235 -1;34554 -1;34632 -1;36740 -1;40194 -2;42719 -2;42823 -2;43464 -2;46329 -1;47006 -1;4\
    7094 -1;47211 -1;44441 -1;45968 -1;46129 -1;47276 -1;46759 -2;47448 -2;47543 -2;47677 -2;4764\
    0 -1;47751 -1;47794 -1;47829 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15609 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (163243) 67108864, degreeTerms% "15609 1;15611 -\
    1;36955 -1;37782 -1;40194 -2;42719 -2;42823 -1;43464 -1;40616 -1;43029 -1;46329 -2;47006 -2;47\
    094 -1;47211 -1;40731 -1;43204 -1;46759 -2;47448 -2;47543 -1;47677 -1;43423 -1;43579 -1;47640 \
    -2;47751 -2;47794 -1;47829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15611 B17664.151;36955 B17664.152;37782 B17664.99;40194 B17664.129;42719 B17664.100;40194 B176\
    64.144;42719 B17664.101;42823 B17664.130;43464 B17664.102;40616 B17664.153;43029 B17664.107;46\
    329 B17664.133;47006 B17664.108;46329 B17664.146;47006 B17664.109;47094 B17664.134;47211 B1766\
    4.110;40731 B17664.154;43204 B17664.115;46759 B17664.137;47448 B17664.175;46759 B17664.148;474\
    48 B17664.161;47543 B17664.138;47677 B17664.118;43423 B17664.155;43579 B17664.123;47640 B17664\
    .141;47751 B17664.163;47640 B17664.150;47751 B17664.164;47794 B17664.159;47829 B17664.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (163243) 67108864, degreeTerms% "15609 1;15611 -\
    1;36955 -1;37782 -1;40194 -2;42719 -2;42823 -1;43464 -1;40616 -1;43029 -1;46329 -2;47006 -2;47\
    094 -1;47211 -1;40731 -1;43204 -1;46759 -2;47448 -2;47543 -1;47677 -1;43423 -1;43579 -1;47640 \
    -2;47751 -2;47794 -1;47829 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15609 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-141553) 33554432, degreeTerms% "15609 1;15610 \
    -1;38027 -1;40504 -1;44441 -2;45968 -2;46129 -1;47276 -1;40731 -2;43204 -2;46759 -4;47448 -4;4\
    7543 -2;47677 -2;43423 -1;43579 -1;47640 -2;47751 -2;47794 -1;47829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15610 B17664.94;38027 B17664.156;40504 B17664.111;44441 B17664.135;45968 B17664.112;44441 B176\
    64.147;45968 B17664.113;46129 B17664.136;47276 B17664.114;40731 B17664.154;43204 B17664.115;46\
    759 B17664.137;47448 B17664.175;46759 B17664.148;47448 B17664.161;47543 B17664.138;47677 B1766\
    4.118;40731 B17664.157;43204 B17664.119;46759 B17664.139;47448 B17664.176;46759 B17664.149;474\
    48 B17664.177;47543 B17664.140;47677 B17664.122;43423 B17664.155;43579 B17664.123;47640 B17664\
    .141;47751 B17664.163;47640 B17664.150;47751 B17664.164;47794 B17664.159;47829 B17664.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15614 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1917369) 67108864, degreeTerms% "15614 1;1\
    5620 -1;30730 -1;34556 -1;34559 -1;36742 -1;37784 -1;42721 -1;42725 -1;43465 -1;37787 -1;4\
    2722 -1;42728 -1;43466 -1;43033 -1;47007 -1;47010 -1;47212 -1;40511 -1;45973 -1;45977 -1;4\
    7280 -1;43209 -1;47452 -1;47453 -1;47679 -1;43213 -1;47457 -1;47461 -1;47682 -1;43582 -1;4\
    7754 -1;47755 -1;47831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15620 B17664.94;30730 B17664.95;34556 B17664.96;34559 B17664.97;36742 B17664.98;37784 B17\
      664.99;42721 B17664.100;42725 B17664.101;43465 B17664.102;37787 B17664.103;42722 B17664.\
      104;42728 B17664.105;43466 B17664.106;43033 B17664.107;47007 B17664.108;47010 B17664.109\
      \x3b47212 B17664.110;40511 B17664.111;45973 B17664.112;45977 B17664.113;47280 B17664.114\
      \x3b43209 B17664.115;47452 B17664.175;47453 B17664.161;47679 B17664.118;43213 B17664.119\
      \x3b47457 B17664.176;47461 B17664.177;47682 B17664.122;43582 B17664.123;47754 B17664.163\
      \x3b47755 B17664.164;47831 B17664.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15614 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1489873) 67108864, degreeTerms% "15614 1;1\
    5619 -1;31202 -1;34556 -1;34614 -1;36742 -1;40106 -1;42721 -1;42799 -1;43465 -1;40131 -1;4\
    2722 -1;42806 -1;43466 -1;46269 -1;47007 -1;47070 -1;47212 -1;44424 -1;45973 -1;46118 -1;4\
    7280 -1;46669 -1;47452 -1;47518 -1;47679 -1;46746 -1;47457 -1;47536 -1;47682 -1;47623 -1;4\
    7754 -1;47792 -1;47831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15619 B17664.94;31202 B17664.127;34556 B17664.96;34614 B17664.128;36742 B17664.98;40106 B17664\
    .129;42721 B17664.100;42799 B17664.178;43465 B17664.102;40131 B17664.131;42722 B17664.104;4280\
    6 B17664.132;43466 B17664.106;46269 B17664.133;47007 B17664.108;47070 B17664.134;47212 B17664.\
    110;44424 B17664.135;45973 B17664.112;46118 B17664.136;47280 B17664.114;46669 B17664.137;4745\
    2 B17664.175;47518 B17664.179;47679 B17664.118;46746 B17664.139;47457 B17664.176;47536 B17664.\
    140;47682 B17664.122;47623 B17664.166;47754 B17664.163;47792 B17664.142;47831 B17664.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17840
end
end

/- ENReplay.Batches.Degree.B0279 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17856


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15614 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2032389) 67108864, degreeTerms% "15614 1;15\
    618 -1;31236 -1;34559 -1;34614 -1;36742 -1;40169 -1;42725 -1;42799 -1;43465 -1;40195 -1;42\
    728 -1;42806 -1;43466 -1;46319 -1;47010 -1;47070 -1;47212 -1;44446 -1;45977 -1;46118 -1;47\
    280 -1;46696 -1;47453 -1;47518 -1;47679 -1;46764 -1;47461 -1;47536 -1;47682 -1;47634 -1;47\
    755 -1;47792 -1;47831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15618 B17856.0;31236 B17856.1;34559 B17856.2;34614 B17856.3;36742 B17856.4;40169 B17856.5;4272\
    5 B17856.6;42799 B17856.7;43465 B17856.8;40195 B17856.9;42728 B17856.10;42806 B17856.11;43466 \
    B17856.12;46319 B17856.13;47010 B17856.14;47070 B17856.15;47212 B17856.16;44446 B17856.17;4597\
    7 B17856.18;46118 B17856.19;47280 B17856.20;46696 B17856.21;47453 B17856.22;47518 B17856.23;47\
    679 B17856.24;46764 B17856.25;47461 B17856.26;47536 B17856.27;47682 B17856.28;47634 B17856.29;\
    47755 B17856.30;47792 B17856.31;47831 B17856.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15614 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-806335) 33554432, degreeTerms% "15614 1;15617 -\
    1;36925 -1;37784 -1;40106 -1;42721 -1;40169 -1;42725 -1;42799 -1;43465 -1;40606 -1;43033 -1;46\
    269 -1;47007 -1;46319 -1;47010 -1;47070 -1;47212 -1;40715 -1;43209 -1;46669 -1;47452 -1;46696 \
    -1;47453 -1;47518 -1;47679 -1;43411 -1;43582 -1;47623 -1;47754 -1;47634 -1;47755 -1;47792 -1;4\
    7831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15617 B17856.0;36925 B17856.33;37784 B17856.34;40106 B17856.35;42721 B17856.36;40169 B178\
      56.5;42725 B17856.6;42799 B17856.7;43465 B17856.8;40606 B17856.37;43033 B17856.38;46269 \
      B17856.39;47007 B17856.40;46319 B17856.13;47010 B17856.14;47070 B17856.15;47212 B17856.1\
      6;40715 B17856.41;43209 B17856.42;46669 B17856.43;47452 B17856.44;46696 B17856.21;47453 \
      B17856.22;47518 B17856.23;47679 B17856.24;43411 B17856.45;43582 B17856.46;47623 B17856.4\
      7;47754 B17856.48;47634 B17856.29;47755 B17856.30;47792 B17856.31;47831 B17856.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15614 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-791417) 33554432, degreeTerms% "15614 1;15616 -\
    1;36956 -1;37787 -1;40131 -1;42722 -1;40195 -1;42728 -1;42806 -1;43466 -1;40606 -1;43033 -1;46\
    269 -1;47007 -1;46319 -1;47010 -1;47070 -1;47212 -1;40736 -1;43213 -1;46746 -1;47457 -1;46764 \
    -1;47461 -1;47536 -1;47682 -1;43411 -1;43582 -1;47623 -1;47754 -1;47634 -1;47755 -1;47792 -1;4\
    7831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15616 B17856.0;36956 B17856.49;37787 B17856.50;40131 B17856.51;42722 B17856.52;40195 B17856.9;\
    42728 B17856.10;42806 B17856.11;43466 B17856.12;40606 B17856.37;43033 B17856.38;46269 B17856.3\
    9;47007 B17856.40;46319 B17856.13;47010 B17856.14;47070 B17856.15;47212 B17856.16;40736 B17856\
    .53;43213 B17856.54;46746 B17856.55;47457 B17856.56;46764 B17856.25;47461 B17856.26;47536 B178\
    56.27;47682 B17856.28;43411 B17856.45;43582 B17856.46;47623 B17856.47;47754 B17856.48;47634 B1\
    7856.29;47755 B17856.30;47792 B17856.31;47831 B17856.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15614 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-873621) 33554432, degreeTerms% "15614 1;15615 -\
    1;38033 -1;40511 -1;44424 -1;45973 -1;44446 -1;45977 -1;46118 -1;47280 -1;40715 -1;43209 -1;46\
    669 -1;47452 -1;46696 -1;47453 -1;47518 -1;47679 -1;40736 -1;43213 -1;46746 -1;47457 -1;46764 \
    -1;47461 -1;47536 -1;47682 -1;43411 -1;43582 -1;47623 -1;47754 -1;47634 -1;47755 -1;47792 -1;4\
    7831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15615 B17856.0;38033 B17856.57;40511 B17856.58;44424 B17856.59;45973 B17856.60;44446 B178\
      56.17;45977 B17856.18;46118 B17856.19;47280 B17856.20;40715 B17856.41;43209 B17856.42;46\
      669 B17856.43;47452 B17856.44;46696 B17856.21;47453 B17856.22;47518 B17856.23;47679 B178\
      56.24;40736 B17856.53;43213 B17856.54;46746 B17856.55;47457 B17856.56;46764 B17856.25;47\
      461 B17856.26;47536 B17856.27;47682 B17856.28;43411 B17856.45;43582 B17856.46;47623 B178\
      56.47;47754 B17856.48;47634 B17856.29;47755 B17856.30;47792 B17856.31;47831 B17856.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15621 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-877147) 67108864, degreeTerms% "15621 1;15626 -\
    1;30731 -1;34557 -1;34560 -1;36743 -1;37788 -2;42723 -2;42729 -2;43467 -2;43035 -1;47009 -1;47\
    011 -1;47213 -1;40508 -1;45972 -1;45975 -1;47279 -1;43211 -2;47456 -2;47459 -2;47681 -2;43583 \
    -1;47756 -1;47757 -1;47832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15626 B17856.0;30731 B17856.61;34557 B17856.62;34560 B17856.2;36743 B17856.4;37788 B17856\
      .34;42723 B17856.36;42729 B17856.6;43467 B17856.8;37788 B17856.50;42723 B17856.52;42729 \
      B17856.10;43467 B17856.12;43035 B17856.38;47009 B17856.40;47011 B17856.14;47213 B17856.1\
      6;40508 B17856.58;45972 B17856.60;45975 B17856.18;47279 B17856.20;43211 B17856.42;47456 \
      B17856.44;47459 B17856.22;47681 B17856.24;43211 B17856.54;47456 B17856.56;47459 B17856.2\
      6;47681 B17856.28;43583 B17856.46;47756 B17856.48;47757 B17856.30;47832 B17856.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15621 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-339425) 33554432, degreeTerms% "15621 1;15625 -\
    1;31211 -1;34557 -1;34621 -1;36743 -1;40142 -2;42723 -2;42815 -2;43467 -2;46288 -1;47009 -1;47\
    085 -1;47213 -1;44404 -1;45972 -1;46098 -1;47279 -1;46729 -2;47456 -2;47530 -2;47681 -2;47641 \
    -1;47756 -1;47796 -1;47832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15625 B17856.0;31211 B17856.63;34557 B17856.62;34621 B17856.3;36743 B17856.4;40142 B17856\
      .35;42723 B17856.36;42815 B17856.7;43467 B17856.8;40142 B17856.51;42723 B17856.52;42815 \
      B17856.64;43467 B17856.12;46288 B17856.39;47009 B17856.40;47085 B17856.15;47213 B17856.1\
      6;44404 B17856.59;45972 B17856.60;46098 B17856.19;47279 B17856.20;46729 B17856.43;47456 \
      B17856.44;47530 B17856.23;47681 B17856.24;46729 B17856.55;47456 B17856.56;47530 B17856.6\
      5;47681 B17856.28;47641 B17856.66;47756 B17856.48;47796 B17856.31;47832 B17856.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15621 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1106169) 67108864, degreeTerms% "15621 1;15624 \
    -1;31237 -1;34560 -1;34621 -1;36743 -1;40196 -2;42729 -2;42815 -2;43467 -2;46330 -1;47011 -1;4\
    7085 -1;47213 -1;44442 -1;45975 -1;46098 -1;47279 -1;46760 -2;47459 -2;47530 -2;47681 -2;4764\
    3 -1;47757 -1;47796 -1;47832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15624 B17856.0;31237 B17856.1;34560 B17856.2;34621 B17856.3;36743 B17856.4;40196 B17856.5;4272\
    9 B17856.6;42815 B17856.7;43467 B17856.8;40196 B17856.9;42729 B17856.10;42815 B17856.64;43467 \
    B17856.12;46330 B17856.13;47011 B17856.14;47085 B17856.15;47213 B17856.16;44442 B17856.17;4597\
    5 B17856.18;46098 B17856.19;47279 B17856.20;46760 B17856.21;47459 B17856.22;47530 B17856.23;47\
    681 B17856.24;46760 B17856.25;47459 B17856.26;47530 B17856.65;47681 B17856.28;47643 B17856.67;\
    47757 B17856.30;47796 B17856.31;47832 B17856.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15621 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-746019) 67108864, degreeTerms% "15621 1;15623 -\
    1;36957 -1;37788 -1;40142 -1;42723 -1;40196 -1;42729 -1;42815 -1;43467 -1;40618 -1;43035 -1;46\
    288 -1;47009 -1;46330 -1;47011 -1;47085 -1;47213 -1;40732 -1;43211 -1;46729 -1;47456 -1;46760 \
    -1;47459 -1;47530 -1;47681 -1;43424 -1;43583 -1;47641 -1;47756 -1;47643 -1;47757 -1;47796 -1;4\
    7832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15623 B17856.68;36957 B17856.33;37788 B17856.34;40142 B17856.35;42723 B17856.36;40196 B17\
      856.5;42729 B17856.6;42815 B17856.7;43467 B17856.8;40618 B17856.37;43035 B17856.38;4628\
      8 B17856.39;47009 B17856.40;46330 B17856.13;47011 B17856.14;47085 B17856.15;47213 B17856\
      .16;40732 B17856.41;43211 B17856.42;46729 B17856.43;47456 B17856.44;46760 B17856.21;4745\
      9 B17856.22;47530 B17856.23;47681 B17856.24;43424 B17856.45;43583 B17856.46;47641 B17856\
      .66;47756 B17856.48;47643 B17856.67;47757 B17856.30;47796 B17856.31;47832 B17856.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-746019) 67108864, degreeTerms% "15621 1;15623 -\
    1;36957 -1;37788 -1;40142 -1;42723 -1;40196 -1;42729 -1;42815 -1;43467 -1;40618 -1;43035 -1;46\
    288 -1;47009 -1;46330 -1;47011 -1;47085 -1;47213 -1;40732 -1;43211 -1;46729 -1;47456 -1;46760 \
    -1;47459 -1;47530 -1;47681 -1;43424 -1;43583 -1;47641 -1;47756 -1;47643 -1;47757 -1;47796 -1;4\
    7832 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15621 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-588155) 67108864, degreeTerms% "15621 1;15622 -\
    1;38028 -1;40508 -1;44404 -1;45972 -1;44442 -1;45975 -1;46098 -1;47279 -1;40732 -2;43211 -2;46\
    729 -2;47456 -2;46760 -2;47459 -2;47530 -2;47681 -2;43424 -1;43583 -1;47641 -1;47756 -1;47643 \
    -1;47757 -1;47796 -1;47832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15622 B17856.0;38028 B17856.57;40508 B17856.58;44404 B17856.59;45972 B17856.60;44442 B178\
      56.17;45975 B17856.18;46098 B17856.19;47279 B17856.20;40732 B17856.41;43211 B17856.42;46\
      729 B17856.43;47456 B17856.44;46760 B17856.21;47459 B17856.22;47530 B17856.23;47681 B178\
      56.24;40732 B17856.53;43211 B17856.54;46729 B17856.55;47456 B17856.56;46760 B17856.25;47\
      459 B17856.26;47530 B17856.65;47681 B17856.28;43424 B17856.45;43583 B17856.46;47641 B178\
      56.66;47756 B17856.48;47643 B17856.67;47757 B17856.30;47796 B17856.31;47832 B17856.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15627 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-6201) 16777216, degreeTerms% "15627 1;1563\
    1 -1;30732 -1;34561 -2;36745 -1;37785 -2;42726 -4;43468 -2;43032 -1;47012 -2;47214 -1;4051\
    0 -1;45978 -2;47283 -1;43208 -2;47454 -4;47684 -2;43581 -1;47753 -2;47833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15631 B17856.0;30732 B17856.61;34561 B17856.62;34561 B17856.2;36745 B17856.4;37785 B17856\
      .34;42726 B17856.36;42726 B17856.6;43468 B17856.8;37785 B17856.50;42726 B17856.52;42726 \
      B17856.10;43468 B17856.12;43032 B17856.38;47012 B17856.40;47012 B17856.14;47214 B17856.1\
      6;40510 B17856.58;45978 B17856.60;45978 B17856.18;47283 B17856.20;43208 B17856.42;47454 \
      B17856.44;47454 B17856.22;47684 B17856.24;43208 B17856.54;47454 B17856.56;47454 B17856.2\
      6;47684 B17856.28;43581 B17856.46;47753 B17856.48;47753 B17856.30;47833 B17856.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15627 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-30825) 8388608, degreeTerms% "15627 1;1563\
    0 -1;31238 -1;34561 -1;34633 -1;36745 -1;40176 -2;42726 -2;42822 -2;43468 -2;46303 -1;4701\
    2 -1;47095 -1;47214 -1;44447 -1;45978 -1;46132 -1;47283 -1;46708 -2;47454 -2;47546 -2;4768\
    4 -2;47610 -1;47753 -1;47797 -1;47833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15630 B17856.69;31238 B17856.63;34561 B17856.62;34633 B17856.3;36745 B17856.4;40176 B17856.35;\
    42726 B17856.36;42822 B17856.7;43468 B17856.8;40176 B17856.51;42726 B17856.52;42822 B17856.64;\
    43468 B17856.12;46303 B17856.39;47012 B17856.40;47095 B17856.15;47214 B17856.16;44447 B17856.5\
    9;45978 B17856.60;46132 B17856.19;47283 B17856.20;46708 B17856.43;47454 B17856.44;47546 B17856\
    .70;47684 B17856.24;46708 B17856.55;47454 B17856.56;47546 B17856.27;47684 B17856.28;47610 B178\
    56.66;47753 B17856.48;47797 B17856.71;47833 B17856.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-30825) 8388608, degreeTerms% "15627 1;1563\
    0 -1;31238 -1;34561 -1;34633 -1;36745 -1;40176 -2;42726 -2;42822 -2;43468 -2;46303 -1;4701\
    2 -1;47095 -1;47214 -1;44447 -1;45978 -1;46132 -1;47283 -1;46708 -2;47454 -2;47546 -2;4768\
    4 -2;47610 -1;47753 -1;47797 -1;47833 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15627 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-42547) 67108864, degreeTerms% "15627 1;15629 -\
    1;36934 -1;37785 -1;40176 -2;42726 -2;42822 -1;43468 -1;40588 -1;43032 -1;46303 -2;47012 -2;47\
    095 -1;47214 -1;40706 -1;43208 -1;46708 -2;47454 -2;47546 -1;47684 -1;43391 -1;43581 -1;47610 \
    -2;47753 -2;47797 -1;47833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15629 B17856.68;36934 B17856.33;37785 B17856.34;40176 B17856.35;42726 B17856.36;40176 B17\
      856.5;42726 B17856.6;42822 B17856.7;43468 B17856.8;40588 B17856.37;43032 B17856.38;4630\
      3 B17856.39;47012 B17856.40;46303 B17856.13;47012 B17856.14;47095 B17856.15;47214 B17856\
      .16;40706 B17856.41;43208 B17856.42;46708 B17856.43;47454 B17856.44;46708 B17856.21;4745\
      4 B17856.22;47546 B17856.70;47684 B17856.24;43391 B17856.45;43581 B17856.46;47610 B17856\
      .66;47753 B17856.48;47610 B17856.67;47753 B17856.30;47797 B17856.71;47833 B17856.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-42547) 67108864, degreeTerms% "15627 1;15629 -\
    1;36934 -1;37785 -1;40176 -2;42726 -2;42822 -1;43468 -1;40588 -1;43032 -1;46303 -2;47012 -2;47\
    095 -1;47214 -1;40706 -1;43208 -1;46708 -2;47454 -2;47546 -1;47684 -1;43391 -1;43581 -1;47610 \
    -2;47753 -2;47797 -1;47833 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15627 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-312777) 67108864, degreeTerms% "15627 1;15628 \
    -1;38032 -1;40510 -1;44447 -2;45978 -2;46132 -1;47283 -1;40706 -2;43208 -2;46708 -4;47454 -4;4\
    7546 -2;47684 -2;43391 -1;43581 -1;47610 -2;47753 -2;47797 -1;47833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15628 B17856.0;38032 B17856.57;40510 B17856.58;44447 B17856.59;45978 B17856.60;44447 B178\
      56.17;45978 B17856.18;46132 B17856.19;47283 B17856.20;40706 B17856.41;43208 B17856.42;46\
      708 B17856.43;47454 B17856.44;46708 B17856.21;47454 B17856.22;47546 B17856.70;47684 B178\
      56.24;40706 B17856.53;43208 B17856.54;46708 B17856.55;47454 B17856.56;46708 B17856.25;47\
      454 B17856.26;47546 B17856.27;47684 B17856.28;43391 B17856.45;43581 B17856.46;47610 B178\
      56.66;47753 B17856.48;47610 B17856.67;47753 B17856.30;47797 B17856.71;47833 B17856.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17872


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15632 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-764971) 33554432, degreeTerms% "15632 1;15638 -\
    1;30737 -1;34569 -1;34586 -1;36746 -1;37795 -1;42740 -1;42770 -1;43469 -1;37810 -1;42749 -1;42\
    782 -1;43476 -1;43054 -1;47014 -1;47035 -1;47215 -1;40546 -1;46016 -1;46036 -1;47284 -1;43248 \
    -1;47474 -1;47480 -1;47686 -1;43267 -1;47496 -1;47503 -1;47697 -1;43594 -1;47765 -1;47771 -1;4\
    7834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15638 B17856.0;30737 B17856.61;34569 B17856.62;34586 B17856.2;36746 B17856.4;37795 B17856\
      .34;42740 B17856.36;42770 B17856.6;43469 B17856.8;37810 B17856.50;42749 B17856.52;42782 \
      B17856.10;43476 B17856.12;43054 B17856.38;47014 B17856.40;47035 B17856.14;47215 B17856.1\
      6;40546 B17856.58;46016 B17856.60;46036 B17856.18;47284 B17856.72;43248 B17856.42;47474 \
      B17856.73;47480 B17856.22;47686 B17856.24;43267 B17856.54;47496 B17856.74;47503 B17856.7\
      5;47697 B17856.76;43594 B17856.46;47765 B17856.48;47771 B17856.30;47834 B17856.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15632 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1643795) 67108864, degreeTerms% "15632 1;15\
    637 -1;31195 -1;34569 -1;34604 -1;36746 -1;40095 -1;42740 -1;42785 -1;43469 -1;40122 -1;42\
    749 -1;42800 -1;43476 -1;46256 -1;47014 -1;47060 -1;47215 -1;44421 -1;46016 -1;46112 -1;47\
    284 -1;46660 -1;47474 -1;47505 -1;47686 -1;46744 -1;47496 -1;47533 -1;47697 -1;47614 -1;47\
    765 -1;47784 -1;47834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15637 B17856.0;31195 B17856.63;34569 B17856.62;34604 B17856.3;36746 B17856.4;40095 B17856\
      .35;42740 B17856.36;42785 B17856.7;43469 B17856.8;40122 B17856.51;42749 B17856.52;42800 \
      B17856.11;43476 B17856.12;46256 B17856.39;47014 B17856.40;47060 B17856.15;47215 B17856.1\
      6;44421 B17856.59;46016 B17856.60;46112 B17856.19;47284 B17856.72;46660 B17856.43;47474 \
      B17856.73;47505 B17856.23;47686 B17856.24;46744 B17856.55;47496 B17856.74;47533 B17856.2\
      7;47697 B17856.76;47614 B17856.47;47765 B17856.48;47784 B17856.31;47834 B17856.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15632 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-812189) 33554432, degreeTerms% "15632 1;15636 -\
    1;31239 -1;34586 -1;34604 -1;36746 -1;40164 -1;42770 -1;42785 -1;43469 -1;40197 -1;42782 -1;42\
    800 -1;43476 -1;46314 -1;47035 -1;47060 -1;47215 -1;44468 -1;46036 -1;46112 -1;47284 -1;46689 \
    -1;47480 -1;47505 -1;47686 -1;46779 -1;47503 -1;47533 -1;47697 -1;47629 -1;47771 -1;47784 -1;4\
    7834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15636 B17856.0;31239 B17856.1;34586 B17856.2;34604 B17856.3;36746 B17856.4;40164 B17856.5;4277\
    0 B17856.6;42785 B17856.7;43469 B17856.8;40197 B17856.9;42782 B17856.10;42800 B17856.11;43476 \
    B17856.12;46314 B17856.13;47035 B17856.14;47060 B17856.15;47215 B17856.16;44468 B17856.17;4603\
    6 B17856.18;46112 B17856.19;47284 B17856.72;46689 B17856.21;47480 B17856.22;47505 B17856.23;47\
    686 B17856.24;46779 B17856.25;47503 B17856.75;47533 B17856.27;47697 B17856.76;47629 B17856.29;\
    47771 B17856.30;47784 B17856.31;47834 B17856.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15632 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-428467) 16777216, degreeTerms% "15632 1;15635 -\
    1;36918 -1;37795 -1;40095 -1;42740 -1;40164 -1;42770 -1;42785 -1;43469 -1;40600 -1;43054 -1;46\
    256 -1;47014 -1;46314 -1;47035 -1;47060 -1;47215 -1;40712 -1;43248 -1;46660 -1;47474 -1;46689 \
    -1;47480 -1;47505 -1;47686 -1;43405 -1;43594 -1;47614 -1;47765 -1;47629 -1;47771 -1;47784 -1;4\
    7834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15635 B17856.0;36918 B17856.33;37795 B17856.34;40095 B17856.35;42740 B17856.36;40164 B178\
      56.5;42770 B17856.6;42785 B17856.7;43469 B17856.8;40600 B17856.37;43054 B17856.38;46256 \
      B17856.39;47014 B17856.40;46314 B17856.13;47035 B17856.14;47060 B17856.15;47215 B17856.1\
      6;40712 B17856.41;43248 B17856.42;46660 B17856.43;47474 B17856.73;46689 B17856.21;47480 \
      B17856.22;47505 B17856.23;47686 B17856.24;43405 B17856.45;43594 B17856.46;47614 B17856.4\
      7;47765 B17856.48;47629 B17856.29;47771 B17856.30;47784 B17856.31;47834 B17856.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15632 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1628089) 67108864, degreeTerms% "15632 1;15\
    634 -1;36958 -1;37810 -1;40122 -1;42749 -1;40197 -1;42782 -1;42800 -1;43476 -1;40600 -1;43\
    054 -1;46256 -1;47014 -1;46314 -1;47035 -1;47060 -1;47215 -1;40756 -1;43267 -1;46744 -1;47\
    496 -1;46779 -1;47503 -1;47533 -1;47697 -1;43405 -1;43594 -1;47614 -1;47765 -1;47629 -1;47\
    771 -1;47784 -1;47834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15634 B17856.0;36958 B17856.49;37810 B17856.50;40122 B17856.51;42749 B17856.52;40197 B17856.9;\
    42782 B17856.10;42800 B17856.11;43476 B17856.12;40600 B17856.37;43054 B17856.38;46256 B17856.3\
    9;47014 B17856.40;46314 B17856.13;47035 B17856.14;47060 B17856.15;47215 B17856.16;40756 B17856\
    .53;43267 B17856.54;46744 B17856.55;47496 B17856.74;46779 B17856.25;47503 B17856.75;47533 B178\
    56.27;47697 B17856.76;43405 B17856.45;43594 B17856.46;47614 B17856.47;47765 B17856.48;47629 B1\
    7856.29;47771 B17856.30;47784 B17856.31;47834 B17856.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15632 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1354545) 67108864, degreeTerms% "15632 1;15\
    633 -1;38061 -1;40546 -1;44421 -1;46016 -1;44468 -1;46036 -1;46112 -1;47284 -1;40712 -1;43\
    248 -1;46660 -1;47474 -1;46689 -1;47480 -1;47505 -1;47686 -1;40756 -1;43267 -1;46744 -1;47\
    496 -1;46779 -1;47503 -1;47533 -1;47697 -1;43405 -1;43594 -1;47614 -1;47765 -1;47629 -1;47\
    771 -1;47784 -1;47834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15633 B17856.0;38061 B17856.57;40546 B17856.58;44421 B17856.59;46016 B17856.60;44468 B178\
      56.17;46036 B17856.18;46112 B17856.19;47284 B17856.72;40712 B17856.41;43248 B17856.42;46\
      660 B17856.43;47474 B17856.73;46689 B17856.21;47480 B17856.22;47505 B17856.23;47686 B178\
      56.24;40756 B17856.53;43267 B17856.54;46744 B17856.55;47496 B17856.74;46779 B17856.25;47\
      503 B17856.75;47533 B17856.27;47697 B17856.76;43405 B17856.45;43594 B17856.46;47614 B178\
      56.47;47765 B17856.48;47629 B17856.29;47771 B17856.30;47784 B17856.31;47834 B17856.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15639 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2398881) 67108864, degreeTerms% "15639 1;15644 \
    -1;30738 -1;34570 -1;34587 -1;36747 -1;37799 -2;42741 -2;42773 -2;43470 -2;43057 -1;47015 -1;4\
    7036 -1;47216 -1;40548 -1;46017 -1;46037 -1;47286 -1;43254 -2;47477 -2;47488 -2;47689 -2;4359\
    6 -1;47766 -1;47772 -1;47835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15644 B17856.0;30738 B17856.61;34570 B17856.62;34587 B17856.2;36747 B17856.4;37799 B17856\
      .34;42741 B17856.36;42773 B17856.6;43470 B17856.8;37799 B17856.50;42741 B17856.52;42773 \
      B17856.10;43470 B17856.12;43057 B17856.38;47015 B17856.40;47036 B17856.14;47216 B17856.1\
      6;40548 B17856.58;46017 B17856.60;46037 B17856.18;47286 B17856.72;43254 B17856.42;47477 \
      B17856.73;47488 B17856.22;47689 B17856.24;43254 B17856.54;47477 B17856.74;47488 B17856.2\
      6;47689 B17856.28;43596 B17856.46;47766 B17856.77;47772 B17856.30;47835 B17856.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15639 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1620863) 67108864, degreeTerms% "15639 1;15643 \
    -1;31196 -1;34570 -1;34605 -1;36747 -1;40097 -2;42741 -2;42787 -2;43470 -2;46257 -1;47015 -1;4\
    7061 -1;47216 -1;44422 -1;46017 -1;46113 -1;47286 -1;46667 -2;47477 -2;47509 -2;47689 -2;4761\
    8 -1;47766 -1;47785 -1;47835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15643 B17856.0;31196 B17856.63;34570 B17856.62;34605 B17856.3;36747 B17856.4;40097 B17856\
      .35;42741 B17856.36;42787 B17856.7;43470 B17856.8;40097 B17856.51;42741 B17856.52;42787 \
      B17856.64;43470 B17856.12;46257 B17856.39;47015 B17856.40;47061 B17856.15;47216 B17856.1\
      6;44422 B17856.59;46017 B17856.60;46113 B17856.19;47286 B17856.72;46667 B17856.43;47477 \
      B17856.73;47509 B17856.23;47689 B17856.24;46667 B17856.55;47477 B17856.74;47509 B17856.6\
      5;47689 B17856.28;47618 B17856.47;47766 B17856.77;47785 B17856.31;47835 B17856.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15639 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1610789) 67108864, degreeTerms% "15639 1;15642 \
    -1;31240 -1;34587 -1;34605 -1;36747 -1;40170 -2;42773 -2;42787 -2;43470 -2;46316 -1;47036 -1;4\
    7061 -1;47216 -1;44469 -1;46037 -1;46113 -1;47286 -1;46701 -2;47488 -2;47509 -2;47689 -2;4763\
    1 -1;47772 -1;47785 -1;47835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15642 B17856.0;31240 B17856.1;34587 B17856.2;34605 B17856.3;36747 B17856.4;40170 B17856.5;4277\
    3 B17856.6;42787 B17856.7;43470 B17856.8;40170 B17856.9;42773 B17856.10;42787 B17856.64;43470 \
    B17856.12;46316 B17856.13;47036 B17856.14;47061 B17856.15;47216 B17856.16;44469 B17856.17;4603\
    7 B17856.18;46113 B17856.19;47286 B17856.72;46701 B17856.21;47488 B17856.22;47509 B17856.23;47\
    689 B17856.24;46701 B17856.25;47488 B17856.26;47509 B17856.65;47689 B17856.28;47631 B17856.29;\
    47772 B17856.30;47785 B17856.31;47835 B17856.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15639 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1683189) 67108864, degreeTerms% "15639 1;15\
    641 -1;36926 -1;37799 -1;40097 -1;42741 -1;40170 -1;42773 -1;42787 -1;43470 -1;40603 -1;43\
    057 -1;46257 -1;47015 -1;46316 -1;47036 -1;47061 -1;47216 -1;40722 -1;43254 -1;46667 -1;47\
    477 -1;46701 -1;47488 -1;47509 -1;47689 -1;43408 -1;43596 -1;47618 -1;47766 -1;47631 -1;47\
    772 -1;47785 -1;47835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15641 B17856.68;36926 B17856.33;37799 B17856.34;40097 B17856.35;42741 B17856.36;40170 B17\
      856.5;42773 B17856.6;42787 B17856.7;43470 B17856.8;40603 B17856.37;43057 B17856.38;4625\
      7 B17856.39;47015 B17856.40;46316 B17856.13;47036 B17856.14;47061 B17856.15;47216 B17856\
      .16;40722 B17856.41;43254 B17856.42;46667 B17856.43;47477 B17856.73;46701 B17856.21;4748\
      8 B17856.22;47509 B17856.23;47689 B17856.24;43408 B17856.45;43596 B17856.46;47618 B17856\
      .47;47766 B17856.77;47631 B17856.29;47772 B17856.30;47785 B17856.31;47835 B17856.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1683189) 67108864, degreeTerms% "15639 1;1\
    5641 -1;36926 -1;37799 -1;40097 -1;42741 -1;40170 -1;42773 -1;42787 -1;43470 -1;40603 -1;4\
    3057 -1;46257 -1;47015 -1;46316 -1;47036 -1;47061 -1;47216 -1;40722 -1;43254 -1;46667 -1;4\
    7477 -1;46701 -1;47488 -1;47509 -1;47689 -1;43408 -1;43596 -1;47618 -1;47766 -1;47631 -1;4\
    7772 -1;47785 -1;47835 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15639 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-828277) 33554432, degreeTerms% "15639 1;15640 \
    -1;38063 -1;40548 -1;44422 -1;46017 -1;44469 -1;46037 -1;46113 -1;47286 -1;40722 -2;43254 -2;4\
    6667 -2;47477 -2;46701 -2;47488 -2;47509 -2;47689 -2;43408 -1;43596 -1;47618 -1;47766 -1;4763\
    1 -1;47772 -1;47785 -1;47835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15640 B17856.0;38063 B17856.57;40548 B17856.58;44422 B17856.59;46017 B17856.60;44469 B178\
      56.17;46037 B17856.18;46113 B17856.19;47286 B17856.72;40722 B17856.41;43254 B17856.42;46\
      667 B17856.43;47477 B17856.73;46701 B17856.21;47488 B17856.22;47509 B17856.23;47689 B178\
      56.24;40722 B17856.53;43254 B17856.54;46667 B17856.55;47477 B17856.74;46701 B17856.25;47\
      488 B17856.26;47509 B17856.65;47689 B17856.28;43408 B17856.45;43596 B17856.46;47618 B178\
      56.47;47766 B17856.77;47631 B17856.29;47772 B17856.30;47785 B17856.31;47835 B17856.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15645 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1518797) 67108864, degreeTerms% "15645 1;1\
    5651 -1;30739 -1;34571 -1;34588 -1;36748 -1;37800 -1;42742 -1;42774 -1;43471 -1;37811 -1;4\
    2750 -1;42783 -1;43478 -1;43060 -1;47017 -1;47037 -1;47217 -1;40539 -1;46010 -1;46031 -1;4\
    7285 -1;43251 -1;47475 -1;47486 -1;47688 -1;43263 -1;47482 -1;47502 -1;47698 -1;43598 -1;4\
    7767 -1;47774 -1;47836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15651 B17856.0;30739 B17856.61;34571 B17856.62;34588 B17856.2;36748 B17856.4;37800 B17856\
      .34;42742 B17856.36;42774 B17856.6;43471 B17856.8;37811 B17856.50;42750 B17856.52;42783 \
      B17856.10;43478 B17856.12;43060 B17856.38;47017 B17856.40;47037 B17856.14;47217 B17856.1\
      6;40539 B17856.58;46010 B17856.60;46031 B17856.18;47285 B17856.20;43251 B17856.42;47475 \
      B17856.73;47486 B17856.22;47688 B17856.24;43263 B17856.54;47482 B17856.74;47502 B17856.7\
      5;47698 B17856.28;43598 B17856.46;47767 B17856.77;47774 B17856.30;47836 B17856.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15645 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-817199) 67108864, degreeTerms% "15645 1;15\
    650 -1;31197 -1;34571 -1;34606 -1;36748 -1;40098 -1;42742 -1;42788 -1;43471 -1;40123 -1;42\
    750 -1;42801 -1;43478 -1;46259 -1;47017 -1;47063 -1;47217 -1;44402 -1;46010 -1;46092 -1;47\
    285 -1;46665 -1;47475 -1;47507 -1;47688 -1;46727 -1;47482 -1;47523 -1;47698 -1;47622 -1;47\
    767 -1;47786 -1;47836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15650 B17856.0;31197 B17856.63;34571 B17856.62;34606 B17856.3;36748 B17856.4;40098 B17856\
      .35;42742 B17856.36;42788 B17856.7;43471 B17856.8;40123 B17856.51;42750 B17856.52;42801 \
      B17856.64;43478 B17856.12;46259 B17856.39;47017 B17856.40;47063 B17856.15;47217 B17856.1\
      6;44402 B17856.59;46010 B17856.60;46092 B17856.19;47285 B17856.20;46665 B17856.43;47475 \
      B17856.73;47507 B17856.23;47688 B17856.24;46727 B17856.55;47482 B17856.74;47523 B17856.6\
      5;47698 B17856.28;47622 B17856.47;47767 B17856.77;47786 B17856.31;47836 B17856.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15645 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-83351) 4194304, degreeTerms% "15645 1;1564\
    9 -1;31241 -1;34588 -1;34606 -1;36748 -1;40171 -1;42774 -1;42788 -1;43471 -1;40198 -1;4278\
    3 -1;42801 -1;43478 -1;46320 -1;47037 -1;47063 -1;47217 -1;44452 -1;46031 -1;46092 -1;4728\
    5 -1;46697 -1;47486 -1;47507 -1;47688 -1;46769 -1;47502 -1;47523 -1;47698 -1;47635 -1;4777\
    4 -1;47786 -1;47836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15649 B17856.0;31241 B17856.1;34588 B17856.2;34606 B17856.3;36748 B17856.4;40171 B17856.5;4277\
    4 B17856.6;42788 B17856.7;43471 B17856.8;40198 B17856.9;42783 B17856.10;42801 B17856.64;43478 \
    B17856.12;46320 B17856.13;47037 B17856.14;47063 B17856.15;47217 B17856.16;44452 B17856.17;4603\
    1 B17856.18;46092 B17856.19;47285 B17856.20;46697 B17856.21;47486 B17856.22;47507 B17856.23;47\
    688 B17856.24;46769 B17856.25;47502 B17856.75;47523 B17856.65;47698 B17856.28;47635 B17856.29;\
    47774 B17856.30;47786 B17856.31;47836 B17856.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15645 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-640891) 67108864, degreeTerms% "15645 1;15\
    648 -1;36927 -1;37800 -1;40098 -1;42742 -1;40171 -1;42774 -1;42788 -1;43471 -1;40609 -1;43\
    060 -1;46259 -1;47017 -1;46320 -1;47037 -1;47063 -1;47217 -1;40716 -1;43251 -1;46665 -1;47\
    475 -1;46697 -1;47486 -1;47507 -1;47688 -1;43412 -1;43598 -1;47622 -1;47767 -1;47635 -1;47\
    774 -1;47786 -1;47836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15648 B17856.0;36927 B17856.33;37800 B17856.34;40098 B17856.35;42742 B17856.36;40171 B178\
      56.5;42774 B17856.6;42788 B17856.7;43471 B17856.8;40609 B17856.37;43060 B17856.38;46259 \
      B17856.39;47017 B17856.40;46320 B17856.13;47037 B17856.14;47063 B17856.15;47217 B17856.1\
      6;40716 B17856.41;43251 B17856.42;46665 B17856.43;47475 B17856.73;46697 B17856.21;47486 \
      B17856.22;47507 B17856.23;47688 B17856.24;43412 B17856.45;43598 B17856.46;47622 B17856.4\
      7;47767 B17856.77;47635 B17856.29;47774 B17856.30;47786 B17856.31;47836 B17856.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17888


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15645 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1544779) 67108864, degreeTerms% "15645 1;15\
    647 -1;36959 -1;37811 -1;40123 -1;42750 -1;40198 -1;42783 -1;42801 -1;43478 -1;40609 -1;43\
    060 -1;46259 -1;47017 -1;46320 -1;47037 -1;47063 -1;47217 -1;40743 -1;43263 -1;46727 -1;47\
    482 -1;46769 -1;47502 -1;47523 -1;47698 -1;43412 -1;43598 -1;47622 -1;47767 -1;47635 -1;47\
    774 -1;47786 -1;47836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15647 B17856.0;36959 B17856.49;37811 B17856.50;40123 B17856.51;42750 B17856.52;40198 B17856.9;\
    42783 B17856.10;42801 B17856.64;43478 B17856.12;40609 B17856.37;43060 B17856.38;46259 B17856.3\
    9;47017 B17856.40;46320 B17856.13;47037 B17856.14;47063 B17856.15;47217 B17856.16;40743 B17856\
    .53;43263 B17856.54;46727 B17856.55;47482 B17856.74;46769 B17856.25;47502 B17856.75;47523 B178\
    56.65;47698 B17856.28;43412 B17856.45;43598 B17856.46;47622 B17856.47;47767 B17856.77;47635 B1\
    7856.29;47774 B17856.30;47786 B17856.31;47836 B17856.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15645 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1347885) 67108864, degreeTerms% "15645 1;15\
    646 -1;38041 -1;40539 -1;44402 -1;46010 -1;44452 -1;46031 -1;46092 -1;47285 -1;40716 -1;43\
    251 -1;46665 -1;47475 -1;46697 -1;47486 -1;47507 -1;47688 -1;40743 -1;43263 -1;46727 -1;47\
    482 -1;46769 -1;47502 -1;47523 -1;47698 -1;43412 -1;43598 -1;47622 -1;47767 -1;47635 -1;47\
    774 -1;47786 -1;47836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15646 B17856.0;38041 B17856.57;40539 B17856.58;44402 B17856.59;46010 B17856.60;44452 B178\
      56.17;46031 B17856.18;46092 B17856.19;47285 B17856.20;40716 B17856.41;43251 B17856.42;46\
      665 B17856.43;47475 B17856.73;46697 B17856.21;47486 B17856.22;47507 B17856.23;47688 B178\
      56.24;40743 B17856.53;43263 B17856.54;46727 B17856.55;47482 B17856.74;46769 B17856.25;47\
      502 B17856.75;47523 B17856.65;47698 B17856.28;43412 B17856.45;43598 B17856.46;47622 B178\
      56.47;47767 B17856.77;47635 B17856.29;47774 B17856.30;47786 B17856.31;47836 B17856.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15652 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-155583) 8388608, degreeTerms% "15652 1;1565\
    7 -1;30740 -1;34573 -2;36749 -1;37796 -1;42744 -2;43472 -1;37812 -1;42755 -2;43479 -1;4305\
    5 -1;47018 -2;47218 -1;40547 -1;46021 -2;47287 -1;43249 -1;47475 -2;47690 -1;43268 -1;4749\
    9 -2;47699 -1;43595 -1;47767 -2;47837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15657 B17856.0;30740 B17856.61;34573 B17856.62;34573 B17856.2;36749 B17856.4;37796 B17856\
      .34;42744 B17856.36;42744 B17856.6;43472 B17856.8;37812 B17856.50;42755 B17856.52;42755 \
      B17856.10;43479 B17856.12;43055 B17856.38;47018 B17856.40;47018 B17856.14;47218 B17856.1\
      6;40547 B17856.58;46021 B17856.60;46021 B17856.18;47287 B17856.72;43249 B17856.42;47475 \
      B17856.44;47475 B17856.22;47690 B17856.24;43268 B17856.54;47499 B17856.74;47499 B17856.7\
      5;47699 B17856.76;43595 B17856.46;47767 B17856.48;47767 B17856.30;47837 B17856.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15652 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-850423) 67108864, degreeTerms% "15652 1;15656 -\
    1;31203 -1;34573 -1;34608 -1;36749 -1;40101 -1;42744 -1;42790 -1;43472 -1;40132 -1;42755 -1;42\
    802 -1;43479 -1;46263 -1;47018 -1;47064 -1;47218 -1;44430 -1;46021 -1;46115 -1;47287 -1;46662 \
    -1;47475 -1;47510 -1;47690 -1;46751 -1;47499 -1;47534 -1;47699 -1;47616 -1;47767 -1;47787 -1;4\
    7837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15656 B17856.69;31203 B17856.63;34573 B17856.62;34608 B17856.3;36749 B17856.4;40101 B17856.35;\
    42744 B17856.36;42790 B17856.7;43472 B17856.8;40132 B17856.51;42755 B17856.52;42802 B17856.11;\
    43479 B17856.12;46263 B17856.39;47018 B17856.40;47064 B17856.15;47218 B17856.16;44430 B17856.5\
    9;46021 B17856.60;46115 B17856.19;47287 B17856.72;46662 B17856.43;47475 B17856.44;47510 B17856\
    .23;47690 B17856.24;46751 B17856.55;47499 B17856.74;47534 B17856.27;47699 B17856.76;47616 B178\
    56.47;47767 B17856.48;47787 B17856.31;47837 B17856.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-850423) 67108864, degreeTerms% "15652 1;15656 -\
    1;31203 -1;34573 -1;34608 -1;36749 -1;40101 -1;42744 -1;42790 -1;43472 -1;40132 -1;42755 -1;42\
    802 -1;43479 -1;46263 -1;47018 -1;47064 -1;47218 -1;44430 -1;46021 -1;46115 -1;47287 -1;46662 \
    -1;47475 -1;47510 -1;47690 -1;46751 -1;47499 -1;47534 -1;47699 -1;47616 -1;47767 -1;47787 -1;4\
    7837 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15652 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-484721) 67108864, degreeTerms% "15652 1;15655 -\
    1;36919 -1;37796 -1;40101 -2;42744 -2;42790 -1;43472 -1;40601 -1;43055 -1;46263 -2;47018 -2;47\
    064 -1;47218 -1;40713 -1;43249 -1;46662 -2;47475 -2;47510 -1;47690 -1;43406 -1;43595 -1;47616 \
    -2;47767 -2;47787 -1;47837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15655 B17856.0;36919 B17856.33;37796 B17856.34;40101 B17856.35;42744 B17856.36;40101 B178\
      56.5;42744 B17856.6;42790 B17856.7;43472 B17856.8;40601 B17856.37;43055 B17856.38;46263 \
      B17856.39;47018 B17856.40;46263 B17856.13;47018 B17856.14;47064 B17856.15;47218 B17856.1\
      6;40713 B17856.41;43249 B17856.42;46662 B17856.43;47475 B17856.44;46662 B17856.21;47475 \
      B17856.22;47510 B17856.23;47690 B17856.24;43406 B17856.45;43595 B17856.46;47616 B17856.4\
      7;47767 B17856.48;47616 B17856.29;47767 B17856.30;47787 B17856.31;47837 B17856.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15652 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-976751) 67108864, degreeTerms% "15652 1;15654 -\
    1;36960 -1;37812 -1;40132 -2;42755 -2;42802 -1;43479 -1;40601 -1;43055 -1;46263 -2;47018 -2;47\
    064 -1;47218 -1;40757 -1;43268 -1;46751 -2;47499 -2;47534 -1;47699 -1;43406 -1;43595 -1;47616 \
    -2;47767 -2;47787 -1;47837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15654 B17856.0;36960 B17856.49;37812 B17856.50;40132 B17856.51;42755 B17856.52;40132 B17856.9;\
    42755 B17856.10;42802 B17856.11;43479 B17856.12;40601 B17856.37;43055 B17856.38;46263 B17856.3\
    9;47018 B17856.40;46263 B17856.13;47018 B17856.14;47064 B17856.15;47218 B17856.16;40757 B17856\
    .53;43268 B17856.54;46751 B17856.55;47499 B17856.74;46751 B17856.25;47499 B17856.75;47534 B178\
    56.27;47699 B17856.76;43406 B17856.45;43595 B17856.46;47616 B17856.47;47767 B17856.48;47616 B1\
    7856.29;47767 B17856.30;47787 B17856.31;47837 B17856.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15652 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-998781) 67108864, degreeTerms% "15652 1;15653 -\
    1;38062 -1;40547 -1;44430 -2;46021 -2;46115 -1;47287 -1;40713 -1;43249 -1;46662 -2;47475 -2;47\
    510 -1;47690 -1;40757 -1;43268 -1;46751 -2;47499 -2;47534 -1;47699 -1;43406 -1;43595 -1;47616 \
    -2;47767 -2;47787 -1;47837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15653 B17856.0;38062 B17856.57;40547 B17856.58;44430 B17856.59;46021 B17856.60;44430 B178\
      56.17;46021 B17856.18;46115 B17856.19;47287 B17856.72;40713 B17856.41;43249 B17856.42;46\
      662 B17856.43;47475 B17856.44;46662 B17856.21;47475 B17856.22;47510 B17856.23;47690 B178\
      56.24;40757 B17856.53;43268 B17856.54;46751 B17856.55;47499 B17856.74;46751 B17856.25;47\
      499 B17856.75;47534 B17856.27;47699 B17856.76;43406 B17856.45;43595 B17856.46;47616 B178\
      56.47;47767 B17856.48;47616 B17856.29;47767 B17856.30;47787 B17856.31;47837 B17856.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15658 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-937715) 67108864, degreeTerms% "15658 1;15662 -\
    1;30741 -1;34574 -2;36750 -1;37801 -2;42747 -2;42752 -2;43473 -2;43058 -1;47019 -2;47219 -1;40\
    549 -1;46022 -2;47289 -1;43255 -2;47479 -2;47484 -2;47693 -2;43597 -1;47769 -2;47838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15662 B17856.0;30741 B17856.61;34574 B17856.62;34574 B17856.78;36750 B17856.4;37801 B17856.34;\
    42747 B17856.36;42752 B17856.6;43473 B17856.8;37801 B17856.79;42752 B17856.52;42747 B17856.10;\
    43473 B17856.80;43058 B17856.38;47019 B17856.40;47019 B17856.81;47219 B17856.16;40549 B17856.5\
    8;46022 B17856.60;46022 B17856.82;47289 B17856.72;43255 B17856.42;47479 B17856.73;47484 B17856\
    .22;47693 B17856.24;43255 B17856.83;47484 B17856.56;47479 B17856.75;47693 B17856.84;43597 B178\
    56.46;47769 B17856.48;47769 B17856.85;47838 B17856.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15658 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-117651) 8388608, degreeTerms% "15658 1;1566\
    1 -1;31204 -1;34574 -1;34609 -1;36750 -1;40107 -1;42747 -1;42792 -2;43473 -2;40126 -1;4275\
    2 -1;46266 -1;47019 -1;47065 -1;47219 -1;44431 -1;46022 -1;46116 -1;47289 -1;46674 -1;4747\
    9 -1;47514 -2;47693 -2;46694 -1;47484 -1;47620 -1;47769 -1;47788 -1;47838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15661 B17856.86;31204 B17856.63;34574 B17856.62;34609 B17856.3;36750 B17856.4;40107 B17856.35;\
    42747 B17856.36;42792 B17856.7;43473 B17856.8;40126 B17856.51;42752 B17856.52;42792 B17856.87;\
    43473 B17856.80;46266 B17856.39;47019 B17856.40;47065 B17856.15;47219 B17856.16;44431 B17856.5\
    9;46022 B17856.60;46116 B17856.19;47289 B17856.72;46674 B17856.43;47479 B17856.73;47514 B17856\
    .23;47693 B17856.24;46694 B17856.55;47484 B17856.56;47514 B17856.88;47693 B17856.84;47620 B178\
    56.47;47769 B17856.48;47788 B17856.31;47838 B17856.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15658 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-117651) 8388608, degreeTerms% "15658 1;15661 -\
    1;31204 -1;34574 -1;34609 -1;36750 -1;40126 -1;42752 -1;42792 -2;43473 -2;40107 -1;42747 -1;46\
    266 -1;47019 -1;47065 -1;47219 -1;44431 -1;46022 -1;46116 -1;47289 -1;46694 -1;47484 -1;47514 \
    -2;47693 -2;46674 -1;47479 -1;47620 -1;47769 -1;47788 -1;47838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15661 B17856.86;31204 B17856.63;34574 B17856.62;34609 B17856.3;36750 B17856.4;40107 B17856.35;\
    42747 B17856.36;42792 B17856.7;43473 B17856.8;40126 B17856.51;42752 B17856.52;42792 B17856.87;\
    43473 B17856.80;46266 B17856.39;47019 B17856.40;47065 B17856.15;47219 B17856.16;44431 B17856.5\
    9;46022 B17856.60;46116 B17856.19;47289 B17856.72;46674 B17856.43;47479 B17856.73;47514 B17856\
    .23;47693 B17856.24;46694 B17856.55;47484 B17856.56;47514 B17856.88;47693 B17856.84;47620 B178\
    56.47;47769 B17856.48;47788 B17856.31;47838 B17856.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15658 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-914579) 67108864, degreeTerms% "15658 1;15660 \
    -1;36928 -1;37801 -1;40107 -1;42747 -1;40126 -1;42752 -1;42792 -1;43473 -1;40604 -1;43058 -1;4\
    6266 -2;47019 -2;47065 -1;47219 -1;40723 -1;43255 -1;46674 -1;47479 -1;46694 -1;47484 -1;4751\
    4 -1;47693 -1;43409 -1;43597 -1;47620 -2;47769 -2;47788 -1;47838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15660 B17856.86;36928 B17856.33;37801 B17856.34;40107 B17856.35;42747 B17856.36;40126 B17\
      856.5;42752 B17856.6;42792 B17856.7;43473 B17856.8;40604 B17856.37;43058 B17856.38;4626\
      6 B17856.39;47019 B17856.40;46266 B17856.89;47019 B17856.81;47065 B17856.15;47219 B17856\
      .16;40723 B17856.41;43255 B17856.42;46674 B17856.43;47479 B17856.73;46694 B17856.21;4748\
      4 B17856.22;47514 B17856.23;47693 B17856.24;43409 B17856.45;43597 B17856.46;47620 B17856\
      .47;47769 B17856.48;47620 B17856.90;47769 B17856.85;47788 B17856.31;47838 B17856.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15658 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-914579) 67108864, degreeTerms% "15658 1;15660 \
    -1;36928 -1;37801 -1;40126 -1;42752 -1;40107 -1;42747 -1;42792 -1;43473 -1;40604 -1;43058 -1;4\
    6266 -2;47019 -2;47065 -1;47219 -1;40723 -1;43255 -1;46694 -1;47484 -1;46674 -1;47479 -1;4751\
    4 -1;47693 -1;43409 -1;43597 -1;47620 -2;47769 -2;47788 -1;47838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15660 B17856.86;36928 B17856.33;37801 B17856.34;40107 B17856.35;42747 B17856.36;40126 B17\
      856.5;42752 B17856.6;42792 B17856.7;43473 B17856.8;40604 B17856.37;43058 B17856.38;4626\
      6 B17856.39;47019 B17856.40;46266 B17856.89;47019 B17856.81;47065 B17856.15;47219 B17856\
      .16;40723 B17856.41;43255 B17856.42;46674 B17856.43;47479 B17856.73;46694 B17856.21;4748\
      4 B17856.22;47514 B17856.23;47693 B17856.24;43409 B17856.45;43597 B17856.46;47620 B17856\
      .47;47769 B17856.48;47620 B17856.90;47769 B17856.85;47788 B17856.31;47838 B17856.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15658 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-398459) 33554432, degreeTerms% "15658 1;15659 \
    -1;38064 -1;40549 -1;44431 -2;46022 -2;46116 -1;47289 -1;40723 -2;43255 -2;46674 -2;47479 -2;4\
    6694 -2;47484 -2;47514 -2;47693 -2;43409 -1;43597 -1;47620 -2;47769 -2;47788 -1;47838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15659 B17856.0;38064 B17856.57;40549 B17856.58;44431 B17856.59;46022 B17856.60;44431 B178\
      56.91;46022 B17856.82;46116 B17856.19;47289 B17856.72;40723 B17856.41;43255 B17856.42;46\
      674 B17856.43;47479 B17856.73;46694 B17856.21;47484 B17856.22;47514 B17856.23;47693 B178\
      56.24;40723 B17856.92;43255 B17856.83;46694 B17856.55;47484 B17856.56;46674 B17856.25;47\
      479 B17856.75;47514 B17856.88;47693 B17856.84;43409 B17856.45;43597 B17856.46;47620 B178\
      56.47;47769 B17856.48;47620 B17856.90;47769 B17856.85;47788 B17856.31;47838 B17856.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15663 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1330363) 67108864, degreeTerms% "15663 1;1\
    5669 -1;30742 -1;34575 -1;34579 -1;36751 -1;37802 -1;42748 -1;42759 -1;43474 -1;37813 -1;4\
    2756 -1;42762 -1;43481 -1;43061 -1;47020 -1;47031 -1;47220 -1;40540 -1;46019 -1;46014 -1;4\
    7288 -1;43252 -1;47478 -1;47483 -1;47692 -1;43264 -1;47498 -1;47487 -1;47700 -1;43599 -1;4\
    7770 -1;47773 -1;47839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15669 B17856.0;30742 B17856.61;34575 B17856.62;34579 B17856.2;36751 B17856.4;37802 B17856\
      .34;42748 B17856.36;42759 B17856.6;43474 B17856.8;37813 B17856.50;42756 B17856.52;42762 \
      B17856.10;43481 B17856.12;43061 B17856.38;47020 B17856.40;47031 B17856.14;47220 B17856.1\
      6;40540 B17856.93;46019 B17856.60;46014 B17856.18;47288 B17856.72;43252 B17856.42;47478 \
      B17856.73;47483 B17856.94;47692 B17856.24;43264 B17856.83;47498 B17856.74;47487 B17856.7\
      5;47700 B17856.76;43599 B17856.46;47770 B17856.48;47773 B17856.30;47839 B17856.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15663 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-185467) 8388608, degreeTerms% "15663 1;15668 -\
    1;31205 -1;34575 -1;34610 -1;36751 -1;40108 -1;42748 -1;42793 -1;43474 -1;40133 -1;42756 -1;42\
    803 -1;43481 -1;46270 -1;47020 -1;47067 -1;47220 -1;44425 -1;46019 -1;46096 -1;47288 -1;46670 \
    -1;47478 -1;47512 -1;47692 -1;46747 -1;47498 -1;47526 -1;47700 -1;47624 -1;47770 -1;47789 -1;4\
    7839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15668 B17856.0;31205 B17856.63;34575 B17856.62;34610 B17856.3;36751 B17856.4;40108 B17856\
      .35;42748 B17856.36;42793 B17856.7;43474 B17856.8;40133 B17856.51;42756 B17856.52;42803 \
      B17856.64;43481 B17856.12;46270 B17856.39;47020 B17856.40;47067 B17856.15;47220 B17856.1\
      6;44425 B17856.59;46019 B17856.60;46096 B17856.95;47288 B17856.72;46670 B17856.43;47478 \
      B17856.73;47512 B17856.23;47692 B17856.24;46747 B17856.55;47498 B17856.74;47526 B17856.8\
      8;47700 B17856.76;47624 B17856.47;47770 B17856.48;47789 B17856.31;47839 B17856.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17904


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15663 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1227447) 67108864, degreeTerms% "15663 1;15\
    667 -1;31212 -1;34579 -1;34610 -1;36751 -1;40137 -1;42759 -1;42793 -1;43474 -1;40143 -1;42\
    762 -1;42803 -1;43481 -1;46285 -1;47031 -1;47067 -1;47220 -1;44409 -1;46014 -1;46096 -1;47\
    288 -1;46692 -1;47483 -1;47512 -1;47692 -1;46734 -1;47487 -1;47526 -1;47700 -1;47633 -1;47\
    773 -1;47789 -1;47839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15667 B17856.0;31212 B17856.1;34579 B17856.2;34610 B17856.3;36751 B17856.4;40137 B17856.5;4275\
    9 B17856.6;42793 B17856.7;43474 B17856.8;40143 B17856.9;42762 B17856.10;42803 B17856.64;43481 \
    B17856.12;46285 B17856.13;47031 B17856.14;47067 B17856.15;47220 B17856.16;44409 B17856.17;4601\
    4 B17856.18;46096 B17856.95;47288 B17856.72;46692 B17856.21;47483 B17856.94;47512 B17856.23;47\
    692 B17856.24;46734 B17856.25;47487 B17856.75;47526 B17856.88;47700 B17856.76;47633 B17856.29;\
    47773 B17856.30;47789 B17856.31;47839 B17856.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15663 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1342693) 67108864, degreeTerms% "15663 1;15\
    666 -1;36929 -1;37802 -1;40108 -1;42748 -1;40137 -1;42759 -1;42793 -1;43474 -1;40610 -1;43\
    061 -1;46270 -1;47020 -1;46285 -1;47031 -1;47067 -1;47220 -1;40717 -1;43252 -1;46670 -1;47\
    478 -1;46692 -1;47483 -1;47512 -1;47692 -1;43413 -1;43599 -1;47624 -1;47770 -1;47633 -1;47\
    773 -1;47789 -1;47839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15666 B17856.0;36929 B17856.33;37802 B17856.34;40108 B17856.35;42748 B17856.36;40137 B178\
      56.5;42759 B17856.6;42793 B17856.7;43474 B17856.8;40610 B17856.37;43061 B17856.38;46270 \
      B17856.39;47020 B17856.40;46285 B17856.13;47031 B17856.14;47067 B17856.15;47220 B17856.1\
      6;40717 B17856.41;43252 B17856.42;46670 B17856.43;47478 B17856.73;46692 B17856.21;47483 \
      B17856.94;47512 B17856.23;47692 B17856.24;43413 B17856.45;43599 B17856.46;47624 B17856.4\
      7;47770 B17856.48;47633 B17856.29;47773 B17856.30;47789 B17856.31;47839 B17856.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15663 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1383761) 67108864, degreeTerms% "15663 1;15\
    665 -1;36961 -1;37813 -1;40133 -1;42756 -1;40143 -1;42762 -1;42803 -1;43481 -1;40610 -1;43\
    061 -1;46270 -1;47020 -1;46285 -1;47031 -1;47067 -1;47220 -1;40744 -1;43264 -1;46747 -1;47\
    498 -1;46734 -1;47487 -1;47526 -1;47700 -1;43413 -1;43599 -1;47624 -1;47770 -1;47633 -1;47\
    773 -1;47789 -1;47839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15665 B17856.0;36961 B17856.49;37813 B17856.50;40133 B17856.51;42756 B17856.52;40143 B17856.9;\
    42762 B17856.10;42803 B17856.64;43481 B17856.12;40610 B17856.37;43061 B17856.38;46270 B17856.3\
    9;47020 B17856.40;46285 B17856.13;47031 B17856.14;47067 B17856.15;47220 B17856.16;40744 B17856\
    .92;43264 B17856.83;46747 B17856.55;47498 B17856.74;46734 B17856.25;47487 B17856.75;47526 B178\
    56.88;47700 B17856.76;43413 B17856.45;43599 B17856.46;47624 B17856.47;47770 B17856.48;47633 B1\
    7856.29;47773 B17856.30;47789 B17856.31;47839 B17856.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15663 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1298835) 67108864, degreeTerms% "15663 1;15\
    664 -1;38042 -1;40540 -1;44425 -1;46019 -1;44409 -1;46014 -1;46096 -1;47288 -1;40717 -1;43\
    252 -1;46670 -1;47478 -1;46692 -1;47483 -1;47512 -1;47692 -1;40744 -1;43264 -1;46747 -1;47\
    498 -1;46734 -1;47487 -1;47526 -1;47700 -1;43413 -1;43599 -1;47624 -1;47770 -1;47633 -1;47\
    773 -1;47789 -1;47839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15664 B17856.0;38042 B17856.96;40540 B17856.93;44425 B17856.59;46019 B17856.60;44409 B178\
      56.17;46014 B17856.18;46096 B17856.95;47288 B17856.72;40717 B17856.41;43252 B17856.42;46\
      670 B17856.43;47478 B17856.73;46692 B17856.21;47483 B17856.94;47512 B17856.23;47692 B178\
      56.24;40744 B17856.92;43264 B17856.83;46747 B17856.55;47498 B17856.74;46734 B17856.25;47\
      487 B17856.75;47526 B17856.88;47700 B17856.76;43413 B17856.45;43599 B17856.46;47624 B178\
      56.47;47770 B17856.48;47633 B17856.29;47773 B17856.30;47789 B17856.31;47839 B17856.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15670 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-33365) 2097152, degreeTerms% "15670 1;1567\
    6 -1;30743 -1;34576 -1;34589 -1;36752 -1;37797 -1;42745 -1;42771 -1;43475 -1;37805 -1;4275\
    3 -1;42777 -1;43482 -1;43051 -1;47021 -1;47038 -1;47221 -1;40545 -1;46023 -1;46038 -1;4729\
    0 -1;43243 -1;47476 -1;47481 -1;47695 -1;43247 -1;47491 -1;47495 -1;47703 -1;43592 -1;4776\
    0 -1;47761 -1;47840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15676 B17856.0;30743 B17856.61;34576 B17856.62;34589 B17856.2;36752 B17856.4;37797 B17856\
      .34;42745 B17856.36;42771 B17856.6;43475 B17856.8;37805 B17856.50;42753 B17856.52;42777 \
      B17856.10;43482 B17856.12;43051 B17856.38;47021 B17856.40;47038 B17856.14;47221 B17856.1\
      6;40545 B17856.58;46023 B17856.60;46038 B17856.18;47290 B17856.72;43243 B17856.42;47476 \
      B17856.44;47481 B17856.22;47695 B17856.24;43247 B17856.54;47491 B17856.56;47495 B17856.2\
      6;47703 B17856.76;43592 B17856.46;47760 B17856.48;47761 B17856.30;47840 B17856.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15670 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1087849) 67108864, degreeTerms% "15670 1;15\
    675 -1;31206 -1;34576 -1;34615 -1;36752 -1;40102 -1;42745 -1;42796 -1;43475 -1;40127 -1;42\
    753 -1;42805 -1;43482 -1;46261 -1;47021 -1;47071 -1;47221 -1;44432 -1;46023 -1;46122 -1;47\
    290 -1;46663 -1;47476 -1;47517 -1;47695 -1;46706 -1;47491 -1;47537 -1;47703 -1;47608 -1;47\
    760 -1;47793 -1;47840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15675 B17856.0;31206 B17856.63;34576 B17856.62;34615 B17856.3;36752 B17856.4;40102 B17856\
      .35;42745 B17856.36;42796 B17856.7;43475 B17856.8;40127 B17856.51;42753 B17856.52;42805 \
      B17856.64;43482 B17856.12;46261 B17856.39;47021 B17856.40;47071 B17856.15;47221 B17856.1\
      6;44432 B17856.59;46023 B17856.60;46122 B17856.19;47290 B17856.72;46663 B17856.43;47476 \
      B17856.44;47517 B17856.23;47695 B17856.24;46706 B17856.55;47491 B17856.56;47537 B17856.6\
      5;47703 B17856.76;47608 B17856.47;47760 B17856.48;47793 B17856.31;47840 B17856.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15670 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1356017) 67108864, degreeTerms% "15670 1;15\
    674 -1;31242 -1;34589 -1;34615 -1;36752 -1;40165 -1;42771 -1;42796 -1;43475 -1;40177 -1;42\
    777 -1;42805 -1;43482 -1;46300 -1;47038 -1;47071 -1;47221 -1;44470 -1;46038 -1;46122 -1;47\
    290 -1;46690 -1;47481 -1;47517 -1;47695 -1;46713 -1;47495 -1;47537 -1;47703 -1;47609 -1;47\
    761 -1;47793 -1;47840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15674 B17856.0;31242 B17856.1;34589 B17856.2;34615 B17856.3;36752 B17856.4;40165 B17856.5;4277\
    1 B17856.6;42796 B17856.7;43475 B17856.8;40177 B17856.9;42777 B17856.10;42805 B17856.64;43482 \
    B17856.12;46300 B17856.13;47038 B17856.14;47071 B17856.15;47221 B17856.16;44470 B17856.17;4603\
    8 B17856.18;46122 B17856.19;47290 B17856.72;46690 B17856.21;47481 B17856.22;47517 B17856.23;47\
    695 B17856.24;46713 B17856.25;47495 B17856.26;47537 B17856.65;47703 B17856.76;47609 B17856.29;\
    47761 B17856.30;47793 B17856.31;47840 B17856.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15670 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1043755) 67108864, degreeTerms% "15670 1;15\
    673 -1;36920 -1;37797 -1;40102 -1;42745 -1;40165 -1;42771 -1;42796 -1;43475 -1;40586 -1;43\
    051 -1;46261 -1;47021 -1;46300 -1;47038 -1;47071 -1;47221 -1;40704 -1;43243 -1;46663 -1;47\
    476 -1;46690 -1;47481 -1;47517 -1;47695 -1;43389 -1;43592 -1;47608 -1;47760 -1;47609 -1;47\
    761 -1;47793 -1;47840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15673 B17856.0;36920 B17856.33;37797 B17856.34;40102 B17856.35;42745 B17856.36;40165 B178\
      56.5;42771 B17856.6;42796 B17856.7;43475 B17856.8;40586 B17856.37;43051 B17856.38;46261 \
      B17856.39;47021 B17856.40;46300 B17856.13;47038 B17856.14;47071 B17856.15;47221 B17856.1\
      6;40704 B17856.41;43243 B17856.42;46663 B17856.43;47476 B17856.44;46690 B17856.21;47481 \
      B17856.22;47517 B17856.23;47695 B17856.24;43389 B17856.45;43592 B17856.46;47608 B17856.4\
      7;47760 B17856.48;47609 B17856.29;47761 B17856.30;47793 B17856.31;47840 B17856.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15670 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-933647) 67108864, degreeTerms% "15670 1;15672 -\
    1;36935 -1;37805 -1;40127 -1;42753 -1;40177 -1;42777 -1;42805 -1;43482 -1;40586 -1;43051 -1;46\
    261 -1;47021 -1;46300 -1;47038 -1;47071 -1;47221 -1;40711 -1;43247 -1;46706 -1;47491 -1;46713 \
    -1;47495 -1;47537 -1;47703 -1;43389 -1;43592 -1;47608 -1;47760 -1;47609 -1;47761 -1;47793 -1;4\
    7840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15672 B17856.0;36935 B17856.49;37805 B17856.50;40127 B17856.51;42753 B17856.52;40177 B17856.9;\
    42777 B17856.10;42805 B17856.64;43482 B17856.12;40586 B17856.37;43051 B17856.38;46261 B17856.3\
    9;47021 B17856.40;46300 B17856.13;47038 B17856.14;47071 B17856.15;47221 B17856.16;40711 B17856\
    .53;43247 B17856.54;46706 B17856.55;47491 B17856.56;46713 B17856.25;47495 B17856.26;47537 B178\
    56.65;47703 B17856.76;43389 B17856.45;43592 B17856.46;47608 B17856.47;47760 B17856.48;47609 B1\
    7856.29;47761 B17856.30;47793 B17856.31;47840 B17856.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15670 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-551621) 33554432, degreeTerms% "15670 1;15671 -\
    1;38060 -1;40545 -1;44432 -1;46023 -1;44470 -1;46038 -1;46122 -1;47290 -1;40704 -1;43243 -1;46\
    663 -1;47476 -1;46690 -1;47481 -1;47517 -1;47695 -1;40711 -1;43247 -1;46706 -1;47491 -1;46713 \
    -1;47495 -1;47537 -1;47703 -1;43389 -1;43592 -1;47608 -1;47760 -1;47609 -1;47761 -1;47793 -1;4\
    7840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15671 B17856.0;38060 B17856.57;40545 B17856.58;44432 B17856.59;46023 B17856.60;44470 B178\
      56.17;46038 B17856.18;46122 B17856.19;47290 B17856.72;40704 B17856.41;43243 B17856.42;46\
      663 B17856.43;47476 B17856.44;46690 B17856.21;47481 B17856.22;47517 B17856.23;47695 B178\
      56.24;40711 B17856.53;43247 B17856.54;46706 B17856.55;47491 B17856.56;46713 B17856.25;47\
      495 B17856.26;47537 B17856.65;47703 B17856.76;43389 B17856.45;43592 B17856.46;47608 B178\
      56.47;47760 B17856.48;47609 B17856.29;47761 B17856.30;47793 B17856.31;47840 B17856.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15677 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-931909) 33554432, degreeTerms% "15677 1;15682 \
    -1;30744 -1;34577 -1;34590 -1;36753 -1;37814 -2;42757 -2;42784 -2;43484 -2;43065 -1;47030 -1;4\
    7041 -1;47223 -1;40535 -1;46009 -1;46029 -1;47284 -1;43260 -2;47480 -2;47501 -2;47697 -2;4360\
    0 -1;47771 -1;47775 -1;47841 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15682 B17856.0;30744 B17856.61;34577 B17856.62;34590 B17856.2;36753 B17856.4;37814 B17856\
      .34;42757 B17856.36;42784 B17856.6;43484 B17856.8;37814 B17856.50;42757 B17856.52;42784 \
      B17856.10;43484 B17856.12;43065 B17856.38;47030 B17856.40;47041 B17856.14;47223 B17856.1\
      6;40535 B17856.58;46009 B17856.60;46029 B17856.18;47284 B17856.20;43260 B17856.42;47480 \
      B17856.73;47501 B17856.94;47697 B17856.24;43260 B17856.54;47480 B17856.74;47501 B17856.7\
      5;47697 B17856.28;43600 B17856.46;47771 B17856.77;47775 B17856.30;47841 B17856.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15677 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-983851) 33554432, degreeTerms% "15677 1;15681 \
    -1;31207 -1;34577 -1;34616 -1;36753 -1;40134 -2;42757 -2;42807 -2;43484 -2;46281 -1;47030 -1;4\
    7082 -1;47223 -1;44400 -1;46009 -1;46090 -1;47284 -1;46725 -2;47480 -2;47521 -2;47697 -2;4764\
    0 -1;47771 -1;47794 -1;47841 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15681 B17856.0;31207 B17856.63;34577 B17856.62;34616 B17856.3;36753 B17856.4;40134 B17856\
      .35;42757 B17856.36;42807 B17856.7;43484 B17856.8;40134 B17856.51;42757 B17856.52;42807 \
      B17856.64;43484 B17856.12;46281 B17856.39;47030 B17856.40;47082 B17856.15;47223 B17856.1\
      6;44400 B17856.59;46009 B17856.60;46090 B17856.19;47284 B17856.20;46725 B17856.43;47480 \
      B17856.73;47521 B17856.23;47697 B17856.24;46725 B17856.55;47480 B17856.74;47521 B17856.6\
      5;47697 B17856.28;47640 B17856.47;47771 B17856.77;47794 B17856.31;47841 B17856.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15677 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-904495) 33554432, degreeTerms% "15677 1;15680 \
    -1;31243 -1;34590 -1;34616 -1;36753 -1;40199 -2;42784 -2;42807 -2;43484 -2;46331 -1;47041 -1;4\
    7082 -1;47223 -1;44448 -1;46029 -1;46090 -1;47284 -1;46765 -2;47501 -2;47521 -2;47697 -2;4764\
    7 -1;47775 -1;47794 -1;47841 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15680 B17856.0;31243 B17856.1;34590 B17856.2;34616 B17856.3;36753 B17856.4;40199 B17856.5;4278\
    4 B17856.6;42807 B17856.7;43484 B17856.8;40199 B17856.9;42784 B17856.10;42807 B17856.64;43484 \
    B17856.12;46331 B17856.13;47041 B17856.14;47082 B17856.15;47223 B17856.16;44448 B17856.17;4602\
    9 B17856.18;46090 B17856.19;47284 B17856.20;46765 B17856.21;47501 B17856.94;47521 B17856.23;47\
    697 B17856.24;46765 B17856.25;47501 B17856.75;47521 B17856.65;47697 B17856.28;47647 B17856.29;\
    47775 B17856.30;47794 B17856.31;47841 B17856.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15677 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1206787) 67108864, degreeTerms% "15677 1;1\
    5679 -1;36962 -1;37814 -1;40134 -1;42757 -1;40199 -1;42784 -1;42807 -1;43484 -1;40623 -1;4\
    3065 -1;46281 -1;47030 -1;46331 -1;47041 -1;47082 -1;47223 -1;40737 -1;43260 -1;46725 -1;4\
    7480 -1;46765 -1;47501 -1;47521 -1;47697 -1;43427 -1;43600 -1;47640 -1;47771 -1;47647 -1;4\
    7775 -1;47794 -1;47841 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15679 B17856.68;36962 B17856.33;37814 B17856.34;40134 B17856.35;42757 B17856.36;40199 B17\
      856.5;42784 B17856.6;42807 B17856.7;43484 B17856.8;40623 B17856.37;43065 B17856.38;4628\
      1 B17856.39;47030 B17856.40;46331 B17856.13;47041 B17856.14;47082 B17856.15;47223 B17856\
      .16;40737 B17856.41;43260 B17856.42;46725 B17856.43;47480 B17856.73;46765 B17856.21;4750\
      1 B17856.94;47521 B17856.23;47697 B17856.24;43427 B17856.45;43600 B17856.46;47640 B17856\
      .47;47771 B17856.77;47647 B17856.29;47775 B17856.30;47794 B17856.31;47841 B17856.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1206787) 67108864, degreeTerms% "15677 1;1\
    5679 -1;36962 -1;37814 -1;40134 -1;42757 -1;40199 -1;42784 -1;42807 -1;43484 -1;40623 -1;4\
    3065 -1;46281 -1;47030 -1;46331 -1;47041 -1;47082 -1;47223 -1;40737 -1;43260 -1;46725 -1;4\
    7480 -1;46765 -1;47501 -1;47521 -1;47697 -1;43427 -1;43600 -1;47640 -1;47771 -1;47647 -1;4\
    7775 -1;47794 -1;47841 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15677 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1140503) 67108864, degreeTerms% "15677 1;1\
    5678 -1;38034 -1;40535 -1;44400 -1;46009 -1;44448 -1;46029 -1;46090 -1;47284 -1;40737 -2;4\
    3260 -2;46725 -2;47480 -2;46765 -2;47501 -2;47521 -2;47697 -2;43427 -1;43600 -1;47640 -1;4\
    7771 -1;47647 -1;47775 -1;47794 -1;47841 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15678 B17856.0;38034 B17856.57;40535 B17856.58;44400 B17856.59;46009 B17856.60;44448 B178\
      56.17;46029 B17856.18;46090 B17856.19;47284 B17856.20;40737 B17856.41;43260 B17856.42;46\
      725 B17856.43;47480 B17856.73;46765 B17856.21;47501 B17856.94;47521 B17856.23;47697 B178\
      56.24;40737 B17856.53;43260 B17856.54;46725 B17856.55;47480 B17856.74;46765 B17856.25;47\
      501 B17856.75;47521 B17856.65;47697 B17856.28;43427 B17856.45;43600 B17856.46;47640 B178\
      56.47;47771 B17856.77;47647 B17856.29;47775 B17856.30;47794 B17856.31;47841 B17856.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17904
end
end
