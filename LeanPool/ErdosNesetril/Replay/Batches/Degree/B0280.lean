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
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Replay.Keys.P077
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part130
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows18048

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0280 -/
section
/- ENReplay.Batches.Degree.B0280 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17920


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15683 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1226139) 67108864, degreeTerms% "15683 1;15687 \
    -1;30745 -1;34580 -2;36755 -1;37815 -2;42763 -4;43485 -2;43066 -1;47032 -2;47224 -1;40536 -1;4\
    6012 -2;47287 -1;43261 -2;47486 -4;47699 -2;43601 -1;47774 -2;47842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15687 B17856.0;30745 B17856.61;34580 B17856.62;34580 B17856.2;36755 B17856.4;37815 B17856\
      .34;42763 B17856.36;42763 B17856.6;43485 B17856.8;37815 B17856.50;42763 B17856.52;42763 \
      B17856.10;43485 B17856.12;43066 B17856.38;47032 B17856.40;47032 B17856.14;47224 B17856.1\
      6;40536 B17856.58;46012 B17856.60;46012 B17856.18;47287 B17856.20;43261 B17856.42;47486 \
      B17856.73;47486 B17856.94;47699 B17856.24;43261 B17856.54;47486 B17856.74;47486 B17856.7\
      5;47699 B17856.28;43601 B17856.46;47774 B17856.77;47774 B17856.97;47842 B17856.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15683 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-952877) 67108864, degreeTerms% "15683 1;15686 -\
    1;31213 -1;34580 -1;34618 -1;36755 -1;40144 -2;42763 -2;42809 -2;43485 -2;46289 -1;47032 -1;47\
    083 -1;47224 -1;44405 -1;46012 -1;46094 -1;47287 -1;46730 -2;47486 -2;47524 -2;47699 -2;47642 \
    -1;47774 -1;47795 -1;47842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15686 B17856.69;31213 B17856.63;34580 B17856.62;34618 B17856.3;36755 B17856.4;40144 B17856.35;\
    42763 B17856.36;42809 B17856.7;43485 B17856.8;40144 B17856.51;42763 B17856.52;42809 B17856.64;\
    43485 B17856.12;46289 B17856.39;47032 B17856.40;47083 B17856.15;47224 B17856.16;44405 B17856.5\
    9;46012 B17856.60;46094 B17856.19;47287 B17856.20;46730 B17856.43;47486 B17856.73;47524 B17856\
    .23;47699 B17856.24;46730 B17856.55;47486 B17856.74;47524 B17856.65;47699 B17856.28;47642 B178\
    56.47;47774 B17856.77;47795 B17856.31;47842 B17856.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-952877) 67108864, degreeTerms% "15683 1;15686 -\
    1;31213 -1;34580 -1;34618 -1;36755 -1;40144 -2;42763 -2;42809 -2;43485 -2;46289 -1;47032 -1;47\
    083 -1;47224 -1;44405 -1;46012 -1;46094 -1;47287 -1;46730 -2;47486 -2;47524 -2;47699 -2;47642 \
    -1;47774 -1;47795 -1;47842 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15683 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-900047) 67108864, degreeTerms% "15683 1;15685 -\
    1;36963 -1;37815 -1;40144 -2;42763 -2;42809 -1;43485 -1;40624 -1;43066 -1;46289 -2;47032 -2;47\
    083 -1;47224 -1;40738 -1;43261 -1;46730 -2;47486 -2;47524 -1;47699 -1;43428 -1;43601 -1;47642 \
    -2;47774 -2;47795 -1;47842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15685 B17856.68;36963 B17856.33;37815 B17856.34;40144 B17856.35;42763 B17856.36;40144 B17\
      856.5;42763 B17856.6;42809 B17856.7;43485 B17856.8;40624 B17856.37;43066 B17856.38;4628\
      9 B17856.39;47032 B17856.40;46289 B17856.13;47032 B17856.14;47083 B17856.15;47224 B17856\
      .16;40738 B17856.41;43261 B17856.42;46730 B17856.43;47486 B17856.73;46730 B17856.21;4748\
      6 B17856.94;47524 B17856.23;47699 B17856.24;43428 B17856.45;43601 B17856.46;47642 B17856\
      .47;47774 B17856.77;47642 B17856.29;47774 B17856.97;47795 B17856.31;47842 B17856.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-900047) 67108864, degreeTerms% "15683 1;15685 -\
    1;36963 -1;37815 -1;40144 -2;42763 -2;42809 -1;43485 -1;40624 -1;43066 -1;46289 -2;47032 -2;47\
    083 -1;47224 -1;40738 -1;43261 -1;46730 -2;47486 -2;47524 -1;47699 -1;43428 -1;43601 -1;47642 \
    -2;47774 -2;47795 -1;47842 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15683 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-336145) 16777216, degreeTerms% "15683 1;15684 -\
    1;38035 -1;40536 -1;44405 -2;46012 -2;46094 -1;47287 -1;40738 -2;43261 -2;46730 -4;47486 -4;47\
    524 -2;47699 -2;43428 -1;43601 -1;47642 -2;47774 -2;47795 -1;47842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15684 B17856.0;38035 B17856.57;40536 B17856.58;44405 B17856.59;46012 B17856.60;44405 B178\
      56.17;46012 B17856.18;46094 B17856.19;47287 B17856.20;40738 B17856.41;43261 B17856.42;46\
      730 B17856.43;47486 B17856.73;46730 B17856.21;47486 B17856.94;47524 B17856.23;47699 B178\
      56.24;40738 B17856.53;43261 B17856.54;46730 B17856.55;47486 B17856.74;46730 B17856.25;47\
      486 B17856.75;47524 B17856.65;47699 B17856.28;43428 B17856.45;43601 B17856.46;47642 B178\
      56.47;47774 B17856.77;47642 B17856.29;47774 B17856.97;47795 B17856.31;47842 B17856.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15688 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-588735) 67108864, degreeTerms% "15688 1;15693 -\
    1;30746 -1;34581 -1;34591 -1;36757 -1;37806 -2;42760 -2;42778 -2;43486 -2;43053 -1;47033 -1;47\
    042 -1;47225 -1;40538 -1;46015 -1;46032 -1;47291 -1;43245 -2;47485 -2;47493 -2;47702 -2;43593 \
    -1;47762 -1;47763 -1;47843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15693 B17856.0;30746 B17856.61;34581 B17856.62;34591 B17856.2;36757 B17856.4;37806 B17856\
      .34;42760 B17856.36;42778 B17856.6;43486 B17856.8;37806 B17856.50;42760 B17856.52;42778 \
      B17856.10;43486 B17856.12;43053 B17856.38;47033 B17856.40;47042 B17856.14;47225 B17856.1\
      6;40538 B17856.58;46015 B17856.60;46032 B17856.18;47291 B17856.20;43245 B17856.42;47485 \
      B17856.73;47493 B17856.22;47702 B17856.24;43245 B17856.54;47485 B17856.74;47493 B17856.2\
      6;47702 B17856.28;43593 B17856.46;47762 B17856.48;47763 B17856.30;47843 B17856.32"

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
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15688 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-187805) 67108864, degreeTerms% "15688 1;15692 -\
    1;31214 -1;34581 -1;34622 -1;36757 -1;40138 -2;42760 -2;42812 -2;43486 -2;46283 -1;47033 -1;47\
    086 -1;47225 -1;44410 -1;46015 -1;46101 -1;47291 -1;46704 -2;47485 -2;47529 -2;47702 -2;47610 \
    -1;47762 -1;47797 -1;47843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15692 B17856.0;31214 B17856.63;34581 B17856.62;34622 B17856.3;36757 B17856.4;40138 B17856\
      .35;42760 B17856.36;42812 B17856.7;43486 B17856.8;40138 B17856.51;42760 B17856.52;42812 \
      B17856.64;43486 B17856.12;46283 B17856.39;47033 B17856.40;47086 B17856.15;47225 B17856.1\
      6;44410 B17856.59;46015 B17856.60;46101 B17856.19;47291 B17856.20;46704 B17856.43;47485 \
      B17856.73;47529 B17856.23;47702 B17856.24;46704 B17856.55;47485 B17856.74;47529 B17856.6\
      5;47702 B17856.28;47610 B17856.47;47762 B17856.48;47797 B17856.31;47843 B17856.32"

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
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15688 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-207591) 33554432, degreeTerms% "15688 1;15691 -\
    1;31244 -1;34591 -1;34622 -1;36757 -1;40178 -2;42778 -2;42812 -2;43486 -2;46304 -1;47042 -1;47\
    086 -1;47225 -1;44453 -1;46032 -1;46101 -1;47291 -1;46709 -2;47493 -2;47529 -2;47702 -2;47611 \
    -1;47763 -1;47797 -1;47843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15691 B17856.0;31244 B17856.1;34591 B17856.2;34622 B17856.3;36757 B17856.4;40178 B17856.5;4277\
    8 B17856.6;42812 B17856.7;43486 B17856.8;40178 B17856.9;42778 B17856.10;42812 B17856.64;43486 \
    B17856.12;46304 B17856.13;47042 B17856.14;47086 B17856.15;47225 B17856.16;44453 B17856.17;4603\
    2 B17856.18;46101 B17856.19;47291 B17856.20;46709 B17856.21;47493 B17856.22;47529 B17856.23;47\
    702 B17856.24;46709 B17856.25;47493 B17856.26;47529 B17856.65;47702 B17856.28;47611 B17856.29;\
    47763 B17856.30;47797 B17856.31;47843 B17856.32"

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
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15688 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-116033) 16777216, degreeTerms% "15688 1;15690 -\
    1;36936 -1;37806 -1;40138 -1;42760 -1;40178 -1;42778 -1;42812 -1;43486 -1;40590 -1;43053 -1;46\
    283 -1;47033 -1;46304 -1;47042 -1;47086 -1;47225 -1;40707 -1;43245 -1;46704 -1;47485 -1;46709 \
    -1;47493 -1;47529 -1;47702 -1;43392 -1;43593 -1;47610 -1;47762 -1;47611 -1;47763 -1;47797 -1;4\
    7843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15690 B17856.68;36936 B17856.33;37806 B17856.34;40138 B17856.35;42760 B17856.36;40178 B17\
      856.5;42778 B17856.6;42812 B17856.7;43486 B17856.8;40590 B17856.37;43053 B17856.38;4628\
      3 B17856.39;47033 B17856.40;46304 B17856.13;47042 B17856.14;47086 B17856.15;47225 B17856\
      .16;40707 B17856.41;43245 B17856.42;46704 B17856.43;47485 B17856.73;46709 B17856.21;4749\
      3 B17856.22;47529 B17856.23;47702 B17856.24;43392 B17856.45;43593 B17856.46;47610 B17856\
      .47;47762 B17856.48;47611 B17856.29;47763 B17856.30;47797 B17856.31;47843 B17856.32"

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
noncomputable def row10 : WeightedRow := ⟨mkRat (-116033) 16777216, degreeTerms% "15688 1;15\
    690 -1;36936 -1;37806 -1;40138 -1;42760 -1;40178 -1;42778 -1;42812 -1;43486 -1;40590 -1;43\
    053 -1;46283 -1;47033 -1;46304 -1;47042 -1;47086 -1;47225 -1;40707 -1;43245 -1;46704 -1;47\
    485 -1;46709 -1;47493 -1;47529 -1;47702 -1;43392 -1;43593 -1;47610 -1;47762 -1;47611 -1;47\
    763 -1;47797 -1;47843 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15688 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-9423) 16777216, degreeTerms% "15688 1;1568\
    9 -1;38040 -1;40538 -1;44410 -1;46015 -1;44453 -1;46032 -1;46101 -1;47291 -1;40707 -2;4324\
    5 -2;46704 -2;47485 -2;46709 -2;47493 -2;47529 -2;47702 -2;43392 -1;43593 -1;47610 -1;4776\
    2 -1;47611 -1;47763 -1;47797 -1;47843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15689 B17856.0;38040 B17856.57;40538 B17856.58;44410 B17856.59;46015 B17856.60;44453 B178\
      56.17;46032 B17856.18;46101 B17856.19;47291 B17856.20;40707 B17856.41;43245 B17856.42;46\
      704 B17856.43;47485 B17856.73;46709 B17856.21;47493 B17856.22;47529 B17856.23;47702 B178\
      56.24;40707 B17856.53;43245 B17856.54;46704 B17856.55;47485 B17856.74;46709 B17856.25;47\
      493 B17856.26;47529 B17856.65;47702 B17856.28;43392 B17856.45;43593 B17856.46;47610 B178\
      56.47;47762 B17856.48;47611 B17856.29;47763 B17856.30;47797 B17856.31;47843 B17856.32"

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
  DegreeReuse.fromVerified 4 ⟨8159, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15694 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-898743) 67108864, degreeTerms% "15694 1;15698 \
    -1;30747 -1;34592 -2;36758 -1;37803 -2;42775 -4;43487 -2;43050 -1;47044 -2;47226 -1;40544 -1;4\
    6039 -2;47292 -1;43242 -2;47489 -4;47706 -2;43591 -1;47759 -2;47844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15698 B17856.0;30747 B17856.61;34592 B17856.62;34592 B17856.2;36758 B17856.4;37803 B17856\
      .34;42775 B17856.36;42775 B17856.6;43487 B17856.8;37803 B17856.50;42775 B17856.52;42775 \
      B17856.10;43487 B17856.12;43050 B17856.38;47044 B17856.40;47044 B17856.14;47226 B17856.1\
      6;40544 B17856.58;46039 B17856.60;46039 B17856.18;47292 B17856.72;43242 B17856.42;47489 \
      B17856.44;47489 B17856.22;47706 B17856.24;43242 B17856.54;47489 B17856.56;47489 B17856.2\
      6;47706 B17856.28;43591 B17856.46;47759 B17856.48;47759 B17856.30;47844 B17856.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15694 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-389171) 33554432, degreeTerms% "15694 1;15697 \
    -1;31245 -1;34592 -1;34634 -1;36758 -1;40172 -2;42775 -2;42819 -2;43487 -2;46298 -1;47044 -1;4\
    7097 -1;47226 -1;44471 -1;46039 -1;46139 -1;47292 -1;46702 -2;47489 -2;47548 -2;47706 -2;4760\
    7 -1;47759 -1;47798 -1;47844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15697 B17856.69;31245 B17856.63;34592 B17856.62;34634 B17856.3;36758 B17856.4;40172 B17856.35;\
    42775 B17856.36;42819 B17856.7;43487 B17856.8;40172 B17856.51;42775 B17856.52;42819 B17856.64;\
    43487 B17856.12;46298 B17856.39;47044 B17856.40;47097 B17856.15;47226 B17856.16;44471 B17856.5\
    9;46039 B17856.60;46139 B17856.19;47292 B17856.72;46702 B17856.43;47489 B17856.44;47548 B17856\
    .23;47706 B17856.24;46702 B17856.55;47489 B17856.56;47548 B17856.65;47706 B17856.28;47607 B178\
    56.66;47759 B17856.48;47798 B17856.31;47844 B17856.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-389171) 33554432, degreeTerms% "15694 1;15697 \
    -1;31245 -1;34592 -1;34634 -1;36758 -1;40172 -2;42775 -2;42819 -2;43487 -2;46298 -1;47044 -1;4\
    7097 -1;47226 -1;44471 -1;46039 -1;46139 -1;47292 -1;46702 -2;47489 -2;47548 -2;47706 -2;4760\
    7 -1;47759 -1;47798 -1;47844 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15694 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-281453) 16777216, degreeTerms% "15694 1;15696 \
    -1;36930 -1;37803 -1;40172 -2;42775 -2;42819 -1;43487 -1;40584 -1;43050 -1;46298 -2;47044 -2;4\
    7097 -1;47226 -1;40703 -1;43242 -1;46702 -2;47489 -2;47548 -1;47706 -1;43387 -1;43591 -1;4760\
    7 -2;47759 -2;47798 -1;47844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15696 B17856.68;36930 B17856.33;37803 B17856.34;40172 B17856.35;42775 B17856.36;40172 B17\
      856.5;42775 B17856.6;42819 B17856.7;43487 B17856.8;40584 B17856.37;43050 B17856.38;4629\
      8 B17856.39;47044 B17856.40;46298 B17856.13;47044 B17856.14;47097 B17856.15;47226 B17856\
      .16;40703 B17856.41;43242 B17856.42;46702 B17856.43;47489 B17856.44;46702 B17856.21;4748\
      9 B17856.22;47548 B17856.23;47706 B17856.24;43387 B17856.45;43591 B17856.46;47607 B17856\
      .66;47759 B17856.48;47607 B17856.67;47759 B17856.30;47798 B17856.31;47844 B17856.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17936


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15694 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-281453) 16777216, degreeTerms% "15694 1;15696 -\
    1;36930 -1;37803 -1;40172 -2;42775 -2;42819 -1;43487 -1;40584 -1;43050 -1;46298 -2;47044 -2;47\
    097 -1;47226 -1;40703 -1;43242 -1;46702 -2;47489 -2;47548 -1;47706 -1;43387 -1;43591 -1;47607 \
    -2;47759 -2;47798 -1;47844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15696 B17856.68;36930 B17856.33;37803 B17856.34;40172 B17856.35;42775 B17856.36;40172 B17\
      856.5;42775 B17856.6;42819 B17856.7;43487 B17856.8;40584 B17856.37;43050 B17856.38;4629\
      8 B17856.39;47044 B17856.40;46298 B17856.13;47044 B17856.14;47097 B17856.15;47226 B17856\
      .16;40703 B17856.41;43242 B17856.42;46702 B17856.43;47489 B17856.44;46702 B17856.21;4748\
      9 B17856.22;47548 B17856.23;47706 B17856.24;43387 B17856.45;43591 B17856.46;47607 B17856\
      .66;47759 B17856.48;47607 B17856.67;47759 B17856.30;47798 B17856.31;47844 B17856.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15694 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1046963) 67108864, degreeTerms% "15694 1;15695 \
    -1;38059 -1;40544 -1;44471 -2;46039 -2;46139 -1;47292 -1;40703 -2;43242 -2;46702 -4;47489 -4;4\
    7548 -2;47706 -2;43387 -1;43591 -1;47607 -2;47759 -2;47798 -1;47844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15695 B17856.0;38059 B17856.57;40544 B17856.58;44471 B17856.59;46039 B17856.60;44471 B178\
      56.17;46039 B17856.18;46139 B17856.19;47292 B17856.72;40703 B17856.41;43242 B17856.42;46\
      702 B17856.43;47489 B17856.44;46702 B17856.21;47489 B17856.22;47548 B17856.23;47706 B178\
      56.24;40703 B17856.53;43242 B17856.54;46702 B17856.55;47489 B17856.56;46702 B17856.25;47\
      489 B17856.26;47548 B17856.65;47706 B17856.28;43387 B17856.45;43591 B17856.46;47607 B178\
      56.66;47759 B17856.48;47607 B17856.67;47759 B17856.30;47798 B17856.31;47844 B17856.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15699 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4524761) 67108864, degreeTerms% "15699 1;15703 \
    -1;31246 -1;34635 -1;34643 -1;36759 -1;40276 -2;42825 -2;42832 -2;43489 -2;46332 -1;47101 -1;4\
    7110 -1;47228 -1;44527 -1;46140 -1;46161 -1;47294 -1;46983 -2;47552 -2;47560 -2;47708 -2;4773\
    8 -1;47799 -1;47806 -1;47845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15703 B17856.98;31246 B17856.99;34635 B17856.100;34643 B17856.101;36759 B17856.102;40276 B1785\
    6.103;42825 B17856.104;42832 B17856.105;43489 B17856.106;40276 B17856.107;42825 B17856.108;428\
    32 B17856.109;43489 B17856.110;46332 B17856.111;47101 B17856.112;47110 B17856.113;47228 B17856\
    .114;44527 B17856.115;46140 B17856.116;46161 B17856.117;47294 B17856.118;46983 B17856.119;4755\
    2 B17856.120;47560 B17856.121;47708 B17856.122;46983 B17856.123;47552 B17856.124;47560 B17856.\
    125;47708 B17856.126;47738 B17856.127;47799 B17856.128;47806 B17856.129;47845 B17856.130"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4524761) 67108864, degreeTerms% "15699 1;15703 \
    -1;31246 -1;34635 -1;34643 -1;36759 -1;40276 -2;42825 -2;42832 -2;43489 -2;46332 -1;47101 -1;4\
    7110 -1;47228 -1;44527 -1;46140 -1;46161 -1;47294 -1;46983 -2;47552 -2;47560 -2;47708 -2;4773\
    8 -1;47799 -1;47806 -1;47845 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15699 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4440011) 67108864, degreeTerms% "15699 1;15702 \
    -1;31277 -1;34643 -2;36759 -1;40332 -2;42832 -4;43489 -2;46351 -1;47110 -2;47228 -1;44564 -1;4\
    6161 -2;47294 -1;47044 -2;47560 -4;47708 -2;47759 -1;47806 -2;47845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15702 B17856.131;31277 B17856.132;34643 B17856.101;34643 B17856.133;36759 B17856.102;40332 B17\
    856.134;42832 B17856.105;42832 B17856.135;43489 B17856.106;40332 B17856.136;42832 B17856.109;4\
    2832 B17856.137;43489 B17856.110;46351 B17856.138;47110 B17856.113;47110 B17856.139;47228 B178\
    56.114;44564 B17856.140;46161 B17856.117;46161 B17856.141;47294 B17856.118;47044 B17856.142;47\
    560 B17856.121;47560 B17856.143;47708 B17856.122;47044 B17856.144;47560 B17856.125;47560 B1785\
    6.145;47708 B17856.126;47759 B17856.146;47806 B17856.129;47806 B17856.147;47845 B17856.130"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15699 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1145009) 33554432, degreeTerms% "15699 1;15701 \
    -1;37998 -1;40276 -2;42825 -1;40332 -1;42832 -2;43489 -1;44592 -1;46332 -2;47101 -1;46351 -1;4\
    7110 -2;47228 -1;44711 -1;46983 -2;47552 -1;47044 -1;47560 -2;47708 -1;47192 -1;47738 -2;4779\
    9 -1;47759 -1;47806 -2;47845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15701 B17856.148;37998 B17856.149;40276 B17856.103;40276 B17856.150;42825 B17856.104;40332 B17\
    856.134;42832 B17856.105;42832 B17856.135;43489 B17856.106;44592 B17856.151;46332 B17856.111;4\
    6332 B17856.152;47101 B17856.112;46351 B17856.138;47110 B17856.113;47110 B17856.139;47228 B178\
    56.114;44711 B17856.153;46983 B17856.119;46983 B17856.154;47552 B17856.120;47044 B17856.142;47\
    560 B17856.121;47560 B17856.143;47708 B17856.122;47192 B17856.155;47738 B17856.127;47738 B1785\
    6.156;47799 B17856.128;47759 B17856.146;47806 B17856.129;47806 B17856.147;47845 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1145009) 33554432, degreeTerms% "15699 1;15701 \
    -1;37998 -1;40276 -2;42825 -1;40332 -1;42832 -2;43489 -1;44592 -1;46332 -2;47101 -1;46351 -1;4\
    7110 -2;47228 -1;44711 -1;46983 -2;47552 -1;47044 -1;47560 -2;47708 -1;47192 -1;47738 -2;4779\
    9 -1;47759 -1;47806 -2;47845 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15699 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2027531) 33554432, degreeTerms% "15699 1;15700 \
    -1;43692 -1;44527 -2;46140 -1;44564 -1;46161 -2;47294 -1;44711 -2;46983 -4;47552 -2;47044 -2;4\
    7560 -4;47708 -2;47192 -1;47738 -2;47799 -1;47759 -1;47806 -2;47845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15700 B17856.131;43692 B17856.157;44527 B17856.115;44527 B17856.158;46140 B17856.116;44564 B17\
    856.140;46161 B17856.117;46161 B17856.141;47294 B17856.118;44711 B17856.153;46983 B17856.119;4\
    6983 B17856.154;47552 B17856.120;47044 B17856.142;47560 B17856.121;47560 B17856.143;47708 B178\
    56.122;44711 B17856.159;46983 B17856.123;46983 B17856.160;47552 B17856.124;47044 B17856.144;47\
    560 B17856.125;47560 B17856.145;47708 B17856.126;47192 B17856.155;47738 B17856.127;47738 B1785\
    6.156;47799 B17856.128;47759 B17856.146;47806 B17856.129;47806 B17856.147;47845 B17856.130"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15704 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3119531) 67108864, degreeTerms% "15704 1;15708 \
    -1;31247 -1;34636 -2;36760 -1;40277 -2;42826 -4;43490 -2;46333 -1;47102 -2;47229 -1;44528 -1;4\
    6142 -2;47295 -1;46984 -2;47553 -4;47709 -2;47739 -1;47800 -2;47846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15708 B17856.131;31247 B17856.99;34636 B17856.100;34636 B17856.101;36760 B17856.102;40277 B178\
    56.103;42826 B17856.104;42826 B17856.105;43490 B17856.106;40277 B17856.107;42826 B17856.108;42\
    826 B17856.109;43490 B17856.110;46333 B17856.111;47102 B17856.112;47102 B17856.113;47229 B1785\
    6.114;44528 B17856.115;46142 B17856.116;46142 B17856.117;47295 B17856.118;46984 B17856.119;475\
    53 B17856.120;47553 B17856.121;47709 B17856.122;46984 B17856.123;47553 B17856.124;47553 B17856\
    .125;47709 B17856.126;47739 B17856.127;47800 B17856.128;47800 B17856.129;47846 B17856.130"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15704 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-370235) 16777216, degreeTerms% "15704 1;15707 -\
    1;31251 -1;34636 -1;34647 -1;36760 -1;40285 -2;42826 -2;42837 -2;43490 -2;46337 -1;47102 -1;47\
    114 -1;47229 -1;44534 -1;46142 -1;46164 -1;47295 -1;46994 -2;47553 -2;47565 -2;47709 -2;47743 \
    -1;47800 -1;47810 -1;47846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15707 B17856.161;31251 B17856.162;34636 B17856.100;34647 B17856.133;36760 B17856.102;40285 B17\
    856.150;42826 B17856.104;42837 B17856.135;43490 B17856.106;40285 B17856.163;42826 B17856.108;4\
    2837 B17856.137;43490 B17856.110;46337 B17856.152;47102 B17856.112;47114 B17856.139;47229 B178\
    56.114;44534 B17856.158;46142 B17856.116;46164 B17856.141;47295 B17856.118;46994 B17856.154;47\
    553 B17856.120;47565 B17856.143;47709 B17856.122;46994 B17856.160;47553 B17856.124;47565 B1785\
    6.145;47709 B17856.126;47743 B17856.156;47800 B17856.128;47810 B17856.147;47846 B17856.130"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-370235) 16777216, degreeTerms% "15704 1;15707 \
    -1;31251 -1;34636 -1;34647 -1;36760 -1;40285 -2;42826 -2;42837 -2;43490 -2;46337 -1;47102 -1;4\
    7114 -1;47229 -1;44534 -1;46142 -1;46164 -1;47295 -1;46994 -2;47553 -2;47565 -2;47709 -2;4774\
    3 -1;47800 -1;47810 -1;47846 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15704 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-911679) 33554432, degreeTerms% "15704 1;15706 \
    -1;37999 -1;40277 -1;40285 -2;42826 -2;42837 -1;43490 -1;44593 -1;46333 -1;46337 -2;47102 -2;4\
    7114 -1;47229 -1;44712 -1;46984 -1;46994 -2;47553 -2;47565 -1;47709 -1;47193 -1;47739 -1;4774\
    3 -2;47800 -2;47810 -1;47846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15706 B17856.148;37999 B17856.149;40277 B17856.103;40285 B17856.150;42826 B17856.104;40285 B17\
    856.134;42826 B17856.105;42837 B17856.135;43490 B17856.106;44593 B17856.151;46333 B17856.111;4\
    6337 B17856.152;47102 B17856.112;46337 B17856.138;47102 B17856.113;47114 B17856.139;47229 B178\
    56.114;44712 B17856.153;46984 B17856.119;46994 B17856.154;47553 B17856.120;46994 B17856.142;47\
    553 B17856.121;47565 B17856.143;47709 B17856.122;47193 B17856.155;47739 B17856.127;47743 B1785\
    6.156;47800 B17856.128;47743 B17856.146;47800 B17856.129;47810 B17856.147;47846 B17856.130"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-911679) 33554432, degreeTerms% "15704 1;15706 \
    -1;37999 -1;40277 -1;40285 -2;42826 -2;42837 -1;43490 -1;44593 -1;46333 -1;46337 -2;47102 -2;4\
    7114 -1;47229 -1;44712 -1;46984 -1;46994 -2;47553 -2;47565 -1;47709 -1;47193 -1;47739 -1;4774\
    3 -2;47800 -2;47810 -1;47846 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15704 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-759237) 33554432, degreeTerms% "15704 1;15705 \
    -1;43693 -1;44528 -1;44534 -2;46142 -2;46164 -1;47295 -1;44712 -2;46984 -2;46994 -4;47553 -4;4\
    7565 -2;47709 -2;47193 -1;47739 -1;47743 -2;47800 -2;47810 -1;47846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15705 B17856.131;43693 B17856.157;44528 B17856.115;44534 B17856.158;46142 B17856.116;44534 B17\
    856.140;46142 B17856.117;46164 B17856.141;47295 B17856.118;44712 B17856.153;46984 B17856.119;4\
    6994 B17856.154;47553 B17856.120;46994 B17856.142;47553 B17856.121;47565 B17856.143;47709 B178\
    56.122;44712 B17856.159;46984 B17856.123;46994 B17856.160;47553 B17856.124;46994 B17856.144;47\
    553 B17856.125;47565 B17856.145;47709 B17856.126;47193 B17856.155;47739 B17856.127;47743 B1785\
    6.156;47800 B17856.128;47743 B17856.146;47800 B17856.129;47810 B17856.147;47846 B17856.130"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15709 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2569255) 67108864, degreeTerms% "15709 1;1\
    5715 -1;31248 -1;34637 -1;34644 -1;36761 -1;40266 -1;42826 -1;42833 -1;43491 -1;40278 -1;4\
    2827 -1;42834 -1;43492 -1;46334 -1;47103 -1;47111 -1;47230 -1;44529 -1;46143 -1;46162 -1;4\
    7296 -1;46962 -1;47553 -1;47561 -1;47710 -1;46985 -1;47555 -1;47564 -1;47711 -1;47741 -1;4\
    7801 -1;47808 -1;47847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15715 B17856.131;31248 B17856.99;34637 B17856.100;34644 B17856.101;36761 B17856.102;40266 B178\
    56.103;42826 B17856.164;42833 B17856.105;43491 B17856.106;40278 B17856.107;42827 B17856.108;42\
    834 B17856.109;43492 B17856.110;46334 B17856.111;47103 B17856.112;47111 B17856.113;47230 B1785\
    6.114;44529 B17856.115;46143 B17856.116;46162 B17856.117;47296 B17856.165;46962 B17856.119;475\
    53 B17856.166;47561 B17856.121;47710 B17856.122;46985 B17856.123;47555 B17856.124;47564 B17856\
    .125;47711 B17856.167;47741 B17856.127;47801 B17856.128;47808 B17856.129;47847 B17856.130"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15709 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3928915) 67108864, degreeTerms% "15709 1;1\
    5714 -1;31252 -1;34637 -1;34651 -1;36761 -1;40281 -1;42826 -1;42842 -1;43491 -1;40286 -1;4\
    2827 -1;42843 -1;43492 -1;46338 -1;47103 -1;47118 -1;47230 -1;44535 -1;46143 -1;46169 -1;4\
    7296 -1;46987 -1;47553 -1;47570 -1;47710 -1;46995 -1;47555 -1;47572 -1;47711 -1;47744 -1;4\
    7801 -1;47814 -1;47847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15714 B17856.131;31252 B17856.162;34637 B17856.100;34651 B17856.133;36761 B17856.102;40281 B17\
    856.150;42826 B17856.164;42842 B17856.135;43491 B17856.106;40286 B17856.163;42827 B17856.108;4\
    2843 B17856.137;43492 B17856.110;46338 B17856.152;47103 B17856.112;47118 B17856.139;47230 B178\
    56.114;44535 B17856.158;46143 B17856.116;46169 B17856.141;47296 B17856.165;46987 B17856.154;47\
    553 B17856.166;47570 B17856.143;47710 B17856.122;46995 B17856.160;47555 B17856.124;47572 B1785\
    6.145;47711 B17856.167;47744 B17856.156;47801 B17856.128;47814 B17856.147;47847 B17856.130"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17952


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15709 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-282877) 8388608, degreeTerms% "15709 1;1571\
    3 -1;31278 -1;34644 -1;34651 -1;36761 -1;40318 -1;42833 -1;42842 -1;43491 -1;40333 -1;4283\
    4 -1;42843 -1;43492 -1;46352 -1;47111 -1;47118 -1;47230 -1;44565 -1;46162 -1;46169 -1;4729\
    6 -1;47021 -1;47561 -1;47570 -1;47710 -1;47045 -1;47564 -1;47572 -1;47711 -1;47760 -1;4780\
    8 -1;47814 -1;47847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15713 B17856.131;31278 B17856.132;34644 B17856.101;34651 B17856.133;36761 B17856.102;40318 B17\
    856.134;42833 B17856.105;42842 B17856.135;43491 B17856.106;40333 B17856.136;42834 B17856.109;4\
    2843 B17856.137;43492 B17856.110;46352 B17856.138;47111 B17856.113;47118 B17856.139;47230 B178\
    56.114;44565 B17856.140;46162 B17856.117;46169 B17856.141;47296 B17856.165;47021 B17856.142;47\
    561 B17856.121;47570 B17856.143;47710 B17856.122;47045 B17856.144;47564 B17856.125;47572 B1785\
    6.145;47711 B17856.167;47760 B17856.146;47808 B17856.129;47814 B17856.147;47847 B17856.130"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15709 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1942845) 33554432, degreeTerms% "15709 1;15\
    712 -1;37983 -1;40266 -1;40281 -1;42826 -1;40318 -1;42833 -1;42842 -1;43491 -1;44584 -1;46\
    334 -1;46338 -1;47103 -1;46352 -1;47111 -1;47118 -1;47230 -1;44686 -1;46962 -1;46987 -1;47\
    553 -1;47021 -1;47561 -1;47570 -1;47710 -1;47178 -1;47741 -1;47744 -1;47801 -1;47760 -1;47\
    808 -1;47814 -1;47847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15712 B17856.131;37983 B17856.149;40266 B17856.103;40281 B17856.150;42826 B17856.164;40318 B17\
    856.134;42833 B17856.105;42842 B17856.135;43491 B17856.106;44584 B17856.151;46334 B17856.111;4\
    6338 B17856.152;47103 B17856.112;46352 B17856.138;47111 B17856.113;47118 B17856.139;47230 B178\
    56.114;44686 B17856.153;46962 B17856.119;46987 B17856.154;47553 B17856.166;47021 B17856.142;47\
    561 B17856.121;47570 B17856.143;47710 B17856.122;47178 B17856.155;47741 B17856.127;47744 B1785\
    6.156;47801 B17856.128;47760 B17856.146;47808 B17856.129;47814 B17856.147;47847 B17856.130"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15709 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2488093) 67108864, degreeTerms% "15709 1;15\
    711 -1;38000 -1;40278 -1;40286 -1;42827 -1;40333 -1;42834 -1;42843 -1;43492 -1;44584 -1;46\
    334 -1;46338 -1;47103 -1;46352 -1;47111 -1;47118 -1;47230 -1;44713 -1;46985 -1;46995 -1;47\
    555 -1;47045 -1;47564 -1;47572 -1;47711 -1;47178 -1;47741 -1;47744 -1;47801 -1;47760 -1;47\
    808 -1;47814 -1;47847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15711 B17856.131;38000 B17856.168;40278 B17856.107;40286 B17856.163;42827 B17856.108;40333 B17\
    856.136;42834 B17856.109;42843 B17856.137;43492 B17856.110;44584 B17856.151;46334 B17856.111;4\
    6338 B17856.152;47103 B17856.112;46352 B17856.138;47111 B17856.113;47118 B17856.139;47230 B178\
    56.114;44713 B17856.159;46985 B17856.123;46995 B17856.160;47555 B17856.124;47045 B17856.144;47\
    564 B17856.125;47572 B17856.145;47711 B17856.167;47178 B17856.155;47741 B17856.127;47744 B1785\
    6.156;47801 B17856.128;47760 B17856.146;47808 B17856.129;47814 B17856.147;47847 B17856.130"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15709 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3008241) 67108864, degreeTerms% "15709 1;15\
    710 -1;43694 -1;44529 -1;44535 -1;46143 -1;44565 -1;46162 -1;46169 -1;47296 -1;44686 -1;46\
    962 -1;46987 -1;47553 -1;47021 -1;47561 -1;47570 -1;47710 -1;44713 -1;46985 -1;46995 -1;47\
    555 -1;47045 -1;47564 -1;47572 -1;47711 -1;47178 -1;47741 -1;47744 -1;47801 -1;47760 -1;47\
    808 -1;47814 -1;47847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15710 B17856.131;43694 B17856.157;44529 B17856.115;44535 B17856.158;46143 B17856.116;44565 B17\
    856.140;46162 B17856.117;46169 B17856.141;47296 B17856.165;44686 B17856.153;46962 B17856.119;4\
    6987 B17856.154;47553 B17856.166;47021 B17856.142;47561 B17856.121;47570 B17856.143;47710 B178\
    56.122;44713 B17856.159;46985 B17856.123;46995 B17856.160;47555 B17856.124;47045 B17856.144;47\
    564 B17856.125;47572 B17856.145;47711 B17856.167;47178 B17856.155;47741 B17856.127;47744 B1785\
    6.156;47801 B17856.128;47760 B17856.146;47808 B17856.129;47814 B17856.147;47847 B17856.130"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15716 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1478321) 67108864, degreeTerms% "15716 1;15721 \
    -1;31249 -1;34638 -1;34645 -1;36762 -1;40279 -2;42828 -2;42836 -2;43493 -2;46336 -1;47105 -1;4\
    7113 -1;47231 -1;44519 -1;46141 -1;46150 -1;47296 -1;46973 -2;47554 -2;47563 -2;47711 -2;4774\
    2 -1;47802 -1;47809 -1;47848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15721 B17856.131;31249 B17856.99;34638 B17856.100;34645 B17856.101;36762 B17856.102;40279 B178\
    56.103;42828 B17856.164;42836 B17856.105;43493 B17856.106;40279 B17856.107;42828 B17856.169;42\
    836 B17856.109;43493 B17856.110;46336 B17856.111;47105 B17856.112;47113 B17856.113;47231 B1785\
    6.114;44519 B17856.115;46141 B17856.116;46150 B17856.117;47296 B17856.118;46973 B17856.119;475\
    54 B17856.166;47563 B17856.121;47711 B17856.122;46973 B17856.123;47554 B17856.170;47563 B17856\
    .125;47711 B17856.126;47742 B17856.127;47802 B17856.128;47809 B17856.129;47848 B17856.130"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15716 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-322347) 16777216, degreeTerms% "15716 1;15720 -\
    1;31253 -1;34638 -1;34652 -1;36762 -1;40287 -2;42828 -2;42844 -2;43493 -2;46339 -1;47105 -1;47\
    119 -1;47231 -1;44531 -1;46141 -1;46167 -1;47296 -1;46991 -2;47554 -2;47571 -2;47711 -2;47745 \
    -1;47802 -1;47815 -1;47848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15720 B17856.131;31253 B17856.162;34638 B17856.100;34652 B17856.133;36762 B17856.102;40287 B17\
    856.150;42828 B17856.164;42844 B17856.135;43493 B17856.106;40287 B17856.163;42828 B17856.169;4\
    2844 B17856.137;43493 B17856.110;46339 B17856.152;47105 B17856.112;47119 B17856.139;47231 B178\
    56.114;44531 B17856.158;46141 B17856.116;46167 B17856.141;47296 B17856.118;46991 B17856.154;47\
    554 B17856.166;47571 B17856.143;47711 B17856.122;46991 B17856.160;47554 B17856.170;47571 B1785\
    6.145;47711 B17856.126;47745 B17856.156;47802 B17856.128;47815 B17856.147;47848 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15716 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2148091) 67108864, degreeTerms% "15716 1;15719 \
    -1;31279 -1;34645 -1;34652 -1;36762 -1;40334 -2;42836 -2;42844 -2;43493 -2;46353 -1;47113 -1;4\
    7119 -1;47231 -1;44556 -1;46150 -1;46167 -1;47296 -1;47038 -2;47563 -2;47571 -2;47711 -2;4776\
    1 -1;47809 -1;47815 -1;47848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15719 B17856.131;31279 B17856.132;34645 B17856.101;34652 B17856.133;36762 B17856.102;40334 B17\
    856.134;42836 B17856.105;42844 B17856.135;43493 B17856.106;40334 B17856.136;42836 B17856.109;4\
    2844 B17856.137;43493 B17856.110;46353 B17856.138;47113 B17856.113;47119 B17856.139;47231 B178\
    56.114;44556 B17856.140;46150 B17856.117;46167 B17856.141;47296 B17856.118;47038 B17856.142;47\
    563 B17856.121;47571 B17856.143;47711 B17856.122;47038 B17856.144;47563 B17856.125;47571 B1785\
    6.145;47711 B17856.126;47761 B17856.146;47809 B17856.129;47815 B17856.147;47848 B17856.130"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15716 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-878979) 33554432, degreeTerms% "15716 1;15718 -\
    1;38001 -1;40279 -1;40287 -1;42828 -1;40334 -1;42836 -1;42844 -1;43493 -1;44594 -1;46336 -1;46\
    339 -1;47105 -1;46353 -1;47113 -1;47119 -1;47231 -1;44704 -1;46973 -1;46991 -1;47554 -1;47038 \
    -1;47563 -1;47571 -1;47711 -1;47188 -1;47742 -1;47745 -1;47802 -1;47761 -1;47809 -1;47815 -1;4\
    7848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15718 B17856.148;38001 B17856.149;40279 B17856.103;40287 B17856.150;42828 B17856.164;40334 B17\
    856.134;42836 B17856.105;42844 B17856.135;43493 B17856.106;44594 B17856.151;46336 B17856.111;4\
    6339 B17856.152;47105 B17856.112;46353 B17856.138;47113 B17856.113;47119 B17856.139;47231 B178\
    56.114;44704 B17856.153;46973 B17856.119;46991 B17856.154;47554 B17856.166;47038 B17856.142;47\
    563 B17856.121;47571 B17856.143;47711 B17856.122;47188 B17856.155;47742 B17856.127;47745 B1785\
    6.156;47802 B17856.128;47761 B17856.146;47809 B17856.129;47815 B17856.147;47848 B17856.130"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-878979) 33554432, degreeTerms% "15716 1;15718 -\
    1;38001 -1;40279 -1;40287 -1;42828 -1;40334 -1;42836 -1;42844 -1;43493 -1;44594 -1;46336 -1;46\
    339 -1;47105 -1;46353 -1;47113 -1;47119 -1;47231 -1;44704 -1;46973 -1;46991 -1;47554 -1;47038 \
    -1;47563 -1;47571 -1;47711 -1;47188 -1;47742 -1;47745 -1;47802 -1;47761 -1;47809 -1;47815 -1;4\
    7848 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15716 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1472887) 67108864, degreeTerms% "15716 1;15717 \
    -1;43683 -1;44519 -1;44531 -1;46141 -1;44556 -1;46150 -1;46167 -1;47296 -1;44704 -2;46973 -2;4\
    6991 -2;47554 -2;47038 -2;47563 -2;47571 -2;47711 -2;47188 -1;47742 -1;47745 -1;47802 -1;4776\
    1 -1;47809 -1;47815 -1;47848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15717 B17856.131;43683 B17856.157;44519 B17856.115;44531 B17856.158;46141 B17856.116;44556 B17\
    856.140;46150 B17856.117;46167 B17856.141;47296 B17856.118;44704 B17856.153;46973 B17856.119;4\
    6991 B17856.154;47554 B17856.166;47038 B17856.142;47563 B17856.121;47571 B17856.143;47711 B178\
    56.122;44704 B17856.159;46973 B17856.123;46991 B17856.160;47554 B17856.170;47038 B17856.144;47\
    563 B17856.125;47571 B17856.145;47711 B17856.126;47188 B17856.155;47742 B17856.127;47745 B1785\
    6.156;47802 B17856.128;47761 B17856.146;47809 B17856.129;47815 B17856.147;47848 B17856.130"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15722 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-190915) 8388608, degreeTerms% "15722 1;15727 -\
    1;31254 -1;34640 -1;34648 -1;36763 -1;40282 -1;42829 -1;42838 -1;43494 -1;40288 -1;42830 -1;42\
    839 -1;43495 -1;46340 -1;47106 -1;47115 -1;47232 -1;44536 -1;46147 -1;46165 -1;47297 -1;46988 \
    -1;47556 -1;47566 -1;47712 -1;46996 -1;47558 -1;47569 -1;47713 -1;47746 -1;47803 -1;47812 -1;4\
    7850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15727 B17856.98;31254 B17856.99;34640 B17856.100;34648 B17856.101;36763 B17856.102;40282 B1785\
    6.103;42829 B17856.104;42838 B17856.105;43494 B17856.106;40288 B17856.107;42830 B17856.108;428\
    39 B17856.109;43495 B17856.110;46340 B17856.111;47106 B17856.112;47115 B17856.113;47232 B17856\
    .114;44536 B17856.115;46147 B17856.116;46165 B17856.117;47297 B17856.165;46988 B17856.119;4755\
    6 B17856.120;47566 B17856.121;47712 B17856.122;46996 B17856.123;47558 B17856.124;47569 B17856.\
    125;47713 B17856.167;47746 B17856.127;47803 B17856.128;47812 B17856.129;47850 B17856.130"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-190915) 8388608, degreeTerms% "15722 1;15727 -\
    1;31254 -1;34640 -1;34648 -1;36763 -1;40282 -1;42829 -1;42838 -1;43494 -1;40288 -1;42830 -1;42\
    839 -1;43495 -1;46340 -1;47106 -1;47115 -1;47232 -1;44536 -1;46147 -1;46165 -1;47297 -1;46988 \
    -1;47556 -1;47566 -1;47712 -1;46996 -1;47558 -1;47569 -1;47713 -1;47746 -1;47803 -1;47812 -1;4\
    7850 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15722 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1536645) 67108864, degreeTerms% "15722 1;1\
    5726 -1;31261 -1;34648 -2;36763 -1;40273 -1;42838 -2;43494 -1;40296 -1;42839 -2;43495 -1;4\
    6342 -1;47115 -2;47232 -1;44543 -1;46165 -2;47297 -1;46970 -1;47566 -2;47712 -1;47004 -1;4\
    7569 -2;47713 -1;47750 -1;47812 -2;47850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15726 B17856.131;31261 B17856.132;34648 B17856.101;34648 B17856.133;36763 B17856.102;40273 B17\
    856.134;42838 B17856.105;42838 B17856.135;43494 B17856.106;40296 B17856.136;42839 B17856.109;4\
    2839 B17856.137;43495 B17856.110;46342 B17856.171;47115 B17856.113;47115 B17856.139;47232 B178\
    56.114;44543 B17856.140;46165 B17856.117;46165 B17856.141;47297 B17856.165;46970 B17856.142;47\
    566 B17856.121;47566 B17856.143;47712 B17856.122;47004 B17856.144;47569 B17856.125;47569 B1785\
    6.145;47713 B17856.167;47750 B17856.172;47812 B17856.129;47812 B17856.147;47850 B17856.130"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15722 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1395081) 67108864, degreeTerms% "15722 1;1\
    5725 -1;37986 -1;40282 -2;42829 -1;40273 -1;42838 -2;43494 -1;44586 -1;46340 -2;47106 -1;4\
    6342 -1;47115 -2;47232 -1;44688 -1;46988 -2;47556 -1;46970 -1;47566 -2;47712 -1;47179 -1;4\
    7746 -2;47803 -1;47750 -1;47812 -2;47850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15725 B17856.131;37986 B17856.173;40282 B17856.103;40282 B17856.150;42829 B17856.104;40273 B17\
    856.134;42838 B17856.105;42838 B17856.135;43494 B17856.106;44586 B17856.174;46340 B17856.111;4\
    6340 B17856.152;47106 B17856.112;46342 B17856.171;47115 B17856.113;47115 B17856.139;47232 B178\
    56.114;44688 B17856.175;46988 B17856.119;46988 B17856.154;47556 B17856.120;46970 B17856.142;47\
    566 B17856.121;47566 B17856.143;47712 B17856.122;47179 B17856.176;47746 B17856.127;47746 B1785\
    6.156;47803 B17856.128;47750 B17856.172;47812 B17856.129;47812 B17856.147;47850 B17856.130"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15722 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1308345) 67108864, degreeTerms% "15722 1;1\
    5724 -1;38002 -1;40288 -2;42830 -1;40296 -1;42839 -2;43495 -1;44586 -1;46340 -2;47106 -1;4\
    6342 -1;47115 -2;47232 -1;44714 -1;46996 -2;47558 -1;47004 -1;47569 -2;47713 -1;47179 -1;4\
    7746 -2;47803 -1;47750 -1;47812 -2;47850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15724 B17856.131;38002 B17856.168;40288 B17856.107;40288 B17856.163;42830 B17856.108;40296 B17\
    856.136;42839 B17856.109;42839 B17856.137;43495 B17856.110;44586 B17856.174;46340 B17856.111;4\
    6340 B17856.152;47106 B17856.112;46342 B17856.171;47115 B17856.113;47115 B17856.139;47232 B178\
    56.114;44714 B17856.159;46996 B17856.123;46996 B17856.160;47558 B17856.124;47004 B17856.144;47\
    569 B17856.125;47569 B17856.145;47713 B17856.167;47179 B17856.176;47746 B17856.127;47746 B1785\
    6.156;47803 B17856.128;47750 B17856.172;47812 B17856.129;47812 B17856.147;47850 B17856.130"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15722 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1665019) 67108864, degreeTerms% "15722 1;1\
    5723 -1;43695 -1;44536 -2;46147 -1;44543 -1;46165 -2;47297 -1;44688 -1;46988 -2;47556 -1;4\
    6970 -1;47566 -2;47712 -1;44714 -1;46996 -2;47558 -1;47004 -1;47569 -2;47713 -1;47179 -1;4\
    7746 -2;47803 -1;47750 -1;47812 -2;47850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15723 B17856.131;43695 B17856.157;44536 B17856.115;44536 B17856.158;46147 B17856.116;44543 B17\
    856.140;46165 B17856.117;46165 B17856.141;47297 B17856.165;44688 B17856.175;46988 B17856.119;4\
    6988 B17856.154;47556 B17856.120;46970 B17856.142;47566 B17856.121;47566 B17856.143;47712 B178\
    56.122;44714 B17856.159;46996 B17856.123;46996 B17856.160;47558 B17856.124;47004 B17856.144;47\
    569 B17856.125;47569 B17856.145;47713 B17856.167;47179 B17856.176;47746 B17856.127;47746 B1785\
    6.156;47803 B17856.128;47750 B17856.172;47812 B17856.129;47812 B17856.147;47850 B17856.130"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17968


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15728 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1927157) 67108864, degreeTerms% "15728 1;15732 \
    -1;31255 -1;34641 -1;34649 -1;36764 -1;40289 -2;42831 -2;42841 -2;43496 -2;46341 -1;47107 -1;4\
    7117 -1;47233 -1;44532 -1;46145 -1;46154 -1;47297 -1;46992 -2;47557 -2;47568 -2;47713 -2;4774\
    7 -1;47804 -1;47813 -1;47851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15732 B17856.98;31255 B17856.99;34641 B17856.100;34649 B17856.101;36764 B17856.102;40289 B1785\
    6.103;42831 B17856.104;42841 B17856.105;43496 B17856.106;40289 B17856.107;42831 B17856.108;428\
    41 B17856.109;43496 B17856.110;46341 B17856.111;47107 B17856.112;47117 B17856.113;47233 B17856\
    .114;44532 B17856.115;46145 B17856.116;46154 B17856.177;47297 B17856.118;46992 B17856.119;4755\
    7 B17856.120;47568 B17856.121;47713 B17856.122;46992 B17856.123;47557 B17856.124;47568 B17856.\
    125;47713 B17856.126;47747 B17856.127;47804 B17856.128;47813 B17856.129;47851 B17856.130"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1927157) 67108864, degreeTerms% "15728 1;15732 \
    -1;31255 -1;34641 -1;34649 -1;36764 -1;40289 -2;42831 -2;42841 -2;43496 -2;46341 -1;47107 -1;4\
    7117 -1;47233 -1;44532 -1;46145 -1;46154 -1;47297 -1;46992 -2;47557 -2;47568 -2;47713 -2;4774\
    7 -1;47804 -1;47813 -1;47851 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15728 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1466371) 33554432, degreeTerms% "15728 1;15731 \
    -1;31268 -1;34649 -2;36764 -1;40304 -2;42841 -4;43496 -2;46349 -1;47117 -2;47233 -1;44524 -1;4\
    6154 -2;47297 -1;46981 -2;47568 -4;47713 -2;47758 -1;47813 -2;47851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15731 B17856.131;31268 B17856.132;34649 B17856.101;34649 B17856.133;36764 B17856.102;40304 B17\
    856.134;42841 B17856.105;42841 B17856.135;43496 B17856.106;40304 B17856.136;42841 B17856.109;4\
    2841 B17856.137;43496 B17856.110;46349 B17856.171;47117 B17856.113;47117 B17856.139;47233 B178\
    56.114;44524 B17856.140;46154 B17856.177;46154 B17856.178;47297 B17856.118;46981 B17856.142;47\
    568 B17856.121;47568 B17856.143;47713 B17856.122;46981 B17856.144;47568 B17856.125;47568 B1785\
    6.145;47713 B17856.126;47758 B17856.172;47813 B17856.129;47813 B17856.147;47851 B17856.130"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15728 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-223467) 8388608, degreeTerms% "15728 1;1573\
    0 -1;38003 -1;40289 -2;42831 -1;40304 -1;42841 -2;43496 -1;44595 -1;46341 -2;47107 -1;4634\
    9 -1;47117 -2;47233 -1;44706 -1;46992 -2;47557 -1;46981 -1;47568 -2;47713 -1;47189 -1;4774\
    7 -2;47804 -1;47758 -1;47813 -2;47851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15730 B17856.148;38003 B17856.149;40289 B17856.103;40289 B17856.150;42831 B17856.104;40304 B17\
    856.134;42841 B17856.105;42841 B17856.135;43496 B17856.106;44595 B17856.151;46341 B17856.111;4\
    6341 B17856.152;47107 B17856.112;46349 B17856.171;47117 B17856.113;47117 B17856.139;47233 B178\
    56.114;44706 B17856.175;46992 B17856.119;46992 B17856.154;47557 B17856.120;46981 B17856.142;47\
    568 B17856.121;47568 B17856.143;47713 B17856.122;47189 B17856.176;47747 B17856.127;47747 B1785\
    6.156;47804 B17856.128;47758 B17856.172;47813 B17856.129;47813 B17856.147;47851 B17856.130"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-223467) 8388608, degreeTerms% "15728 1;1573\
    0 -1;38003 -1;40289 -2;42831 -1;40304 -1;42841 -2;43496 -1;44595 -1;46341 -2;47107 -1;4634\
    9 -1;47117 -2;47233 -1;44706 -1;46992 -2;47557 -1;46981 -1;47568 -2;47713 -1;47189 -1;4774\
    7 -2;47804 -1;47758 -1;47813 -2;47851 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15728 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1781533) 67108864, degreeTerms% "15728 1;15729 \
    -1;43685 -1;44532 -2;46145 -1;44524 -1;46154 -2;47297 -1;44706 -2;46992 -4;47557 -2;46981 -2;4\
    7568 -4;47713 -2;47189 -1;47747 -2;47804 -1;47758 -1;47813 -2;47851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15729 B17856.131;43685 B17856.179;44532 B17856.115;44532 B17856.158;46145 B17856.116;44524 B17\
    856.140;46154 B17856.177;46154 B17856.178;47297 B17856.118;44706 B17856.175;46992 B17856.119;4\
    6992 B17856.154;47557 B17856.120;46981 B17856.142;47568 B17856.121;47568 B17856.143;47713 B178\
    56.122;44706 B17856.180;46992 B17856.123;46992 B17856.160;47557 B17856.124;46981 B17856.144;47\
    568 B17856.125;47568 B17856.145;47713 B17856.126;47189 B17856.176;47747 B17856.127;47747 B1785\
    6.156;47804 B17856.128;47758 B17856.172;47813 B17856.129;47813 B17856.147;47851 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15733 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-661893) 33554432, degreeTerms% "15733 1;15737 -\
    1;31256 -1;34642 -1;34653 -1;36765 -1;40283 -2;42830 -2;42845 -2;43497 -2;46342 -1;47108 -1;47\
    120 -1;47234 -1;44537 -1;46148 -1;46170 -1;47298 -1;46989 -2;47558 -2;47574 -2;47715 -2;47750 \
    -1;47805 -1;47818 -1;47852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15737 B17856.98;31256 B17856.99;34642 B17856.100;34653 B17856.101;36765 B17856.102;40283 B1785\
    6.103;42830 B17856.164;42845 B17856.105;43497 B17856.106;40283 B17856.107;42830 B17856.169;428\
    45 B17856.109;43497 B17856.110;46342 B17856.111;47108 B17856.112;47120 B17856.113;47234 B17856\
    .114;44537 B17856.115;46148 B17856.116;46170 B17856.117;47298 B17856.165;46989 B17856.119;4755\
    8 B17856.166;47574 B17856.121;47715 B17856.122;46989 B17856.123;47558 B17856.170;47574 B17856.\
    125;47715 B17856.126;47750 B17856.127;47805 B17856.128;47818 B17856.129;47852 B17856.130"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-661893) 33554432, degreeTerms% "15733 1;15737 -\
    1;31256 -1;34642 -1;34653 -1;36765 -1;40283 -2;42830 -2;42845 -2;43497 -2;46342 -1;47108 -1;47\
    120 -1;47234 -1;44537 -1;46148 -1;46170 -1;47298 -1;46989 -2;47558 -2;47574 -2;47715 -2;47750 \
    -1;47805 -1;47818 -1;47852 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15733 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-562975) 67108864, degreeTerms% "15733 1;15736 -\
    1;31280 -1;34653 -2;36765 -1;40325 -2;42845 -4;43497 -2;46354 -1;47120 -2;47234 -1;44566 -1;46\
    170 -2;47298 -1;47028 -2;47574 -4;47715 -2;47764 -1;47818 -2;47852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15736 B17856.131;31280 B17856.132;34653 B17856.101;34653 B17856.133;36765 B17856.102;40325 B17\
    856.134;42845 B17856.105;42845 B17856.135;43497 B17856.106;40325 B17856.136;42845 B17856.109;4\
    2845 B17856.137;43497 B17856.110;46354 B17856.138;47120 B17856.113;47120 B17856.139;47234 B178\
    56.114;44566 B17856.140;46170 B17856.117;46170 B17856.141;47298 B17856.165;47028 B17856.142;47\
    574 B17856.121;47574 B17856.143;47715 B17856.122;47028 B17856.144;47574 B17856.125;47574 B1785\
    6.145;47715 B17856.126;47764 B17856.146;47818 B17856.129;47818 B17856.147;47852 B17856.130"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15733 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-149071) 16777216, degreeTerms% "15733 1;15735 -\
    1;37991 -1;40283 -2;42830 -1;40325 -1;42845 -2;43497 -1;44576 -1;46342 -2;47108 -1;46354 -1;47\
    120 -2;47234 -1;44694 -1;46989 -2;47558 -1;47028 -1;47574 -2;47715 -1;47168 -1;47750 -2;47805 \
    -1;47764 -1;47818 -2;47852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15735 B17856.148;37991 B17856.149;40283 B17856.103;40283 B17856.150;42830 B17856.164;40325 B17\
    856.134;42845 B17856.105;42845 B17856.135;43497 B17856.106;44576 B17856.151;46342 B17856.111;4\
    6342 B17856.152;47108 B17856.112;46354 B17856.138;47120 B17856.113;47120 B17856.139;47234 B178\
    56.114;44694 B17856.153;46989 B17856.119;46989 B17856.154;47558 B17856.166;47028 B17856.142;47\
    574 B17856.121;47574 B17856.143;47715 B17856.122;47168 B17856.155;47750 B17856.127;47750 B1785\
    6.156;47805 B17856.128;47764 B17856.146;47818 B17856.129;47818 B17856.147;47852 B17856.130"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-149071) 16777216, degreeTerms% "15733 1;15735 \
    -1;37991 -1;40283 -2;42830 -1;40325 -1;42845 -2;43497 -1;44576 -1;46342 -2;47108 -1;46354 -1;4\
    7120 -2;47234 -1;44694 -1;46989 -2;47558 -1;47028 -1;47574 -2;47715 -1;47168 -1;47750 -2;4780\
    5 -1;47764 -1;47818 -2;47852 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15733 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1269393) 67108864, degreeTerms% "15733 1;1\
    5734 -1;43696 -1;44537 -2;46148 -1;44566 -1;46170 -2;47298 -1;44694 -2;46989 -4;47558 -2;4\
    7028 -2;47574 -4;47715 -2;47168 -1;47750 -2;47805 -1;47764 -1;47818 -2;47852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15734 B17856.131;43696 B17856.157;44537 B17856.115;44537 B17856.158;46148 B17856.116;44566 B17\
    856.140;46170 B17856.117;46170 B17856.141;47298 B17856.165;44694 B17856.153;46989 B17856.119;4\
    6989 B17856.154;47558 B17856.166;47028 B17856.142;47574 B17856.121;47574 B17856.143;47715 B178\
    56.122;44694 B17856.159;46989 B17856.123;46989 B17856.160;47558 B17856.170;47028 B17856.144;47\
    574 B17856.125;47574 B17856.145;47715 B17856.126;47168 B17856.155;47750 B17856.127;47750 B1785\
    6.156;47805 B17856.128;47764 B17856.146;47818 B17856.129;47818 B17856.147;47852 B17856.130"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15738 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-5842721) 67108864, degreeTerms% "15738 1;1\
    5743 -1;31257 -1;34654 -2;36766 -1;40265 -1;42832 -2;43498 -1;40290 -1;42847 -2;43505 -1;4\
    6332 -1;47122 -2;47235 -1;44538 -1;46171 -2;47299 -1;46960 -1;47560 -2;47716 -1;46997 -1;4\
    7588 -2;47727 -1;47738 -1;47819 -2;47853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15743 B17856.131;31257 B17856.99;34654 B17856.100;34654 B17856.101;36766 B17856.102;40265 B178\
    56.103;42832 B17856.164;42832 B17856.181;43498 B17856.106;40290 B17856.107;42847 B17856.108;42\
    847 B17856.109;43505 B17856.110;46332 B17856.182;47122 B17856.112;47122 B17856.113;47235 B1785\
    6.114;44538 B17856.115;46171 B17856.116;46171 B17856.117;47299 B17856.165;46960 B17856.119;475\
    60 B17856.166;47560 B17856.183;47716 B17856.122;46997 B17856.123;47588 B17856.124;47588 B17856\
    .125;47727 B17856.167;47738 B17856.184;47819 B17856.128;47819 B17856.129;47853 B17856.130"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15738 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-766989) 8388608, degreeTerms% "15738 1;15742 -\
    1;31281 -1;34654 -1;34678 -1;36766 -1;40314 -1;42832 -1;42863 -1;43498 -1;40335 -1;42847 -1;42\
    866 -1;43505 -1;46356 -1;47122 -1;47150 -1;47235 -1;44567 -1;46171 -1;46195 -1;47299 -1;47014 \
    -1;47560 -1;47594 -1;47716 -1;47046 -1;47588 -1;47603 -1;47727 -1;47765 -1;47819 -1;47834 -1;4\
    7853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15742 B17856.161;31281 B17856.162;34654 B17856.100;34678 B17856.133;36766 B17856.102;40314 B17\
    856.150;42832 B17856.164;42863 B17856.135;43498 B17856.106;40335 B17856.163;42847 B17856.108;4\
    2866 B17856.137;43505 B17856.110;46356 B17856.152;47122 B17856.112;47150 B17856.139;47235 B178\
    56.114;44567 B17856.158;46171 B17856.116;46195 B17856.141;47299 B17856.165;47014 B17856.154;47\
    560 B17856.166;47594 B17856.143;47716 B17856.122;47046 B17856.160;47588 B17856.124;47603 B1785\
    6.145;47727 B17856.167;47765 B17856.156;47819 B17856.128;47834 B17856.147;47853 B17856.130"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-766989) 8388608, degreeTerms% "15738 1;15742 -\
    1;31281 -1;34654 -1;34678 -1;36766 -1;40314 -1;42832 -1;42863 -1;43498 -1;40335 -1;42847 -1;42\
    866 -1;43505 -1;46356 -1;47122 -1;47150 -1;47235 -1;44567 -1;46171 -1;46195 -1;47299 -1;47014 \
    -1;47560 -1;47594 -1;47716 -1;47046 -1;47588 -1;47603 -1;47727 -1;47765 -1;47819 -1;47834 -1;4\
    7853 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15738 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-364371) 8388608, degreeTerms% "15738 1;15741 -\
    1;37979 -1;40265 -1;40314 -2;42832 -2;42863 -1;43498 -1;44578 -1;46332 -1;46356 -2;47122 -2;47\
    150 -1;47235 -1;44679 -1;46960 -1;47014 -2;47560 -2;47594 -1;47716 -1;47169 -1;47738 -1;47765 \
    -2;47819 -2;47834 -1;47853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15741 B17856.131;37979 B17856.149;40265 B17856.103;40314 B17856.150;42832 B17856.164;40314 B17\
    856.134;42832 B17856.181;42863 B17856.135;43498 B17856.106;44578 B17856.151;46332 B17856.182;4\
    6356 B17856.152;47122 B17856.112;46356 B17856.138;47122 B17856.113;47150 B17856.139;47235 B178\
    56.114;44679 B17856.153;46960 B17856.119;47014 B17856.154;47560 B17856.166;47014 B17856.142;47\
    560 B17856.183;47594 B17856.143;47716 B17856.122;47169 B17856.155;47738 B17856.184;47765 B1785\
    6.156;47819 B17856.128;47765 B17856.146;47819 B17856.129;47834 B17856.147;47853 B17856.130"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17968
end
end

/- ENReplay.Batches.Degree.B0281 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17984


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15738 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1697623) 67108864, degreeTerms% "15738 1;15740 \
    -1;38004 -1;40290 -1;40335 -2;42847 -2;42866 -1;43505 -1;44578 -1;46332 -1;46356 -2;47122 -2;4\
    7150 -1;47235 -1;44715 -1;46997 -1;47046 -2;47588 -2;47603 -1;47727 -1;47169 -1;47738 -1;4776\
    5 -2;47819 -2;47834 -1;47853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15740 B17856.131;38004 B17856.168;40290 B17856.107;40335 B17856.163;42847 B17856.108;40335 B17\
    856.136;42847 B17856.109;42866 B17856.137;43505 B17856.110;44578 B17856.151;46332 B17856.182;4\
    6356 B17856.152;47122 B17856.112;46356 B17856.138;47122 B17856.113;47150 B17856.139;47235 B178\
    56.114;44715 B17856.159;46997 B17856.123;47046 B17856.160;47588 B17856.124;47046 B17856.144;47\
    588 B17856.125;47603 B17856.145;47727 B17856.167;47169 B17856.155;47738 B17856.184;47765 B1785\
    6.156;47819 B17856.128;47765 B17856.146;47819 B17856.129;47834 B17856.147;47853 B17856.130"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15738 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4090959) 67108864, degreeTerms% "15738 1;15739 \
    -1;43697 -1;44538 -1;44567 -2;46171 -2;46195 -1;47299 -1;44679 -1;46960 -1;47014 -2;47560 -2;4\
    7594 -1;47716 -1;44715 -1;46997 -1;47046 -2;47588 -2;47603 -1;47727 -1;47169 -1;47738 -1;4776\
    5 -2;47819 -2;47834 -1;47853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15739 B17856.131;43697 B17856.157;44538 B17856.115;44567 B17856.158;46171 B17856.116;44567 B17\
    856.140;46171 B17856.117;46195 B17856.141;47299 B17856.165;44679 B17856.153;46960 B17856.119;4\
    7014 B17856.154;47560 B17856.166;47014 B17856.142;47560 B17856.183;47594 B17856.143;47716 B178\
    56.122;44715 B17856.159;46997 B17856.123;47046 B17856.160;47588 B17856.124;47046 B17856.144;47\
    588 B17856.125;47603 B17856.145;47727 B17856.167;47169 B17856.155;47738 B17856.184;47765 B1785\
    6.156;47819 B17856.128;47765 B17856.146;47819 B17856.129;47834 B17856.147;47853 B17856.130"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15744 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2922991) 67108864, degreeTerms% "15744 1;15748 \
    -1;31258 -1;34655 -2;36767 -1;40267 -2;42834 -4;43499 -2;46333 -1;47123 -2;47236 -1;44539 -1;4\
    6172 -2;47301 -1;46963 -2;47564 -4;47719 -2;47739 -1;47820 -2;47854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15748 B17856.131;31258 B17856.99;34655 B17856.100;34655 B17856.101;36767 B17856.102;40267 B178\
    56.103;42834 B17856.164;42834 B17856.181;43499 B17856.106;40267 B17856.107;42834 B17856.169;42\
    834 B17856.185;43499 B17856.110;46333 B17856.182;47123 B17856.112;47123 B17856.113;47236 B1785\
    6.114;44539 B17856.115;46172 B17856.116;46172 B17856.117;47301 B17856.165;46963 B17856.119;475\
    64 B17856.166;47564 B17856.183;47719 B17856.122;46963 B17856.123;47564 B17856.170;47564 B17856\
    .186;47719 B17856.126;47739 B17856.184;47820 B17856.128;47820 B17856.129;47854 B17856.130"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15744 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2914335) 67108864, degreeTerms% "15744 1;15747 \
    -1;31282 -1;34655 -1;34679 -1;36767 -1;40319 -2;42834 -2;42864 -2;43499 -2;46357 -1;47123 -1;4\
    7151 -1;47236 -1;44568 -1;46172 -1;46196 -1;47301 -1;47022 -2;47564 -2;47596 -2;47719 -2;4776\
    6 -1;47820 -1;47835 -1;47854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15747 B17856.161;31282 B17856.162;34655 B17856.100;34679 B17856.133;36767 B17856.102;40319 B17\
    856.150;42834 B17856.164;42864 B17856.135;43499 B17856.106;40319 B17856.163;42834 B17856.169;4\
    2864 B17856.137;43499 B17856.110;46357 B17856.152;47123 B17856.112;47151 B17856.139;47236 B178\
    56.114;44568 B17856.158;46172 B17856.116;46196 B17856.141;47301 B17856.165;47022 B17856.154;47\
    564 B17856.166;47596 B17856.143;47719 B17856.122;47022 B17856.160;47564 B17856.170;47596 B1785\
    6.145;47719 B17856.126;47766 B17856.156;47820 B17856.128;47835 B17856.147;47854 B17856.130"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2914335) 67108864, degreeTerms% "15744 1;15747 \
    -1;31282 -1;34655 -1;34679 -1;36767 -1;40319 -2;42834 -2;42864 -2;43499 -2;46357 -1;47123 -1;4\
    7151 -1;47236 -1;44568 -1;46172 -1;46196 -1;47301 -1;47022 -2;47564 -2;47596 -2;47719 -2;4776\
    6 -1;47820 -1;47835 -1;47854 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15744 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-985389) 67108864, degreeTerms% "15744 1;15746 -\
    1;37984 -1;40267 -1;40319 -2;42834 -2;42864 -1;43499 -1;44581 -1;46333 -1;46357 -2;47123 -2;47\
    151 -1;47236 -1;44687 -1;46963 -1;47022 -2;47564 -2;47596 -1;47719 -1;47172 -1;47739 -1;47766 \
    -2;47820 -2;47835 -1;47854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15746 B17856.148;37984 B17856.149;40267 B17856.103;40319 B17856.150;42834 B17856.164;40319 B17\
    856.134;42834 B17856.181;42864 B17856.135;43499 B17856.106;44581 B17856.151;46333 B17856.182;4\
    6357 B17856.152;47123 B17856.112;46357 B17856.138;47123 B17856.113;47151 B17856.139;47236 B178\
    56.114;44687 B17856.153;46963 B17856.119;47022 B17856.154;47564 B17856.166;47022 B17856.142;47\
    564 B17856.183;47596 B17856.143;47719 B17856.122;47172 B17856.155;47739 B17856.184;47766 B1785\
    6.156;47820 B17856.128;47766 B17856.146;47820 B17856.129;47835 B17856.147;47854 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-985389) 67108864, degreeTerms% "15744 1;15746 -\
    1;37984 -1;40267 -1;40319 -2;42834 -2;42864 -1;43499 -1;44581 -1;46333 -1;46357 -2;47123 -2;47\
    151 -1;47236 -1;44687 -1;46963 -1;47022 -2;47564 -2;47596 -1;47719 -1;47172 -1;47739 -1;47766 \
    -2;47820 -2;47835 -1;47854 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15744 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2647341) 67108864, degreeTerms% "15744 1;15745 \
    -1;43698 -1;44539 -1;44568 -2;46172 -2;46196 -1;47301 -1;44687 -2;46963 -2;47022 -4;47564 -4;4\
    7596 -2;47719 -2;47172 -1;47739 -1;47766 -2;47820 -2;47835 -1;47854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15745 B17856.131;43698 B17856.157;44539 B17856.115;44568 B17856.158;46172 B17856.116;44568 B17\
    856.140;46172 B17856.117;46196 B17856.141;47301 B17856.165;44687 B17856.153;46963 B17856.119;4\
    7022 B17856.154;47564 B17856.166;47022 B17856.142;47564 B17856.183;47596 B17856.143;47719 B178\
    56.122;44687 B17856.159;46963 B17856.123;47022 B17856.160;47564 B17856.170;47022 B17856.144;47\
    564 B17856.186;47596 B17856.145;47719 B17856.126;47172 B17856.155;47739 B17856.184;47766 B1785\
    6.156;47820 B17856.128;47766 B17856.146;47820 B17856.129;47835 B17856.147;47854 B17856.130"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15749 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1055505) 33554432, degreeTerms% "15749 1;15754 \
    -1;31259 -1;34656 -2;36768 -1;40268 -1;42835 -2;43500 -1;40291 -1;42848 -2;43507 -1;46335 -1;4\
    7125 -2;47237 -1;44520 -1;46151 -2;47300 -1;46961 -1;47562 -2;47718 -1;46974 -1;47578 -2;4772\
    8 -1;47740 -1;47821 -2;47855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15754 B17856.131;31259 B17856.99;34656 B17856.100;34656 B17856.101;36768 B17856.102;40268 B178\
    56.103;42835 B17856.164;42835 B17856.181;43500 B17856.106;40291 B17856.107;42848 B17856.169;42\
    848 B17856.185;43507 B17856.110;46335 B17856.182;47125 B17856.112;47125 B17856.113;47237 B1785\
    6.114;44520 B17856.115;46151 B17856.116;46151 B17856.117;47300 B17856.118;46961 B17856.119;475\
    62 B17856.166;47562 B17856.183;47718 B17856.122;46974 B17856.123;47578 B17856.170;47578 B17856\
    .186;47728 B17856.126;47740 B17856.184;47821 B17856.128;47821 B17856.129;47855 B17856.130"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15749 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-798855) 33554432, degreeTerms% "15749 1;15753 -\
    1;31283 -1;34656 -1;34680 -1;36768 -1;40320 -1;42835 -1;42865 -1;43500 -1;40336 -1;42848 -1;42\
    867 -1;43507 -1;46358 -1;47125 -1;47152 -1;47237 -1;44557 -1;46151 -1;46190 -1;47300 -1;47018 \
    -1;47562 -1;47595 -1;47718 -1;47039 -1;47578 -1;47599 -1;47728 -1;47767 -1;47821 -1;47836 -1;4\
    7855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15753 B17856.161;31283 B17856.162;34656 B17856.100;34680 B17856.133;36768 B17856.102;40320 B17\
    856.150;42835 B17856.164;42865 B17856.135;43500 B17856.106;40336 B17856.163;42848 B17856.169;4\
    2867 B17856.137;43507 B17856.110;46358 B17856.152;47125 B17856.112;47152 B17856.139;47237 B178\
    56.114;44557 B17856.158;46151 B17856.116;46190 B17856.141;47300 B17856.118;47018 B17856.154;47\
    562 B17856.166;47595 B17856.143;47718 B17856.122;47039 B17856.160;47578 B17856.170;47599 B1785\
    6.145;47728 B17856.126;47767 B17856.156;47821 B17856.128;47836 B17856.147;47855 B17856.130"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-798855) 33554432, degreeTerms% "15749 1;15\
    753 -1;31283 -1;34656 -1;34680 -1;36768 -1;40320 -1;42835 -1;42865 -1;43500 -1;40336 -1;42\
    848 -1;42867 -1;43507 -1;46358 -1;47125 -1;47152 -1;47237 -1;44557 -1;46151 -1;46190 -1;47\
    300 -1;47018 -1;47562 -1;47595 -1;47718 -1;47039 -1;47578 -1;47599 -1;47728 -1;47767 -1;47\
    821 -1;47836 -1;47855 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15749 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1805041) 67108864, degreeTerms% "15749 1;1\
    5752 -1;37985 -1;40268 -1;40320 -2;42835 -2;42865 -1;43500 -1;44585 -1;46335 -1;46358 -2;4\
    7125 -2;47152 -1;47237 -1;44683 -1;46961 -1;47018 -2;47562 -2;47595 -1;47718 -1;47175 -1;4\
    7740 -1;47767 -2;47821 -2;47836 -1;47855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15752 B17856.131;37985 B17856.149;40268 B17856.103;40320 B17856.150;42835 B17856.164;40320 B17\
    856.134;42835 B17856.181;42865 B17856.135;43500 B17856.106;44585 B17856.151;46335 B17856.182;4\
    6358 B17856.152;47125 B17856.112;46358 B17856.138;47125 B17856.113;47152 B17856.139;47237 B178\
    56.114;44683 B17856.153;46961 B17856.119;47018 B17856.154;47562 B17856.166;47018 B17856.142;47\
    562 B17856.183;47595 B17856.143;47718 B17856.122;47175 B17856.155;47740 B17856.184;47767 B1785\
    6.156;47821 B17856.128;47767 B17856.146;47821 B17856.129;47836 B17856.147;47855 B17856.130"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15749 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-297079) 16777216, degreeTerms% "15749 1;15751 \
    -1;38005 -1;40291 -1;40336 -2;42848 -2;42867 -1;43507 -1;44585 -1;46335 -1;46358 -2;47125 -2;4\
    7152 -1;47237 -1;44705 -1;46974 -1;47039 -2;47578 -2;47599 -1;47728 -1;47175 -1;47740 -1;4776\
    7 -2;47821 -2;47836 -1;47855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15751 B17856.131;38005 B17856.168;40291 B17856.107;40336 B17856.163;42848 B17856.169;40336 B17\
    856.136;42848 B17856.185;42867 B17856.137;43507 B17856.110;44585 B17856.151;46335 B17856.182;4\
    6358 B17856.152;47125 B17856.112;46358 B17856.138;47125 B17856.113;47152 B17856.139;47237 B178\
    56.114;44705 B17856.159;46974 B17856.123;47039 B17856.160;47578 B17856.170;47039 B17856.144;47\
    578 B17856.186;47599 B17856.145;47728 B17856.126;47175 B17856.155;47740 B17856.184;47767 B1785\
    6.156;47821 B17856.128;47767 B17856.146;47821 B17856.129;47836 B17856.147;47855 B17856.130"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15749 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-325149) 16777216, degreeTerms% "15749 1;15750 \
    -1;43684 -1;44520 -1;44557 -2;46151 -2;46190 -1;47300 -1;44683 -1;46961 -1;47018 -2;47562 -2;4\
    7595 -1;47718 -1;44705 -1;46974 -1;47039 -2;47578 -2;47599 -1;47728 -1;47175 -1;47740 -1;4776\
    7 -2;47821 -2;47836 -1;47855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15750 B17856.131;43684 B17856.157;44520 B17856.115;44557 B17856.158;46151 B17856.116;44557 B17\
    856.140;46151 B17856.117;46190 B17856.141;47300 B17856.118;44683 B17856.153;46961 B17856.119;4\
    7018 B17856.154;47562 B17856.166;47018 B17856.142;47562 B17856.183;47595 B17856.143;47718 B178\
    56.122;44705 B17856.159;46974 B17856.123;47039 B17856.160;47578 B17856.170;47039 B17856.144;47\
    578 B17856.186;47599 B17856.145;47728 B17856.126;47175 B17856.155;47740 B17856.184;47767 B1785\
    6.156;47821 B17856.128;47767 B17856.146;47821 B17856.129;47836 B17856.147;47855 B17856.130"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15755 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2926809) 67108864, degreeTerms% "15755 1;1\
    5760 -1;31262 -1;34658 -1;34662 -1;36769 -1;40270 -1;42837 -1;42842 -1;43501 -1;40297 -1;4\
    2849 -1;42852 -1;43508 -1;46338 -1;47126 -1;47130 -1;47238 -1;44544 -1;46174 -1;46179 -1;4\
    7302 -1;46965 -1;47565 -1;47570 -1;47720 -1;47005 -1;47589 -1;47592 -1;47729 -1;47744 -1;4\
    7822 -1;47825 -1;47856 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15760 B17856.98;31262 B17856.99;34658 B17856.100;34662 B17856.101;36769 B17856.102;40270 B1785\
    6.103;42837 B17856.164;42842 B17856.181;43501 B17856.106;40297 B17856.107;42849 B17856.108;428\
    52 B17856.109;43508 B17856.110;46338 B17856.182;47126 B17856.112;47130 B17856.113;47238 B17856\
    .114;44544 B17856.115;46174 B17856.116;46179 B17856.117;47302 B17856.165;46965 B17856.119;4756\
    5 B17856.166;47570 B17856.183;47720 B17856.122;47005 B17856.123;47589 B17856.124;47592 B17856.\
    125;47729 B17856.167;47744 B17856.184;47822 B17856.128;47825 B17856.129;47856 B17856.130"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2926809) 67108864, degreeTerms% "15755 1;1\
    5760 -1;31262 -1;34658 -1;34662 -1;36769 -1;40270 -1;42837 -1;42842 -1;43501 -1;40297 -1;4\
    2849 -1;42852 -1;43508 -1;46338 -1;47126 -1;47130 -1;47238 -1;44544 -1;46174 -1;46179 -1;4\
    7302 -1;46965 -1;47565 -1;47570 -1;47720 -1;47005 -1;47589 -1;47592 -1;47729 -1;47744 -1;4\
    7822 -1;47825 -1;47856 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows17984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18000


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15755 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2566473) 67108864, degreeTerms% "15755 1;15759 \
    -1;31284 -1;34662 -2;36769 -1;40315 -1;42842 -2;43501 -1;40337 -1;42852 -2;43508 -1;46357 -1;4\
    7130 -2;47238 -1;44569 -1;46179 -2;47302 -1;47015 -1;47570 -2;47720 -1;47047 -1;47592 -2;4772\
    9 -1;47766 -1;47825 -2;47856 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15759 B17856.131;31284 B17856.132;34662 B17856.101;34662 B17856.133;36769 B17856.102;40315 B17\
    856.134;42842 B17856.181;42842 B17856.187;43501 B17856.106;40337 B17856.136;42852 B17856.109;4\
    2852 B17856.137;43508 B17856.110;46357 B17856.171;47130 B17856.113;47130 B17856.139;47238 B178\
    56.114;44569 B17856.140;46179 B17856.117;46179 B17856.141;47302 B17856.165;47015 B17856.142;47\
    570 B17856.183;47570 B17856.188;47720 B17856.122;47047 B17856.144;47592 B17856.125;47592 B1785\
    6.145;47729 B17856.167;47766 B17856.172;47825 B17856.129;47825 B17856.147;47856 B17856.130"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15755 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3012281) 67108864, degreeTerms% "15755 1;15758 \
    -1;37980 -1;40270 -2;42837 -1;40315 -1;42842 -2;43501 -1;44579 -1;46338 -2;47126 -1;46357 -1;4\
    7130 -2;47238 -1;44680 -1;46965 -2;47565 -1;47015 -1;47570 -2;47720 -1;47170 -1;47744 -2;4782\
    2 -1;47766 -1;47825 -2;47856 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15758 B17856.131;37980 B17856.149;40270 B17856.103;40270 B17856.150;42837 B17856.164;40315 B17\
    856.134;42842 B17856.181;42842 B17856.187;43501 B17856.106;44579 B17856.151;46338 B17856.182;4\
    6338 B17856.189;47126 B17856.112;46357 B17856.171;47130 B17856.113;47130 B17856.139;47238 B178\
    56.114;44680 B17856.153;46965 B17856.119;46965 B17856.154;47565 B17856.166;47015 B17856.142;47\
    570 B17856.183;47570 B17856.188;47720 B17856.122;47170 B17856.155;47744 B17856.184;47744 B1785\
    6.190;47822 B17856.128;47766 B17856.172;47825 B17856.129;47825 B17856.147;47856 B17856.130"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15755 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2231491) 33554432, degreeTerms% "15755 1;15757 \
    -1;38006 -1;40297 -2;42849 -1;40337 -1;42852 -2;43508 -1;44579 -1;46338 -2;47126 -1;46357 -1;4\
    7130 -2;47238 -1;44716 -1;47005 -2;47589 -1;47047 -1;47592 -2;47729 -1;47170 -1;47744 -2;4782\
    2 -1;47766 -1;47825 -2;47856 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15757 B17856.131;38006 B17856.168;40297 B17856.107;40297 B17856.163;42849 B17856.108;40337 B17\
    856.136;42852 B17856.109;42852 B17856.137;43508 B17856.110;44579 B17856.151;46338 B17856.182;4\
    6338 B17856.189;47126 B17856.112;46357 B17856.171;47130 B17856.113;47130 B17856.139;47238 B178\
    56.114;44716 B17856.159;47005 B17856.123;47005 B17856.160;47589 B17856.124;47047 B17856.144;47\
    592 B17856.125;47592 B17856.145;47729 B17856.167;47170 B17856.155;47744 B17856.184;47744 B1785\
    6.190;47822 B17856.128;47766 B17856.172;47825 B17856.129;47825 B17856.147;47856 B17856.130"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15755 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-239553) 4194304, degreeTerms% "15755 1;1575\
    6 -1;43699 -1;44544 -2;46174 -1;44569 -1;46179 -2;47302 -1;44680 -1;46965 -2;47565 -1;4701\
    5 -1;47570 -2;47720 -1;44716 -1;47005 -2;47589 -1;47047 -1;47592 -2;47729 -1;47170 -1;4774\
    4 -2;47822 -1;47766 -1;47825 -2;47856 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15756 B17856.131;43699 B17856.157;44544 B17856.115;44544 B17856.158;46174 B17856.116;44569 B17\
    856.140;46179 B17856.117;46179 B17856.141;47302 B17856.165;44680 B17856.153;46965 B17856.119;4\
    6965 B17856.154;47565 B17856.166;47015 B17856.142;47570 B17856.183;47570 B17856.188;47720 B178\
    56.122;44716 B17856.159;47005 B17856.123;47005 B17856.160;47589 B17856.124;47047 B17856.144;47\
    592 B17856.125;47592 B17856.145;47729 B17856.167;47170 B17856.155;47744 B17856.184;47744 B1785\
    6.190;47822 B17856.128;47766 B17856.172;47825 B17856.129;47825 B17856.147;47856 B17856.130"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15761 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-705863) 67108864, degreeTerms% "15761 1;15765 -\
    1;31263 -1;34659 -1;34663 -1;36770 -1;40274 -1;42839 -2;42845 -1;43502 -2;40293 -1;42851 -1;46\
    340 -1;47127 -1;47131 -1;47239 -1;44545 -1;46175 -1;46180 -1;47304 -1;46971 -1;47569 -2;47574 \
    -1;47723 -2;46999 -1;47590 -1;47746 -1;47823 -1;47826 -1;47857 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15765 B17856.191;31263 B17856.99;34659 B17856.100;34663 B17856.101;36770 B17856.102;40274 B178\
    56.103;42839 B17856.164;42845 B17856.181;43502 B17856.106;40293 B17856.107;42839 B17856.192;42\
    851 B17856.109;43502 B17856.193;46340 B17856.182;47127 B17856.112;47131 B17856.113;47239 B1785\
    6.114;44545 B17856.115;46175 B17856.116;46180 B17856.117;47304 B17856.165;46971 B17856.119;475\
    69 B17856.166;47574 B17856.183;47723 B17856.122;46999 B17856.123;47569 B17856.194;47590 B17856\
    .125;47723 B17856.195;47746 B17856.184;47823 B17856.128;47826 B17856.129;47857 B17856.130"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15761 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-705863) 67108864, degreeTerms% "15761 1;15765 -\
    1;31263 -1;34659 -1;34663 -1;36770 -1;40293 -1;42839 -2;42851 -1;43502 -2;40274 -1;42845 -1;46\
    340 -1;47127 -1;47131 -1;47239 -1;44545 -1;46175 -1;46180 -1;47304 -1;46999 -1;47569 -2;47590 \
    -1;47723 -2;46971 -1;47574 -1;47746 -1;47823 -1;47826 -1;47857 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15765 B17856.191;31263 B17856.99;34659 B17856.100;34663 B17856.101;36770 B17856.102;40274 B178\
    56.103;42839 B17856.164;42845 B17856.181;43502 B17856.106;40293 B17856.107;42839 B17856.192;42\
    851 B17856.109;43502 B17856.193;46340 B17856.182;47127 B17856.112;47131 B17856.113;47239 B1785\
    6.114;44545 B17856.115;46175 B17856.116;46180 B17856.117;47304 B17856.165;46971 B17856.119;475\
    69 B17856.166;47574 B17856.183;47723 B17856.122;46999 B17856.123;47569 B17856.194;47590 B17856\
    .125;47723 B17856.195;47746 B17856.184;47823 B17856.128;47826 B17856.129;47857 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15761 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-584833) 67108864, degreeTerms% "15761 1;15764 -\
    1;31285 -1;34663 -2;36770 -1;40321 -2;42845 -2;42851 -2;43502 -2;46359 -1;47131 -2;47239 -1;44\
    570 -1;46180 -2;47304 -1;47023 -2;47574 -2;47590 -2;47723 -2;47768 -1;47826 -2;47857 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15764 B17856.131;31285 B17856.132;34663 B17856.101;34663 B17856.196;36770 B17856.102;40321 B17\
    856.134;42845 B17856.181;42851 B17856.135;43502 B17856.106;40321 B17856.197;42851 B17856.109;4\
    2845 B17856.198;43502 B17856.193;46359 B17856.138;47131 B17856.113;47131 B17856.199;47239 B178\
    56.114;44570 B17856.140;46180 B17856.117;46180 B17856.200;47304 B17856.165;47023 B17856.142;47\
    574 B17856.183;47590 B17856.143;47723 B17856.122;47023 B17856.201;47590 B17856.125;47574 B1785\
    6.202;47723 B17856.195;47768 B17856.146;47826 B17856.129;47826 B17856.203;47857 B17856.130"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15761 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-803501) 67108864, degreeTerms% "15761 1;15763 -\
    1;37987 -1;40274 -1;40293 -1;42839 -1;40321 -1;42845 -1;42851 -1;43502 -1;44582 -1;46340 -2;47\
    127 -1;46359 -1;47131 -2;47239 -1;44689 -1;46971 -1;46999 -1;47569 -1;47023 -1;47574 -1;47590 \
    -1;47723 -1;47173 -1;47746 -2;47823 -1;47768 -1;47826 -2;47857 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15763 B17856.191;37987 B17856.149;40274 B17856.103;40293 B17856.150;42839 B17856.164;40321 B17\
    856.134;42845 B17856.181;42851 B17856.135;43502 B17856.106;44582 B17856.151;46340 B17856.182;4\
    6340 B17856.204;47127 B17856.112;46359 B17856.138;47131 B17856.113;47131 B17856.199;47239 B178\
    56.114;44689 B17856.153;46971 B17856.119;46999 B17856.154;47569 B17856.166;47023 B17856.142;47\
    574 B17856.183;47590 B17856.143;47723 B17856.122;47173 B17856.155;47746 B17856.184;47746 B1785\
    6.205;47823 B17856.128;47768 B17856.146;47826 B17856.129;47826 B17856.203;47857 B17856.130"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15761 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-803501) 67108864, degreeTerms% "15761 1;15763 -\
    1;37987 -1;40293 -1;40274 -1;42839 -1;40321 -1;42851 -1;42845 -1;43502 -1;44582 -1;46340 -2;47\
    127 -1;46359 -1;47131 -2;47239 -1;44689 -1;46999 -1;46971 -1;47569 -1;47023 -1;47590 -1;47574 \
    -1;47723 -1;47173 -1;47746 -2;47823 -1;47768 -1;47826 -2;47857 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15763 B17856.191;37987 B17856.149;40274 B17856.103;40293 B17856.150;42839 B17856.164;40321 B17\
    856.134;42845 B17856.181;42851 B17856.135;43502 B17856.106;44582 B17856.151;46340 B17856.182;4\
    6340 B17856.204;47127 B17856.112;46359 B17856.138;47131 B17856.113;47131 B17856.199;47239 B178\
    56.114;44689 B17856.153;46971 B17856.119;46999 B17856.154;47569 B17856.166;47023 B17856.142;47\
    574 B17856.183;47590 B17856.143;47723 B17856.122;47173 B17856.155;47746 B17856.184;47746 B1785\
    6.205;47823 B17856.128;47768 B17856.146;47826 B17856.129;47826 B17856.203;47857 B17856.130"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15761 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-156969) 16777216, degreeTerms% "15761 1;15762 -\
    1;43700 -1;44545 -2;46175 -1;44570 -1;46180 -2;47304 -1;44689 -2;46971 -2;46999 -2;47569 -2;47\
    023 -2;47574 -2;47590 -2;47723 -2;47173 -1;47746 -2;47823 -1;47768 -1;47826 -2;47857 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15762 B17856.131;43700 B17856.157;44545 B17856.115;44545 B17856.206;46175 B17856.116;44570 B17\
    856.140;46180 B17856.117;46180 B17856.200;47304 B17856.165;44689 B17856.153;46971 B17856.119;4\
    6999 B17856.154;47569 B17856.166;47023 B17856.142;47574 B17856.183;47590 B17856.143;47723 B178\
    56.122;44689 B17856.207;46999 B17856.123;46971 B17856.160;47569 B17856.194;47023 B17856.201;47\
    590 B17856.125;47574 B17856.202;47723 B17856.195;47173 B17856.155;47746 B17856.184;47746 B1785\
    6.205;47823 B17856.128;47768 B17856.146;47826 B17856.129;47826 B17856.203;47857 B17856.130"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15766 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-78569) 4194304, degreeTerms% "15766 1;1577\
    2 -1;31264 -1;34660 -1;34664 -1;36771 -1;40275 -1;42840 -1;42846 -1;43503 -1;40298 -1;4285\
    0 -1;42853 -1;43510 -1;46343 -1;47129 -1;47132 -1;47240 -1;44541 -1;46155 -1;46177 -1;4730\
    3 -1;46968 -1;47567 -1;47573 -1;47722 -1;47002 -1;47581 -1;47591 -1;47730 -1;47748 -1;4782\
    4 -1;47827 -1;47858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15772 B17856.131;31264 B17856.99;34660 B17856.100;34664 B17856.101;36771 B17856.102;40275 B178\
    56.103;42840 B17856.164;42846 B17856.181;43503 B17856.106;40298 B17856.107;42850 B17856.169;42\
    853 B17856.109;43510 B17856.110;46343 B17856.182;47129 B17856.112;47132 B17856.113;47240 B1785\
    6.114;44541 B17856.115;46155 B17856.208;46177 B17856.117;47303 B17856.165;46968 B17856.119;475\
    67 B17856.166;47573 B17856.183;47722 B17856.122;47002 B17856.123;47581 B17856.194;47591 B17856\
    .125;47730 B17856.167;47748 B17856.184;47824 B17856.128;47827 B17856.129;47858 B17856.130"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15766 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2335411) 67108864, degreeTerms% "15766 1;1\
    5771 -1;31269 -1;34660 -1;34670 -1;36771 -1;40301 -1;42840 -1;42858 -1;43503 -1;40305 -1;4\
    2850 -1;42861 -1;43510 -1;46347 -1;47129 -1;47146 -1;47240 -1;44525 -1;46155 -1;46159 -1;4\
    7303 -1;46976 -1;47567 -1;47582 -1;47722 -1;46982 -1;47581 -1;47586 -1;47730 -1;47754 -1;4\
    7824 -1;47831 -1;47858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15771 B17856.131;31269 B17856.162;34660 B17856.100;34670 B17856.133;36771 B17856.102;40301 B17\
    856.150;42840 B17856.164;42858 B17856.187;43503 B17856.106;40305 B17856.163;42850 B17856.169;4\
    2861 B17856.198;43510 B17856.110;46347 B17856.189;47129 B17856.112;47146 B17856.139;47240 B178\
    56.114;44525 B17856.158;46155 B17856.208;46159 B17856.141;47303 B17856.165;46976 B17856.154;47\
    567 B17856.166;47582 B17856.188;47722 B17856.122;46982 B17856.160;47581 B17856.194;47586 B1785\
    6.202;47730 B17856.167;47754 B17856.190;47824 B17856.128;47831 B17856.147;47858 B17856.130"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15766 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1544813) 67108864, degreeTerms% "15766 1;1\
    5770 -1;31286 -1;34664 -1;34670 -1;36771 -1;40322 -1;42846 -1;42858 -1;43503 -1;40338 -1;4\
    2853 -1;42861 -1;43510 -1;46360 -1;47132 -1;47146 -1;47240 -1;44558 -1;46177 -1;46159 -1;4\
    7303 -1;47019 -1;47573 -1;47582 -1;47722 -1;47040 -1;47591 -1;47586 -1;47730 -1;47769 -1;4\
    7827 -1;47831 -1;47858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15770 B17856.131;31286 B17856.132;34664 B17856.101;34670 B17856.133;36771 B17856.102;40322 B17\
    856.134;42846 B17856.181;42858 B17856.187;43503 B17856.106;40338 B17856.136;42853 B17856.109;4\
    2861 B17856.198;43510 B17856.110;46360 B17856.138;47132 B17856.113;47146 B17856.139;47240 B178\
    56.114;44558 B17856.209;46177 B17856.117;46159 B17856.141;47303 B17856.165;47019 B17856.142;47\
    573 B17856.183;47582 B17856.188;47722 B17856.122;47040 B17856.201;47591 B17856.125;47586 B1785\
    6.202;47730 B17856.167;47769 B17856.146;47827 B17856.129;47831 B17856.147;47858 B17856.130"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15766 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-780507) 33554432, degreeTerms% "15766 1;15\
    769 -1;37988 -1;40275 -1;40301 -1;42840 -1;40322 -1;42846 -1;42858 -1;43503 -1;44587 -1;46\
    343 -1;46347 -1;47129 -1;46360 -1;47132 -1;47146 -1;47240 -1;44684 -1;46968 -1;46976 -1;47\
    567 -1;47019 -1;47573 -1;47582 -1;47722 -1;47176 -1;47748 -1;47754 -1;47824 -1;47769 -1;47\
    827 -1;47831 -1;47858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15769 B17856.131;37988 B17856.149;40275 B17856.103;40301 B17856.150;42840 B17856.164;40322 B17\
    856.134;42846 B17856.181;42858 B17856.187;43503 B17856.106;44587 B17856.151;46343 B17856.182;4\
    6347 B17856.189;47129 B17856.112;46360 B17856.138;47132 B17856.113;47146 B17856.139;47240 B178\
    56.114;44684 B17856.153;46968 B17856.119;46976 B17856.154;47567 B17856.166;47019 B17856.142;47\
    573 B17856.183;47582 B17856.188;47722 B17856.122;47176 B17856.155;47748 B17856.184;47754 B1785\
    6.190;47824 B17856.128;47769 B17856.146;47827 B17856.129;47831 B17856.147;47858 B17856.130"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15766 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-895255) 33554432, degreeTerms% "15766 1;15\
    768 -1;38007 -1;40298 -1;40305 -1;42850 -1;40338 -1;42853 -1;42861 -1;43510 -1;44587 -1;46\
    343 -1;46347 -1;47129 -1;46360 -1;47132 -1;47146 -1;47240 -1;44707 -1;47002 -1;46982 -1;47\
    581 -1;47040 -1;47591 -1;47586 -1;47730 -1;47176 -1;47748 -1;47754 -1;47824 -1;47769 -1;47\
    827 -1;47831 -1;47858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15768 B17856.131;38007 B17856.168;40298 B17856.107;40305 B17856.163;42850 B17856.169;40338 B17\
    856.136;42853 B17856.109;42861 B17856.198;43510 B17856.110;44587 B17856.151;46343 B17856.182;4\
    6347 B17856.189;47129 B17856.112;46360 B17856.138;47132 B17856.113;47146 B17856.139;47240 B178\
    56.114;44707 B17856.207;47002 B17856.123;46982 B17856.160;47581 B17856.194;47040 B17856.201;47\
    591 B17856.125;47586 B17856.202;47730 B17856.167;47176 B17856.155;47748 B17856.184;47754 B1785\
    6.190;47824 B17856.128;47769 B17856.146;47827 B17856.129;47831 B17856.147;47858 B17856.130"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15766 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-213453) 8388608, degreeTerms% "15766 1;15767 -\
    1;43686 -1;44541 -1;44525 -1;46155 -1;44558 -1;46177 -1;46159 -1;47303 -1;44684 -1;46968 -1;46\
    976 -1;47567 -1;47019 -1;47573 -1;47582 -1;47722 -1;44707 -1;47002 -1;46982 -1;47581 -1;47040 \
    -1;47591 -1;47586 -1;47730 -1;47176 -1;47748 -1;47754 -1;47824 -1;47769 -1;47827 -1;47831 -1;4\
    7858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15767 B17856.131;43686 B17856.210;44541 B17856.115;44525 B17856.158;46155 B17856.208;44558 B17\
    856.209;46177 B17856.117;46159 B17856.141;47303 B17856.165;44684 B17856.153;46968 B17856.119;4\
    6976 B17856.154;47567 B17856.166;47019 B17856.142;47573 B17856.183;47582 B17856.188;47722 B178\
    56.122;44707 B17856.207;47002 B17856.123;46982 B17856.160;47581 B17856.194;47040 B17856.201;47\
    591 B17856.125;47586 B17856.202;47730 B17856.167;47176 B17856.155;47748 B17856.184;47754 B1785\
    6.190;47824 B17856.128;47769 B17856.146;47827 B17856.129;47831 B17856.147;47858 B17856.130"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18016


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15773 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2050863) 67108864, degreeTerms% "15773 1;15778 \
    -1;31265 -1;34665 -2;36772 -1;40271 -1;42843 -2;43504 -1;40294 -1;42852 -2;43511 -1;46337 -1;4\
    7133 -2;47241 -1;44546 -1;46181 -2;47305 -1;46966 -1;47572 -2;47725 -1;47000 -1;47592 -2;4773\
    3 -1;47743 -1;47828 -2;47859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15778 B17856.131;31265 B17856.99;34665 B17856.100;34665 B17856.101;36772 B17856.102;40271 B178\
    56.103;42843 B17856.164;42843 B17856.181;43504 B17856.106;40294 B17856.107;42852 B17856.169;42\
    852 B17856.185;43511 B17856.110;46337 B17856.182;47133 B17856.112;47133 B17856.113;47241 B1785\
    6.114;44546 B17856.115;46181 B17856.116;46181 B17856.117;47305 B17856.165;46966 B17856.119;475\
    72 B17856.166;47572 B17856.183;47725 B17856.122;47000 B17856.123;47592 B17856.170;47592 B17856\
    .186;47733 B17856.167;47743 B17856.184;47828 B17856.128;47828 B17856.129;47859 B17856.130"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15773 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1189833) 67108864, degreeTerms% "15773 1;15\
    777 -1;31287 -1;34665 -1;34681 -1;36772 -1;40316 -1;42843 -1;42864 -1;43504 -1;40326 -1;42\
    852 -1;42868 -1;43511 -1;46352 -1;47133 -1;47153 -1;47241 -1;44571 -1;46181 -1;46197 -1;47\
    305 -1;47016 -1;47572 -1;47596 -1;47725 -1;47029 -1;47592 -1;47604 -1;47733 -1;47760 -1;47\
    828 -1;47840 -1;47859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15777 B17856.161;31287 B17856.162;34665 B17856.100;34681 B17856.133;36772 B17856.102;40316 B17\
    856.150;42843 B17856.164;42864 B17856.187;43504 B17856.106;40326 B17856.163;42852 B17856.169;4\
    2868 B17856.137;43511 B17856.110;46352 B17856.189;47133 B17856.112;47153 B17856.139;47241 B178\
    56.114;44571 B17856.158;46181 B17856.116;46197 B17856.141;47305 B17856.165;47016 B17856.154;47\
    572 B17856.166;47596 B17856.188;47725 B17856.122;47029 B17856.160;47592 B17856.170;47604 B1785\
    6.145;47733 B17856.167;47760 B17856.190;47828 B17856.128;47840 B17856.147;47859 B17856.130"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1189833) 67108864, degreeTerms% "15773 1;15\
    777 -1;31287 -1;34665 -1;34681 -1;36772 -1;40316 -1;42843 -1;42864 -1;43504 -1;40326 -1;42\
    852 -1;42868 -1;43511 -1;46352 -1;47133 -1;47153 -1;47241 -1;44571 -1;46181 -1;46197 -1;47\
    305 -1;47016 -1;47572 -1;47596 -1;47725 -1;47029 -1;47592 -1;47604 -1;47733 -1;47760 -1;47\
    828 -1;47840 -1;47859 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15773 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-391355) 67108864, degreeTerms% "15773 1;15776 -\
    1;37981 -1;40271 -1;40316 -2;42843 -2;42864 -1;43504 -1;44574 -1;46337 -1;46352 -2;47133 -2;47\
    153 -1;47241 -1;44681 -1;46966 -1;47016 -2;47572 -2;47596 -1;47725 -1;47164 -1;47743 -1;47760 \
    -2;47828 -2;47840 -1;47859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15776 B17856.131;37981 B17856.149;40271 B17856.103;40316 B17856.150;42843 B17856.164;40316 B17\
    856.134;42843 B17856.181;42864 B17856.187;43504 B17856.106;44574 B17856.151;46337 B17856.182;4\
    6352 B17856.189;47133 B17856.112;46352 B17856.171;47133 B17856.113;47153 B17856.139;47241 B178\
    56.114;44681 B17856.153;46966 B17856.119;47016 B17856.154;47572 B17856.166;47016 B17856.142;47\
    572 B17856.183;47596 B17856.188;47725 B17856.122;47164 B17856.155;47743 B17856.184;47760 B1785\
    6.190;47828 B17856.128;47760 B17856.172;47828 B17856.129;47840 B17856.147;47859 B17856.130"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15773 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1651551) 67108864, degreeTerms% "15773 1;15775 \
    -1;37992 -1;40294 -1;40326 -2;42852 -2;42868 -1;43511 -1;44574 -1;46337 -1;46352 -2;47133 -2;4\
    7153 -1;47241 -1;44695 -1;47000 -1;47029 -2;47592 -2;47604 -1;47733 -1;47164 -1;47743 -1;4776\
    0 -2;47828 -2;47840 -1;47859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15775 B17856.131;37992 B17856.168;40294 B17856.107;40326 B17856.163;42852 B17856.169;40326 B17\
    856.136;42852 B17856.185;42868 B17856.137;43511 B17856.110;44574 B17856.151;46337 B17856.182;4\
    6352 B17856.189;47133 B17856.112;46352 B17856.171;47133 B17856.113;47153 B17856.139;47241 B178\
    56.114;44695 B17856.159;47000 B17856.123;47029 B17856.160;47592 B17856.170;47029 B17856.144;47\
    592 B17856.186;47604 B17856.145;47733 B17856.167;47164 B17856.155;47743 B17856.184;47760 B1785\
    6.190;47828 B17856.128;47760 B17856.172;47828 B17856.129;47840 B17856.147;47859 B17856.130"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15773 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1496131) 67108864, degreeTerms% "15773 1;15774 \
    -1;43701 -1;44546 -1;44571 -2;46181 -2;46197 -1;47305 -1;44681 -1;46966 -1;47016 -2;47572 -2;4\
    7596 -1;47725 -1;44695 -1;47000 -1;47029 -2;47592 -2;47604 -1;47733 -1;47164 -1;47743 -1;4776\
    0 -2;47828 -2;47840 -1;47859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15774 B17856.131;43701 B17856.157;44546 B17856.115;44571 B17856.158;46181 B17856.116;44571 B17\
    856.140;46181 B17856.117;46197 B17856.141;47305 B17856.165;44681 B17856.153;46966 B17856.119;4\
    7016 B17856.154;47572 B17856.166;47016 B17856.142;47572 B17856.183;47596 B17856.188;47725 B178\
    56.122;44695 B17856.159;47000 B17856.123;47029 B17856.160;47592 B17856.170;47029 B17856.144;47\
    592 B17856.186;47604 B17856.145;47733 B17856.167;47164 B17856.155;47743 B17856.184;47760 B1785\
    6.190;47828 B17856.128;47760 B17856.172;47828 B17856.129;47840 B17856.147;47859 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15779 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-431317) 16777216, degreeTerms% "15779 1;15783 -\
    1;31266 -1;34666 -2;36773 -1;40299 -2;42854 -4;43513 -2;46344 -1;47144 -2;47243 -1;44518 -1;46\
    149 -2;47299 -1;46972 -2;47576 -4;47727 -2;47751 -1;47829 -2;47860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15783 B17856.131;31266 B17856.99;34666 B17856.100;34666 B17856.101;36773 B17856.102;40299 B178\
    56.103;42854 B17856.164;42854 B17856.181;43513 B17856.106;40299 B17856.107;42854 B17856.169;42\
    854 B17856.185;43513 B17856.110;46344 B17856.182;47144 B17856.112;47144 B17856.113;47243 B1785\
    6.114;44518 B17856.115;46149 B17856.116;46149 B17856.117;47299 B17856.118;46972 B17856.119;475\
    76 B17856.166;47576 B17856.183;47727 B17856.122;46972 B17856.123;47576 B17856.170;47576 B17856\
    .186;47727 B17856.126;47751 B17856.184;47829 B17856.128;47829 B17856.129;47860 B17856.130"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15779 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-416589) 16777216, degreeTerms% "15779 1;15782 -\
    1;31288 -1;34666 -1;34682 -1;36773 -1;40339 -2;42854 -2;42870 -2;43513 -2;46361 -1;47144 -1;47\
    156 -1;47243 -1;44553 -1;46149 -1;46188 -1;47299 -1;47035 -2;47576 -2;47598 -2;47727 -2;47771 \
    -1;47829 -1;47841 -1;47860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15782 B17856.161;31288 B17856.162;34666 B17856.100;34682 B17856.133;36773 B17856.102;40339 B17\
    856.150;42854 B17856.164;42870 B17856.135;43513 B17856.106;40339 B17856.163;42854 B17856.169;4\
    2870 B17856.137;43513 B17856.110;46361 B17856.152;47144 B17856.112;47156 B17856.139;47243 B178\
    56.114;44553 B17856.158;46149 B17856.116;46188 B17856.141;47299 B17856.118;47035 B17856.154;47\
    576 B17856.166;47598 B17856.143;47727 B17856.122;47035 B17856.160;47576 B17856.170;47598 B1785\
    6.145;47727 B17856.126;47771 B17856.156;47829 B17856.128;47841 B17856.147;47860 B17856.130"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-416589) 16777216, degreeTerms% "15779 1;15782 -\
    1;31288 -1;34666 -1;34682 -1;36773 -1;40339 -2;42854 -2;42870 -2;43513 -2;46361 -1;47144 -1;47\
    156 -1;47243 -1;44553 -1;46149 -1;46188 -1;47299 -1;47035 -2;47576 -2;47598 -2;47727 -2;47771 \
    -1;47829 -1;47841 -1;47860 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15779 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (222135) 16777216, degreeTerms% "15779 1;1578\
    1 -1;38008 -1;40299 -1;40339 -2;42854 -2;42870 -1;43513 -1;44596 -1;46344 -1;46361 -2;4714\
    4 -2;47156 -1;47243 -1;44701 -1;46972 -1;47035 -2;47576 -2;47598 -1;47727 -1;47185 -1;4775\
    1 -1;47771 -2;47829 -2;47841 -1;47860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15781 B17856.148;38008 B17856.149;40299 B17856.103;40339 B17856.150;42854 B17856.164;40339 B17\
    856.134;42854 B17856.181;42870 B17856.135;43513 B17856.106;44596 B17856.151;46344 B17856.182;4\
    6361 B17856.152;47144 B17856.112;46361 B17856.138;47144 B17856.113;47156 B17856.139;47243 B178\
    56.114;44701 B17856.153;46972 B17856.119;47035 B17856.154;47576 B17856.166;47035 B17856.142;47\
    576 B17856.183;47598 B17856.143;47727 B17856.122;47185 B17856.155;47751 B17856.184;47771 B1785\
    6.156;47829 B17856.128;47771 B17856.146;47829 B17856.129;47841 B17856.147;47860 B17856.130"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (222135) 16777216, degreeTerms% "15779 1;15781 -\
    1;38008 -1;40299 -1;40339 -2;42854 -2;42870 -1;43513 -1;44596 -1;46344 -1;46361 -2;47144 -2;47\
    156 -1;47243 -1;44701 -1;46972 -1;47035 -2;47576 -2;47598 -1;47727 -1;47185 -1;47751 -1;47771 \
    -2;47829 -2;47841 -1;47860 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15779 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1296637) 33554432, degreeTerms% "15779 1;1\
    5780 -1;43680 -1;44518 -1;44553 -2;46149 -2;46188 -1;47299 -1;44701 -2;46972 -2;47035 -4;4\
    7576 -4;47598 -2;47727 -2;47185 -1;47751 -1;47771 -2;47829 -2;47841 -1;47860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15780 B17856.131;43680 B17856.157;44518 B17856.115;44553 B17856.158;46149 B17856.116;44553 B17\
    856.140;46149 B17856.117;46188 B17856.141;47299 B17856.118;44701 B17856.153;46972 B17856.119;4\
    7035 B17856.154;47576 B17856.166;47035 B17856.142;47576 B17856.183;47598 B17856.143;47727 B178\
    56.122;44701 B17856.159;46972 B17856.123;47035 B17856.160;47576 B17856.170;47035 B17856.144;47\
    576 B17856.186;47598 B17856.145;47727 B17856.126;47185 B17856.155;47751 B17856.184;47771 B1785\
    6.156;47829 B17856.128;47771 B17856.146;47829 B17856.129;47841 B17856.147;47860 B17856.130"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15784 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1204891) 67108864, degreeTerms% "15784 1;1\
    5788 -1;31270 -1;34668 -1;34671 -1;36775 -1;40306 -2;42856 -2;42862 -2;43514 -2;46350 -1;4\
    7145 -1;47147 -1;47244 -1;44522 -1;46153 -1;46157 -1;47302 -1;46979 -2;47579 -2;47585 -2;4\
    7729 -2;47756 -1;47830 -1;47832 -1;47861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15788 B17856.98;31270 B17856.99;34668 B17856.100;34671 B17856.101;36775 B17856.102;40306 B1785\
    6.103;42856 B17856.164;42862 B17856.181;43514 B17856.106;40306 B17856.107;42856 B17856.169;428\
    62 B17856.185;43514 B17856.110;46350 B17856.182;47145 B17856.112;47147 B17856.113;47244 B17856\
    .114;44522 B17856.115;46153 B17856.116;46157 B17856.117;47302 B17856.118;46979 B17856.119;4757\
    9 B17856.166;47585 B17856.183;47729 B17856.122;46979 B17856.123;47579 B17856.170;47585 B17856.\
    186;47729 B17856.126;47756 B17856.184;47830 B17856.128;47832 B17856.129;47861 B17856.130"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1204891) 67108864, degreeTerms% "15784 1;1\
    5788 -1;31270 -1;34668 -1;34671 -1;36775 -1;40306 -2;42856 -2;42862 -2;43514 -2;46350 -1;4\
    7145 -1;47147 -1;47244 -1;44522 -1;46153 -1;46157 -1;47302 -1;46979 -2;47579 -2;47585 -2;4\
    7729 -2;47756 -1;47830 -1;47832 -1;47861 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15784 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1908613) 67108864, degreeTerms% "15784 1;1\
    5787 -1;31289 -1;34671 -2;36775 -1;40340 -2;42862 -4;43514 -2;46362 -1;47147 -2;47244 -1;4\
    4554 -1;46157 -2;47302 -1;47036 -2;47585 -4;47729 -2;47772 -1;47832 -2;47861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15787 B17856.131;31289 B17856.132;34671 B17856.101;34671 B17856.133;36775 B17856.102;40340 B17\
    856.134;42862 B17856.181;42862 B17856.187;43514 B17856.106;40340 B17856.136;42862 B17856.185;4\
    2862 B17856.198;43514 B17856.110;46362 B17856.138;47147 B17856.113;47147 B17856.139;47244 B178\
    56.114;44554 B17856.140;46157 B17856.117;46157 B17856.141;47302 B17856.118;47036 B17856.142;47\
    585 B17856.183;47585 B17856.188;47729 B17856.122;47036 B17856.144;47585 B17856.186;47585 B1785\
    6.202;47729 B17856.126;47772 B17856.146;47832 B17856.129;47832 B17856.147;47861 B17856.130"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15784 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1479849) 67108864, degreeTerms% "15784 1;1\
    5786 -1;38009 -1;40306 -2;42856 -1;40340 -1;42862 -2;43514 -1;44597 -1;46350 -2;47145 -1;4\
    6362 -1;47147 -2;47244 -1;44702 -1;46979 -2;47579 -1;47036 -1;47585 -2;47729 -1;47186 -1;4\
    7756 -2;47830 -1;47772 -1;47832 -2;47861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15786 B17856.148;38009 B17856.149;40306 B17856.103;40306 B17856.150;42856 B17856.164;40340 B17\
    856.134;42862 B17856.181;42862 B17856.187;43514 B17856.106;44597 B17856.151;46350 B17856.182;4\
    6350 B17856.189;47145 B17856.112;46362 B17856.138;47147 B17856.113;47147 B17856.139;47244 B178\
    56.114;44702 B17856.153;46979 B17856.119;46979 B17856.154;47579 B17856.166;47036 B17856.142;47\
    585 B17856.183;47585 B17856.188;47729 B17856.122;47186 B17856.155;47756 B17856.184;47756 B1785\
    6.190;47830 B17856.128;47772 B17856.146;47832 B17856.129;47832 B17856.147;47861 B17856.130"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18032


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15784 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1479849) 67108864, degreeTerms% "15784 1;15786 \
    -1;38009 -1;40306 -2;42856 -1;40340 -1;42862 -2;43514 -1;44597 -1;46350 -2;47145 -1;46362 -1;4\
    7147 -2;47244 -1;44702 -1;46979 -2;47579 -1;47036 -1;47585 -2;47729 -1;47186 -1;47756 -2;4783\
    0 -1;47772 -1;47832 -2;47861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15786 B17856.148;38009 B17856.149;40306 B17856.103;40306 B17856.150;42856 B17856.164;40340 B17\
    856.134;42862 B17856.181;42862 B17856.187;43514 B17856.106;44597 B17856.151;46350 B17856.182;4\
    6350 B17856.189;47145 B17856.112;46362 B17856.138;47147 B17856.113;47147 B17856.139;47244 B178\
    56.114;44702 B17856.153;46979 B17856.119;46979 B17856.154;47579 B17856.166;47036 B17856.142;47\
    585 B17856.183;47585 B17856.188;47729 B17856.122;47186 B17856.155;47756 B17856.184;47756 B1785\
    6.190;47830 B17856.128;47772 B17856.146;47832 B17856.129;47832 B17856.147;47861 B17856.130"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15784 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2068479) 67108864, degreeTerms% "15784 1;15785 \
    -1;43681 -1;44522 -2;46153 -1;44554 -1;46157 -2;47302 -1;44702 -2;46979 -4;47579 -2;47036 -2;4\
    7585 -4;47729 -2;47186 -1;47756 -2;47830 -1;47772 -1;47832 -2;47861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15785 B17856.131;43681 B17856.157;44522 B17856.115;44522 B17856.158;46153 B17856.116;44554 B17\
    856.140;46157 B17856.117;46157 B17856.141;47302 B17856.118;44702 B17856.153;46979 B17856.119;4\
    6979 B17856.154;47579 B17856.166;47036 B17856.142;47585 B17856.183;47585 B17856.188;47729 B178\
    56.122;44702 B17856.159;46979 B17856.123;46979 B17856.160;47579 B17856.170;47036 B17856.144;47\
    585 B17856.186;47585 B17856.202;47729 B17856.126;47186 B17856.155;47756 B17856.184;47756 B1785\
    6.190;47830 B17856.128;47772 B17856.146;47832 B17856.129;47832 B17856.147;47861 B17856.130"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15789 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1903265) 67108864, degreeTerms% "15789 1;15793 \
    -1;31271 -1;34672 -2;36777 -1;40302 -2;42859 -4;43515 -2;46346 -1;47148 -2;47245 -1;44526 -1;4\
    6160 -2;47306 -1;46977 -2;47584 -4;47732 -2;47753 -1;47833 -2;47862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15793 B17856.131;31271 B17856.99;34672 B17856.100;34672 B17856.101;36777 B17856.102;40302 B178\
    56.103;42859 B17856.164;42859 B17856.181;43515 B17856.106;40302 B17856.107;42859 B17856.169;42\
    859 B17856.185;43515 B17856.110;46346 B17856.182;47148 B17856.112;47148 B17856.113;47245 B1785\
    6.114;44526 B17856.115;46160 B17856.116;46160 B17856.117;47306 B17856.118;46977 B17856.119;475\
    84 B17856.166;47584 B17856.183;47732 B17856.122;46977 B17856.123;47584 B17856.170;47584 B17856\
    .186;47732 B17856.126;47753 B17856.184;47833 B17856.128;47833 B17856.129;47862 B17856.130"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15789 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-867511) 67108864, degreeTerms% "15789 1;15792 -\
    1;31290 -1;34672 -1;34683 -1;36777 -1;40327 -2;42859 -2;42869 -2;43515 -2;46355 -1;47148 -1;47\
    157 -1;47245 -1;44559 -1;46160 -1;46191 -1;47306 -1;47026 -2;47584 -2;47601 -2;47732 -2;47762 \
    -1;47833 -1;47843 -1;47862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15792 B17856.161;31290 B17856.162;34672 B17856.100;34683 B17856.133;36777 B17856.102;40327 B17\
    856.150;42859 B17856.164;42869 B17856.187;43515 B17856.106;40327 B17856.163;42859 B17856.169;4\
    2869 B17856.198;43515 B17856.110;46355 B17856.189;47148 B17856.112;47157 B17856.139;47245 B178\
    56.114;44559 B17856.158;46160 B17856.116;46191 B17856.141;47306 B17856.118;47026 B17856.154;47\
    584 B17856.166;47601 B17856.143;47732 B17856.122;47026 B17856.160;47584 B17856.170;47601 B1785\
    6.145;47732 B17856.126;47762 B17856.190;47833 B17856.128;47843 B17856.147;47862 B17856.130"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-867511) 67108864, degreeTerms% "15789 1;15792 -\
    1;31290 -1;34672 -1;34683 -1;36777 -1;40327 -2;42859 -2;42869 -2;43515 -2;46355 -1;47148 -1;47\
    157 -1;47245 -1;44559 -1;46160 -1;46191 -1;47306 -1;47026 -2;47584 -2;47601 -2;47732 -2;47762 \
    -1;47833 -1;47843 -1;47862 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15789 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-104835) 8388608, degreeTerms% "15789 1;1579\
    1 -1;37993 -1;40302 -1;40327 -2;42859 -2;42869 -1;43515 -1;44577 -1;46346 -1;46355 -2;4714\
    8 -2;47157 -1;47245 -1;44692 -1;46977 -1;47026 -2;47584 -2;47601 -1;47732 -1;47166 -1;4775\
    3 -1;47762 -2;47833 -2;47843 -1;47862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15791 B17856.148;37993 B17856.149;40302 B17856.103;40327 B17856.150;42859 B17856.164;40327 B17\
    856.134;42859 B17856.181;42869 B17856.187;43515 B17856.106;44577 B17856.151;46346 B17856.182;4\
    6355 B17856.189;47148 B17856.112;46355 B17856.171;47148 B17856.113;47157 B17856.139;47245 B178\
    56.114;44692 B17856.153;46977 B17856.119;47026 B17856.154;47584 B17856.166;47026 B17856.142;47\
    584 B17856.183;47601 B17856.143;47732 B17856.122;47166 B17856.155;47753 B17856.184;47762 B1785\
    6.190;47833 B17856.128;47762 B17856.172;47833 B17856.129;47843 B17856.147;47862 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-104835) 8388608, degreeTerms% "15789 1;1579\
    1 -1;37993 -1;40302 -1;40327 -2;42859 -2;42869 -1;43515 -1;44577 -1;46346 -1;46355 -2;4714\
    8 -2;47157 -1;47245 -1;44692 -1;46977 -1;47026 -2;47584 -2;47601 -1;47732 -1;47166 -1;4775\
    3 -1;47762 -2;47833 -2;47843 -1;47862 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15789 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-315785) 33554432, degreeTerms% "15789 1;15790 -\
    1;43687 -1;44526 -1;44559 -2;46160 -2;46191 -1;47306 -1;44692 -2;46977 -2;47026 -4;47584 -4;47\
    601 -2;47732 -2;47166 -1;47753 -1;47762 -2;47833 -2;47843 -1;47862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15790 B17856.131;43687 B17856.157;44526 B17856.115;44559 B17856.158;46160 B17856.116;44559 B17\
    856.140;46160 B17856.117;46191 B17856.141;47306 B17856.118;44692 B17856.153;46977 B17856.119;4\
    7026 B17856.154;47584 B17856.166;47026 B17856.142;47584 B17856.183;47601 B17856.143;47732 B178\
    56.122;44692 B17856.159;46977 B17856.123;47026 B17856.160;47584 B17856.170;47026 B17856.144;47\
    584 B17856.186;47601 B17856.145;47732 B17856.126;47166 B17856.155;47753 B17856.184;47762 B1785\
    6.190;47833 B17856.128;47762 B17856.172;47833 B17856.129;47843 B17856.147;47862 B17856.130"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15794 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-822923) 33554432, degreeTerms% "15794 1;15797 -\
    1;31291 -1;34684 -2;36778 -1;40323 -2;42866 -4;43516 -2;46351 -1;47159 -2;47246 -1;44572 -1;46\
    198 -2;47307 -1;47024 -2;47603 -4;47736 -2;47759 -1;47844 -2;47863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15797 B17856.211;31291 B17856.99;34684 B17856.100;34684 B17856.101;36778 B17856.102;40323 B178\
    56.103;42866 B17856.164;42866 B17856.181;43516 B17856.106;40323 B17856.107;42866 B17856.169;42\
    866 B17856.185;43516 B17856.110;46351 B17856.182;47159 B17856.112;47159 B17856.113;47246 B1785\
    6.114;44572 B17856.115;46198 B17856.116;46198 B17856.117;47307 B17856.165;47024 B17856.119;476\
    03 B17856.166;47603 B17856.183;47736 B17856.122;47024 B17856.123;47603 B17856.170;47603 B17856\
    .186;47736 B17856.126;47759 B17856.184;47844 B17856.128;47844 B17856.129;47863 B17856.130"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-822923) 33554432, degreeTerms% "15794 1;15797 -\
    1;31291 -1;34684 -2;36778 -1;40323 -2;42866 -4;43516 -2;46351 -1;47159 -2;47246 -1;44572 -1;46\
    198 -2;47307 -1;47024 -2;47603 -4;47736 -2;47759 -1;47844 -2;47863 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-822923) 33554432, degreeTerms% "15794 1;15797 \
    -1;31291 -1;34684 -2;36778 -1;40323 -2;42866 -4;43516 -2;46351 -1;47159 -2;47246 -1;44572 -1;4\
    6198 -2;47307 -1;47024 -2;47603 -4;47736 -2;47759 -1;47844 -2;47863 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15794 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1113825) 67108864, degreeTerms% "15794 1;1\
    5796 -1;37989 -1;40323 -3;42866 -3;43516 -1;44573 -1;46351 -3;47159 -3;47246 -1;44690 -1;4\
    7024 -3;47603 -3;47736 -1;47163 -1;47759 -3;47844 -3;47863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15796 B17856.148;37989 B17856.149;40323 B17856.103;40323 B17856.150;42866 B17856.164;40323 B17\
    856.134;42866 B17856.181;42866 B17856.187;43516 B17856.106;44573 B17856.151;46351 B17856.182;4\
    6351 B17856.189;47159 B17856.112;46351 B17856.171;47159 B17856.113;47159 B17856.139;47246 B178\
    56.114;44690 B17856.153;47024 B17856.119;47024 B17856.154;47603 B17856.166;47024 B17856.142;47\
    603 B17856.183;47603 B17856.188;47736 B17856.122;47163 B17856.155;47759 B17856.184;47759 B1785\
    6.190;47844 B17856.128;47759 B17856.172;47844 B17856.129;47844 B17856.147;47863 B17856.130"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1113825) 67108864, degreeTerms% "15794 1;1\
    5796 -1;37989 -1;40323 -3;42866 -3;43516 -1;44573 -1;46351 -3;47159 -3;47246 -1;44690 -1;4\
    7024 -3;47603 -3;47736 -1;47163 -1;47759 -3;47844 -3;47863 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15794 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-823185) 33554432, degreeTerms% "15794 1;15795 \
    -1;43702 -1;44572 -3;46198 -3;47307 -1;44690 -2;47024 -6;47603 -6;47736 -2;47163 -1;47759 -3;4\
    7844 -3;47863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15795 B17856.131;43702 B17856.157;44572 B17856.115;44572 B17856.158;46198 B17856.116;44572 B17\
    856.140;46198 B17856.117;46198 B17856.141;47307 B17856.165;44690 B17856.153;47024 B17856.119;4\
    7024 B17856.154;47603 B17856.166;47024 B17856.142;47603 B17856.183;47603 B17856.188;47736 B178\
    56.122;44690 B17856.159;47024 B17856.123;47024 B17856.160;47603 B17856.170;47024 B17856.144;47\
    603 B17856.186;47603 B17856.202;47736 B17856.126;47163 B17856.155;47759 B17856.184;47759 B1785\
    6.190;47844 B17856.128;47759 B17856.172;47844 B17856.129;47844 B17856.147;47863 B17856.130"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15798 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-773879) 67108864, degreeTerms% "15798 1;15801 \
    -1;36964 -1;37816 -1;40656 -1;43269 -2;40662 -1;43280 -1;43602 -1;40671 -2;43289 -2;46574 -2;4\
    7505 -4;46583 -2;47521 -2;47776 -2;43305 -1;43607 -1;47539 -1;47784 -2;47543 -1;47794 -1;4787\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15801 B17856.212;36964 B17856.213;37816 B17856.214;40656 B17856.215;43269 B17856.216;40662 B17\
    856.217;43280 B17856.218;43269 B17856.219;43602 B17856.220;40671 B17856.221;43289 B17856.222;4\
    6574 B17856.223;47505 B17856.224;46583 B17856.225;47521 B17856.226;47505 B17856.227;47776 B178\
    56.228;40671 B17856.229;43289 B17856.230;46574 B17856.231;47505 B17856.232;46583 B17856.233;47\
    521 B17856.234;47505 B17856.235;47776 B17856.236;43305 B17856.237;43607 B17856.238;47539 B1785\
    6.239;47784 B17856.240;47543 B17856.241;47794 B17856.242;47784 B17856.243;47870 B17856.244"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15798 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-582085) 67108864, degreeTerms% "15798 1;15800 \
    -1;36976 -1;37816 -1;40662 -1;43269 -1;40687 -1;43280 -2;43602 -1;40689 -2;43289 -2;46583 -2;4\
    7505 -2;46598 -2;47521 -4;47776 -2;43312 -1;43607 -1;47543 -1;47784 -1;47551 -1;47794 -2;4787\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15800 B17856.212;36976 B17856.245;37816 B17856.214;40662 B17856.246;43269 B17856.216;40687 B17\
    856.247;43280 B17856.218;43280 B17856.248;43602 B17856.220;40689 B17856.249;43289 B17856.222;4\
    6583 B17856.250;47505 B17856.224;46598 B17856.251;47521 B17856.226;47521 B17856.252;47776 B178\
    56.228;40689 B17856.253;43289 B17856.230;46583 B17856.254;47505 B17856.232;46598 B17856.255;47\
    521 B17856.234;47521 B17856.256;47776 B17856.236;43312 B17856.257;43607 B17856.238;47543 B1785\
    6.258;47784 B17856.240;47551 B17856.259;47794 B17856.242;47794 B17856.260;47870 B17856.244"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18032
end
end
end

/- ENReplay.Batches.Degree.B0282 -/
section
/- ENReplay.Batches.Degree.B0282 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows18048


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15798 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-773879) 67108864, degreeTerms% "15798 1;15801 -\
    1;36964 -1;40656 -1;40662 -1;43269 -2;37816 -1;43280 -1;43602 -1;40671 -2;46574 -2;46583 -2;47\
    505 -4;43289 -2;47521 -2;47776 -2;43305 -1;47539 -1;47543 -1;47784 -2;43607 -1;47794 -1;47870 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15801 B18048.0;36964 B18048.1;37816 B18048.2;40656 B18048.3;43269 B18048.4;40662 B18048.5;4328\
    0 B18048.6;43269 B18048.7;43602 B18048.8;40671 B18048.9;43289 B18048.10;46574 B18048.11;47505 \
    B18048.12;46583 B18048.13;47521 B18048.14;47505 B18048.15;47776 B18048.16;40671 B18048.17;4328\
    9 B18048.18;46574 B18048.19;47505 B18048.20;46583 B18048.21;47521 B18048.22;47505 B18048.23;47\
    776 B18048.24;43305 B18048.25;43607 B18048.26;47539 B18048.27;47784 B18048.28;47543 B18048.29;\
    47794 B18048.30;47784 B18048.31;47870 B18048.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15798 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-582085) 67108864, degreeTerms% "15798 1;15800 -\
    1;36976 -1;40662 -1;40687 -1;43280 -2;37816 -1;43269 -1;43602 -1;40689 -2;46583 -2;46598 -2;47\
    521 -4;43289 -2;47505 -2;47776 -2;43312 -1;47543 -1;47551 -1;47794 -2;43607 -1;47784 -1;47870 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15800 B18048.0;36976 B18048.33;37816 B18048.2;40662 B18048.34;43269 B18048.4;40687 B18048\
      .35;43280 B18048.6;43280 B18048.36;43602 B18048.8;40689 B18048.37;43289 B18048.10;46583 \
      B18048.38;47505 B18048.12;46598 B18048.39;47521 B18048.14;47521 B18048.40;47776 B18048.1\
      6;40689 B18048.41;43289 B18048.18;46583 B18048.42;47505 B18048.20;46598 B18048.43;47521 \
      B18048.22;47521 B18048.44;47776 B18048.24;43312 B18048.45;43607 B18048.26;47543 B18048.4\
      6;47784 B18048.28;47551 B18048.47;47794 B18048.30;47794 B18048.48;47870 B18048.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15798 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1146457) 67108864, degreeTerms% "15798 1;15799 \
    -1;36981 -1;40671 -2;40689 -2;43289 -2;46574 -1;46583 -2;47505 -2;46598 -1;47521 -2;47776 -1;3\
    7829 -1;43305 -2;43312 -2;43607 -2;47539 -1;47543 -2;47784 -2;47551 -1;47794 -2;47870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15799 B18048.49;36981 B18048.50;40671 B18048.9;40689 B18048.37;43289 B18048.10;40671 B180\
      48.51;46574 B18048.11;46583 B18048.38;47505 B18048.12;40689 B18048.52;46583 B18048.13;46\
      598 B18048.39;47521 B18048.14;43289 B18048.53;47505 B18048.15;47521 B18048.40;47776 B180\
      48.16;37829 B18048.54;43305 B18048.25;43312 B18048.45;43607 B18048.26;43305 B18048.55;47\
      539 B18048.27;47543 B18048.46;47784 B18048.28;43312 B18048.56;47543 B18048.29;47551 B180\
      48.47;47794 B18048.30;43607 B18048.57;47784 B18048.31;47794 B18048.48;47870 B18048.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1146457) 67108864, degreeTerms% "15798 1;15799 \
    -1;36981 -1;40671 -2;40689 -2;43289 -2;46574 -1;46583 -2;47505 -2;46598 -1;47521 -2;47776 -1;3\
    7829 -1;43305 -2;43312 -2;43607 -2;47539 -1;47543 -2;47784 -2;47551 -1;47794 -2;47870 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15802 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-505571) 16777216, degreeTerms% "15802 1;15806 -\
    1;36965 -1;37817 -1;40657 -2;43270 -2;43273 -1;43603 -1;40672 -2;43290 -2;46576 -4;47507 -4;47\
    510 -2;47777 -2;43306 -1;43608 -1;47540 -2;47786 -2;47787 -1;47871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15806 B18048.58;36965 B18048.1;37817 B18048.2;40657 B18048.3;43270 B18048.4;40657 B18048.5;432\
    70 B18048.6;43273 B18048.7;43603 B18048.8;40672 B18048.9;43290 B18048.10;46576 B18048.11;4750\
    7 B18048.12;46576 B18048.13;47507 B18048.14;47510 B18048.15;47777 B18048.16;40672 B18048.17;43\
    290 B18048.18;46576 B18048.19;47507 B18048.20;46576 B18048.21;47507 B18048.22;47510 B18048.23;\
    47777 B18048.24;43306 B18048.25;43608 B18048.26;47540 B18048.27;47786 B18048.28;47540 B18048.2\
    9;47786 B18048.30;47787 B18048.31;47871 B18048.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15802 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1079219) 33554432, degreeTerms% "15802 1;15805 \
    -1;36977 -1;37817 -1;40668 -2;43270 -2;43283 -1;43603 -1;40690 -2;43290 -2;46591 -4;47507 -4;4\
    7524 -2;47777 -2;43313 -1;43608 -1;47547 -2;47786 -2;47795 -1;47871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15805 B18048.58;36977 B18048.33;37817 B18048.2;40668 B18048.34;43270 B18048.4;40668 B18048.59;\
    43270 B18048.6;43283 B18048.36;43603 B18048.8;40690 B18048.37;43290 B18048.10;46591 B18048.38;\
    47507 B18048.12;46591 B18048.60;47507 B18048.14;47524 B18048.40;47777 B18048.16;40690 B18048.4\
    1;43290 B18048.18;46591 B18048.42;47507 B18048.20;46591 B18048.61;47507 B18048.22;47524 B18048\
    .44;47777 B18048.24;43313 B18048.45;43608 B18048.26;47547 B18048.46;47786 B18048.28;47547 B180\
    48.62;47786 B18048.30;47795 B18048.48;47871 B18048.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15802 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-105823) 8388608, degreeTerms% "15802 1;1580\
    4 -1;36968 -1;40657 -1;40668 -1;43270 -1;37820 -1;43273 -1;43283 -1;43603 -1;40678 -2;4657\
    6 -2;46591 -2;47507 -2;43292 -2;47510 -2;47524 -2;47777 -2;43308 -1;47540 -1;47547 -1;4778\
    6 -1;43609 -1;47787 -1;47795 -1;47871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15804 B18048.63;36968 B18048.64;40657 B18048.3;40668 B18048.34;43270 B18048.4;37820 B18048.65;\
    43273 B18048.7;43283 B18048.36;43603 B18048.8;40678 B18048.51;46576 B18048.11;46591 B18048.38;\
    47507 B18048.12;43292 B18048.53;47510 B18048.15;47524 B18048.40;47777 B18048.16;40678 B18048.6\
    6;46576 B18048.19;46591 B18048.42;47507 B18048.20;43292 B18048.67;47510 B18048.23;47524 B18048\
    .44;47777 B18048.24;43308 B18048.55;47540 B18048.27;47547 B18048.46;47786 B18048.28;43609 B180\
    48.57;47787 B18048.31;47795 B18048.48;47871 B18048.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-105823) 8388608, degreeTerms% "15802 1;1580\
    4 -1;36968 -1;40657 -1;40668 -1;43270 -1;37820 -1;43273 -1;43283 -1;43603 -1;40678 -2;4657\
    6 -2;46591 -2;47507 -2;43292 -2;47510 -2;47524 -2;47777 -2;43308 -1;47540 -1;47547 -1;4778\
    6 -1;43609 -1;47787 -1;47795 -1;47871 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15802 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-222719) 16777216, degreeTerms% "15802 1;15803 -\
    1;36982 -1;40672 -1;40690 -1;43290 -1;40678 -2;46576 -2;46591 -2;47507 -2;43292 -1;47510 -1;47\
    524 -1;47777 -1;37830 -1;43306 -1;43313 -1;43608 -1;43308 -2;47540 -2;47547 -2;47786 -2;43609 \
    -1;47787 -1;47795 -1;47871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15803 B18048.49;36982 B18048.50;40672 B18048.9;40690 B18048.37;43290 B18048.10;40678 B180\
      48.51;46576 B18048.11;46591 B18048.38;47507 B18048.12;40678 B18048.52;46576 B18048.13;46\
      591 B18048.60;47507 B18048.14;43292 B18048.53;47510 B18048.15;47524 B18048.40;47777 B180\
      48.16;37830 B18048.54;43306 B18048.25;43313 B18048.45;43608 B18048.26;43308 B18048.55;47\
      540 B18048.27;47547 B18048.46;47786 B18048.28;43308 B18048.56;47540 B18048.29;47547 B180\
      48.62;47786 B18048.30;43609 B18048.57;47787 B18048.31;47795 B18048.48;47871 B18048.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-222719) 16777216, degreeTerms% "15802 1;15803 -\
    1;36982 -1;40672 -1;40690 -1;43290 -1;40678 -2;46576 -2;46591 -2;47507 -2;43292 -1;47510 -1;47\
    524 -1;47777 -1;37830 -1;43306 -1;43313 -1;43608 -1;43308 -2;47540 -2;47547 -2;47786 -2;43609 \
    -1;47787 -1;47795 -1;47871 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15807 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-445025) 67108864, degreeTerms% "15807 1;15811 \
    -1;36966 -1;37818 -1;40658 -2;43271 -2;40663 -2;43281 -2;43277 -2;43604 -2;46575 -1;47506 -1;4\
    6577 -2;47508 -2;47515 -2;47778 -2;46584 -1;47522 -1;47516 -2;47779 -2;47790 -1;47872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15811 B18048.58;36966 B18048.1;37818 B18048.2;40658 B18048.3;43271 B18048.4;40663 B18048.5;432\
    81 B18048.6;43277 B18048.7;43604 B18048.8;40658 B18048.9;43271 B18048.10;46575 B18048.11;4750\
    6 B18048.12;46577 B18048.68;47508 B18048.69;47515 B18048.15;47778 B18048.16;40663 B18048.17;43\
    281 B18048.18;46577 B18048.19;47508 B18048.20;46584 B18048.21;47522 B18048.22;47516 B18048.23;\
    47779 B18048.24;43277 B18048.25;43604 B18048.26;47515 B18048.27;47778 B18048.28;47516 B18048.2\
    9;47779 B18048.30;47790 B18048.31;47872 B18048.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15807 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-129571) 8388608, degreeTerms% "15807 1;15810 -\
    1;36978 -1;37818 -1;40670 -2;43271 -2;40688 -2;43281 -2;43288 -2;43604 -2;46589 -1;47506 -1;46\
    593 -2;47508 -2;47530 -2;47778 -2;46599 -1;47522 -1;47532 -2;47779 -2;47796 -1;47872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15810 B18048.58;36978 B18048.33;37818 B18048.2;40670 B18048.34;43271 B18048.4;40688 B18048.35;\
    43281 B18048.6;43288 B18048.36;43604 B18048.8;40670 B18048.70;43271 B18048.10;46589 B18048.38;\
    47506 B18048.12;46593 B18048.71;47508 B18048.69;47530 B18048.40;47778 B18048.16;40688 B18048.4\
    1;43281 B18048.18;46593 B18048.42;47508 B18048.20;46599 B18048.43;47522 B18048.22;47532 B18048\
    .44;47779 B18048.24;43288 B18048.45;43604 B18048.26;47530 B18048.72;47778 B18048.28;47532 B180\
    48.47;47779 B18048.30;47796 B18048.48;47872 B18048.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15807 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-765583) 67108864, degreeTerms% "15807 1;15809 \
    -1;36971 -1;40658 -1;40670 -1;43271 -1;37824 -1;43277 -1;43288 -1;43604 -1;40674 -1;46575 -1;4\
    6589 -1;47506 -1;43295 -2;47515 -2;47530 -2;47778 -2;40680 -1;46577 -1;46593 -1;47508 -1;4329\
    8 -1;47516 -1;47532 -1;47779 -1;43611 -1;47790 -1;47796 -1;47872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15809 B18048.73;36971 B18048.64;40658 B18048.3;40670 B18048.34;43271 B18048.4;37824 B18048.65;\
    43277 B18048.7;43288 B18048.36;43604 B18048.8;40674 B18048.51;46575 B18048.11;46589 B18048.38;\
    47506 B18048.12;43295 B18048.53;47515 B18048.15;47530 B18048.40;47778 B18048.16;40680 B18048.6\
    6;46577 B18048.19;46593 B18048.42;47508 B18048.20;43298 B18048.67;47516 B18048.23;47532 B18048\
    .44;47779 B18048.24;43295 B18048.55;47515 B18048.27;47530 B18048.72;47778 B18048.28;43611 B180\
    48.57;47790 B18048.31;47796 B18048.48;47872 B18048.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15807 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-47247) 8388608, degreeTerms% "15807 1;1580\
    8 -1;36979 -1;40663 -1;40688 -1;43281 -1;37824 -1;43277 -1;43288 -1;43604 -1;40680 -1;4657\
    7 -1;46593 -1;47508 -1;43295 -1;47515 -1;47530 -1;47778 -1;40691 -1;46584 -1;46599 -1;4752\
    2 -1;43298 -2;47516 -2;47532 -2;47779 -2;43611 -1;47790 -1;47796 -1;47872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15808 B18048.73;36979 B18048.74;40663 B18048.5;40688 B18048.35;43281 B18048.6;37824 B18048.65;\
    43277 B18048.7;43288 B18048.36;43604 B18048.8;40680 B18048.75;46577 B18048.68;46593 B18048.71;\
    47508 B18048.69;43295 B18048.53;47515 B18048.15;47530 B18048.40;47778 B18048.16;40691 B18048.7\
    6;46584 B18048.21;46599 B18048.43;47522 B18048.22;43298 B18048.67;47516 B18048.23;47532 B18048\
    .44;47779 B18048.24;43298 B18048.56;47516 B18048.29;47532 B18048.47;47779 B18048.30;43611 B180\
    48.57;47790 B18048.31;47796 B18048.48;47872 B18048.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15807 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-765583) 67108864, degreeTerms% "15807 1;15809 \
    -1;36971 -1;40658 -1;40670 -1;43271 -1;40674 -1;46575 -1;46589 -1;47506 -1;40680 -1;46577 -1;4\
    6593 -1;47508 -1;43295 -2;47515 -2;47530 -2;47778 -2;37824 -1;43277 -1;43288 -1;43604 -1;4329\
    8 -1;47516 -1;47532 -1;47779 -1;43611 -1;47790 -1;47796 -1;47872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15809 B18048.73;36971 B18048.64;40658 B18048.3;40670 B18048.34;43271 B18048.4;37824 B18048.65;\
    43277 B18048.7;43288 B18048.36;43604 B18048.8;40674 B18048.51;46575 B18048.11;46589 B18048.38;\
    47506 B18048.12;43295 B18048.53;47515 B18048.15;47530 B18048.40;47778 B18048.16;40680 B18048.6\
    6;46577 B18048.19;46593 B18048.42;47508 B18048.20;43298 B18048.67;47516 B18048.23;47532 B18048\
    .44;47779 B18048.24;43295 B18048.55;47515 B18048.27;47530 B18048.72;47778 B18048.28;43611 B180\
    48.57;47790 B18048.31;47796 B18048.48;47872 B18048.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15807 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-47247) 8388608, degreeTerms% "15807 1;1580\
    8 -1;36979 -1;40663 -1;40688 -1;43281 -1;40680 -1;46577 -1;46593 -1;47508 -1;40691 -1;4658\
    4 -1;46599 -1;47522 -1;43298 -2;47516 -2;47532 -2;47779 -2;37824 -1;43277 -1;43288 -1;4360\
    4 -1;43295 -1;47515 -1;47530 -1;47778 -1;43611 -1;47790 -1;47796 -1;47872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15808 B18048.73;36979 B18048.74;40663 B18048.5;40688 B18048.35;43281 B18048.6;37824 B18048.65;\
    43277 B18048.7;43288 B18048.36;43604 B18048.8;40680 B18048.75;46577 B18048.68;46593 B18048.71;\
    47508 B18048.69;43295 B18048.53;47515 B18048.15;47530 B18048.40;47778 B18048.16;40691 B18048.7\
    6;46584 B18048.21;46599 B18048.43;47522 B18048.22;43298 B18048.67;47516 B18048.23;47532 B18048\
    .44;47779 B18048.24;43298 B18048.56;47516 B18048.29;47532 B18048.47;47779 B18048.30;43611 B180\
    48.57;47790 B18048.31;47796 B18048.48;47872 B18048.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18064


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15812 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-80705) 67108864, degreeTerms% "15812 1;1581\
    4 -1;36969 -1;37821 -1;40660 -1;43274 -3;40665 -1;43605 -1;40679 -2;43293 -2;46581 -2;4751\
    2 -6;46586 -2;47780 -2;43309 -1;43610 -1;47542 -1;47789 -3;47545 -1;47873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15814 B18048.77;36969 B18048.1;37821 B18048.2;40660 B18048.3;43274 B18048.4;40665 B18048.5;432\
    74 B18048.78;43274 B18048.7;43605 B18048.8;40679 B18048.9;43293 B18048.10;46581 B18048.11;4751\
    2 B18048.12;46586 B18048.13;47512 B18048.79;47512 B18048.15;47780 B18048.16;40679 B18048.17;43\
    293 B18048.18;46581 B18048.19;47512 B18048.20;46586 B18048.21;47512 B18048.80;47512 B18048.23;\
    47780 B18048.24;43309 B18048.25;43610 B18048.26;47542 B18048.27;47789 B18048.28;47545 B18048.2\
    9;47789 B18048.81;47789 B18048.31;47873 B18048.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15812 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-80705) 67108864, degreeTerms% "15812 1;1581\
    4 -1;36969 -1;37821 -1;40665 -1;43274 -3;40660 -1;43605 -1;40679 -2;43293 -2;46586 -2;4751\
    2 -6;46581 -2;47780 -2;43309 -1;43610 -1;47545 -1;47789 -3;47542 -1;47873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15814 B18048.77;36969 B18048.1;37821 B18048.2;40660 B18048.3;43274 B18048.4;40665 B18048.5;432\
    74 B18048.78;43274 B18048.7;43605 B18048.8;40679 B18048.9;43293 B18048.10;46581 B18048.11;4751\
    2 B18048.12;46586 B18048.13;47512 B18048.79;47512 B18048.15;47780 B18048.16;40679 B18048.17;43\
    293 B18048.18;46581 B18048.19;47512 B18048.20;46586 B18048.21;47512 B18048.80;47512 B18048.23;\
    47780 B18048.24;43309 B18048.25;43610 B18048.26;47542 B18048.27;47789 B18048.28;47545 B18048.2\
    9;47789 B18048.81;47789 B18048.31;47873 B18048.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15812 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-80705) 67108864, degreeTerms% "15812 1;1581\
    4 -1;36969 -1;40660 -1;40665 -1;43274 -3;37821 -1;43605 -1;40679 -2;46581 -2;46586 -2;4751\
    2 -6;43293 -2;47780 -2;43309 -1;47542 -1;47545 -1;47789 -3;43610 -1;47873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15814 B18048.77;36969 B18048.1;37821 B18048.2;40660 B18048.3;43274 B18048.4;40665 B18048.5;432\
    74 B18048.78;43274 B18048.7;43605 B18048.8;40679 B18048.9;43293 B18048.10;46581 B18048.11;4751\
    2 B18048.12;46586 B18048.13;47512 B18048.79;47512 B18048.15;47780 B18048.16;40679 B18048.17;43\
    293 B18048.18;46581 B18048.19;47512 B18048.20;46586 B18048.21;47512 B18048.80;47512 B18048.23;\
    47780 B18048.24;43309 B18048.25;43610 B18048.26;47542 B18048.27;47789 B18048.28;47545 B18048.2\
    9;47789 B18048.81;47789 B18048.31;47873 B18048.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15812 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-80705) 67108864, degreeTerms% "15812 1;1581\
    4 -1;36969 -1;40665 -1;40660 -1;43274 -3;37821 -1;43605 -1;40679 -2;46586 -2;46581 -2;4751\
    2 -6;43293 -2;47780 -2;43309 -1;47545 -1;47542 -1;47789 -3;43610 -1;47873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15814 B18048.77;36969 B18048.1;37821 B18048.2;40660 B18048.3;43274 B18048.4;40665 B18048.5;432\
    74 B18048.78;43274 B18048.7;43605 B18048.8;40679 B18048.9;43293 B18048.10;46581 B18048.11;4751\
    2 B18048.12;46586 B18048.13;47512 B18048.79;47512 B18048.15;47780 B18048.16;40679 B18048.17;43\
    293 B18048.18;46581 B18048.19;47512 B18048.20;46586 B18048.21;47512 B18048.80;47512 B18048.23;\
    47780 B18048.24;43309 B18048.25;43610 B18048.26;47542 B18048.27;47789 B18048.28;47545 B18048.2\
    9;47789 B18048.81;47789 B18048.31;47873 B18048.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15812 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5707) 2097152, degreeTerms% "15812 1;15813 -1;3\
    6983 -1;40679 -4;43293 -2;46581 -2;46586 -2;47512 -4;47780 -1;37831 -1;43309 -4;43610 -2;4754\
    2 -2;47545 -2;47789 -4;47873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15813 B18048.49;36983 B18048.50;40679 B18048.9;40679 B18048.82;43293 B18048.10;40679 B180\
      48.51;46581 B18048.11;46586 B18048.83;47512 B18048.12;40679 B18048.84;46586 B18048.13;46\
      581 B18048.39;47512 B18048.79;43293 B18048.53;47512 B18048.15;47512 B18048.85;47780 B180\
      48.16;37831 B18048.54;43309 B18048.25;43309 B18048.86;43610 B18048.26;43309 B18048.55;47\
      542 B18048.27;47545 B18048.72;47789 B18048.28;43309 B18048.87;47545 B18048.29;47542 B180\
      48.47;47789 B18048.81;43610 B18048.57;47789 B18048.31;47789 B18048.88;47873 B18048.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5707) 2097152, degreeTerms% "15812 1;15813 -1;3\
    6983 -1;40679 -4;43293 -2;46581 -2;46586 -2;47512 -4;47780 -1;37831 -1;43309 -4;43610 -2;4754\
    2 -2;47545 -2;47789 -4;47873 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15815 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1762361) 67108864, degreeTerms% "15815 1;15818 \
    -1;36970 -1;37822 -1;40661 -1;43275 -2;40669 -1;43284 -2;43279 -1;43606 -2;40666 -1;46579 -1;4\
    7511 -1;46587 -1;47513 -2;47518 -1;47781 -2;40677 -1;46582 -1;46592 -1;47525 -1;47520 -1;4778\
    2 -2;43286 -1;47527 -1;47528 -1;47792 -1;47874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15818 B18048.89;36970 B18048.1;37822 B18048.2;40661 B18048.3;43275 B18048.4;40669 B18048.5;432\
    84 B18048.6;43279 B18048.7;43606 B18048.8;40666 B18048.90;43275 B18048.91;46579 B18048.11;4751\
    1 B18048.12;46587 B18048.92;47513 B18048.93;47518 B18048.15;47781 B18048.16;40677 B18048.17;43\
    284 B18048.94;46582 B18048.19;47513 B18048.20;46592 B18048.21;47525 B18048.22;47520 B18048.23;\
    47782 B18048.24;43286 B18048.25;43606 B18048.95;47527 B18048.27;47781 B18048.96;47528 B18048.2\
    9;47782 B18048.81;47792 B18048.31;47874 B18048.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15815 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1762361) 67108864, degreeTerms% "15815 1;15818 \
    -1;36970 -1;37822 -1;40666 -1;43275 -2;40677 -1;43284 -2;43286 -1;43606 -2;40661 -1;46579 -1;4\
    7511 -1;46582 -1;47513 -2;47527 -1;47781 -2;40669 -1;46587 -1;46592 -1;47525 -1;47528 -1;4778\
    2 -2;43279 -1;47518 -1;47520 -1;47792 -1;47874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15818 B18048.89;36970 B18048.1;37822 B18048.2;40661 B18048.3;43275 B18048.4;40669 B18048.5;432\
    84 B18048.6;43279 B18048.7;43606 B18048.8;40666 B18048.90;43275 B18048.91;46579 B18048.11;4751\
    1 B18048.12;46587 B18048.92;47513 B18048.93;47518 B18048.15;47781 B18048.16;40677 B18048.17;43\
    284 B18048.94;46582 B18048.19;47513 B18048.20;46592 B18048.21;47525 B18048.22;47520 B18048.23;\
    47782 B18048.24;43286 B18048.25;43606 B18048.95;47527 B18048.27;47781 B18048.96;47528 B18048.2\
    9;47782 B18048.81;47792 B18048.31;47874 B18048.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15815 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1294121) 67108864, degreeTerms% "15815 1;15817 \
    -1;36972 -1;40661 -1;40666 -1;43275 -1;37825 -1;43279 -1;43286 -1;43606 -1;40675 -1;46579 -2;4\
    7511 -1;43296 -2;47518 -2;47527 -2;47781 -2;40681 -1;46582 -1;46587 -1;47513 -1;43299 -1;4752\
    0 -1;47528 -1;47782 -1;43612 -1;47792 -2;47874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15817 B18048.89;36972 B18048.64;40661 B18048.3;40666 B18048.34;43275 B18048.4;37825 B18048.65;\
    43279 B18048.7;43286 B18048.36;43606 B18048.8;40675 B18048.51;46579 B18048.11;46579 B18048.97;\
    47511 B18048.12;43296 B18048.53;47518 B18048.15;47527 B18048.40;47781 B18048.16;40681 B18048.6\
    6;46582 B18048.19;46587 B18048.42;47513 B18048.20;43299 B18048.67;47520 B18048.23;47528 B18048\
    .44;47782 B18048.24;43296 B18048.98;47527 B18048.27;47518 B18048.72;47781 B18048.96;43612 B180\
    48.57;47792 B18048.31;47792 B18048.99;47874 B18048.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15815 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-625153) 33554432, degreeTerms% "15815 1;15816 -\
    1;36980 -1;40669 -1;40677 -1;43284 -1;37825 -1;43279 -1;43286 -1;43606 -1;40681 -1;46587 -1;46\
    582 -1;47513 -1;43296 -1;47518 -1;47527 -1;47781 -1;40692 -1;46592 -2;47525 -1;43299 -2;47520 \
    -2;47528 -2;47782 -2;43612 -1;47792 -2;47874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15816 B18048.89;36980 B18048.74;40669 B18048.5;40677 B18048.35;43284 B18048.6;37825 B18048.65;\
    43279 B18048.7;43286 B18048.36;43606 B18048.8;40681 B18048.100;46587 B18048.92;46582 B18048.10\
    1;47513 B18048.93;43296 B18048.53;47518 B18048.15;47527 B18048.40;47781 B18048.16;40692 B18048\
    .76;46592 B18048.21;46592 B18048.102;47525 B18048.22;43299 B18048.67;47520 B18048.23;47528 B18\
    048.44;47782 B18048.24;43299 B18048.87;47528 B18048.29;47520 B18048.47;47782 B18048.81;43612 B\
    18048.57;47792 B18048.31;47792 B18048.99;47874 B18048.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15815 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1294121) 67108864, degreeTerms% "15815 1;1\
    5817 -1;36972 -1;40666 -1;40661 -1;43275 -1;40675 -1;46579 -2;47511 -1;40681 -1;46587 -1;4\
    6582 -1;47513 -1;43296 -2;47518 -2;47527 -2;47781 -2;37825 -1;43286 -1;43279 -1;43606 -1;4\
    3299 -1;47528 -1;47520 -1;47782 -1;43612 -1;47792 -2;47874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15817 B18048.89;36972 B18048.64;40661 B18048.3;40666 B18048.34;43275 B18048.4;37825 B18048.65;\
    43279 B18048.7;43286 B18048.36;43606 B18048.8;40675 B18048.51;46579 B18048.11;46579 B18048.97;\
    47511 B18048.12;43296 B18048.53;47518 B18048.15;47527 B18048.40;47781 B18048.16;40681 B18048.6\
    6;46582 B18048.19;46587 B18048.42;47513 B18048.20;43299 B18048.67;47520 B18048.23;47528 B18048\
    .44;47782 B18048.24;43296 B18048.98;47527 B18048.27;47518 B18048.72;47781 B18048.96;43612 B180\
    48.57;47792 B18048.31;47792 B18048.99;47874 B18048.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15870, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15815 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-625153) 33554432, degreeTerms% "15815 1;15816 \
    -1;36980 -1;40677 -1;40669 -1;43284 -1;40681 -1;46582 -1;46587 -1;47513 -1;40692 -1;46592 -2;4\
    7525 -1;43299 -2;47520 -2;47528 -2;47782 -2;37825 -1;43286 -1;43279 -1;43606 -1;43296 -1;4752\
    7 -1;47518 -1;47781 -1;43612 -1;47792 -2;47874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15816 B18048.89;36980 B18048.74;40669 B18048.5;40677 B18048.35;43284 B18048.6;37825 B18048.65;\
    43279 B18048.7;43286 B18048.36;43606 B18048.8;40681 B18048.100;46587 B18048.92;46582 B18048.10\
    1;47513 B18048.93;43296 B18048.53;47518 B18048.15;47527 B18048.40;47781 B18048.16;40692 B18048\
    .76;46592 B18048.21;46592 B18048.102;47525 B18048.22;43299 B18048.67;47520 B18048.23;47528 B18\
    048.44;47782 B18048.24;43299 B18048.87;47528 B18048.29;47520 B18048.47;47782 B18048.81;43612 B\
    18048.57;47792 B18048.31;47792 B18048.99;47874 B18048.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15819 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1366503) 67108864, degreeTerms% "15819 1;1\
    5821 -1;36984 -1;37832 -1;40769 -4;43314 -4;43448 -2;43613 -2;46796 -4;47552 -4;47666 -4;4\
    7799 -4;47864 -1;47875 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15821 B18048.103;36984 B18048.104;37832 B18048.105;40769 B18048.106;43314 B18048.107;40769 B18\
    048.108;43314 B18048.109;43448 B18048.110;43613 B18048.111;40769 B18048.112;43314 B18048.113;4\
    6796 B18048.114;47552 B18048.115;46796 B18048.116;47552 B18048.117;47666 B18048.118;47799 B180\
    48.119;40769 B18048.120;43314 B18048.121;46796 B18048.122;47552 B18048.123;46796 B18048.124;47\
    552 B18048.125;47666 B18048.126;47799 B18048.127;43448 B18048.128;43613 B18048.129;47666 B1804\
    8.130;47799 B18048.131;47666 B18048.132;47799 B18048.133;47864 B18048.134;47875 B18048.135"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1366503) 67108864, degreeTerms% "15819 1;1\
    5821 -1;36984 -1;37832 -1;40769 -4;43314 -4;43448 -2;43613 -2;46796 -4;47552 -4;47666 -4;4\
    7799 -4;47864 -1;47875 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15819 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1384379) 67108864, degreeTerms% "15819 1;1\
    5820 -1;38089 -1;40769 -2;43314 -1;40858 -1;43448 -2;43613 -1;44670 -2;46796 -4;47552 -2;4\
    7097 -3;47666 -6;47799 -3;47798 -1;47864 -2;47875 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15820 B18048.136;38089 B18048.137;40769 B18048.106;40769 B18048.138;43314 B18048.107;40858 B18\
    048.139;43448 B18048.110;43448 B18048.140;43613 B18048.111;44670 B18048.141;46796 B18048.114;4\
    6796 B18048.142;47552 B18048.115;47097 B18048.143;47666 B18048.118;47666 B18048.144;47799 B180\
    48.119;44670 B18048.145;46796 B18048.122;46796 B18048.146;47552 B18048.123;47097 B18048.147;47\
    666 B18048.126;47666 B18048.148;47799 B18048.127;47097 B18048.149;47666 B18048.130;47666 B1804\
    8.150;47799 B18048.131;47798 B18048.151;47864 B18048.134;47864 B18048.152;47875 B18048.135"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1384379) 67108864, degreeTerms% "15819 1;1\
    5820 -1;38089 -1;40769 -2;43314 -1;40858 -1;43448 -2;43613 -1;44670 -2;46796 -4;47552 -2;4\
    7097 -3;47666 -6;47799 -3;47798 -1;47864 -2;47875 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows18064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18080


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15819 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1384379) 67108864, degreeTerms% "15819 1;15820 \
    -1;38089 -1;40769 -2;43314 -1;44670 -2;46796 -4;47552 -2;47097 -3;47666 -6;47799 -3;40858 -1;4\
    3448 -2;43613 -1;47798 -1;47864 -2;47875 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15820 B18048.136;38089 B18048.137;40769 B18048.106;40769 B18048.138;43314 B18048.107;40858 B18\
    048.139;43448 B18048.110;43448 B18048.140;43613 B18048.111;44670 B18048.141;46796 B18048.114;4\
    6796 B18048.142;47552 B18048.115;47097 B18048.143;47666 B18048.118;47666 B18048.144;47799 B180\
    48.119;44670 B18048.145;46796 B18048.122;46796 B18048.146;47552 B18048.123;47097 B18048.147;47\
    666 B18048.126;47666 B18048.148;47799 B18048.127;47097 B18048.149;47666 B18048.130;47666 B1804\
    8.150;47799 B18048.131;47798 B18048.151;47864 B18048.134;47864 B18048.152;47875 B18048.135"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1384379) 67108864, degreeTerms% "15819 1;15820 \
    -1;38089 -1;40769 -2;43314 -1;44670 -2;46796 -4;47552 -2;47097 -3;47666 -6;47799 -3;40858 -1;4\
    3448 -2;43613 -1;47798 -1;47864 -2;47875 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15822 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-970821) 33554432, degreeTerms% "15822 1;15827 -\
    1;36985 -1;37833 -1;40759 -1;43315 -1;40770 -1;43316 -1;43438 -1;43614 -1;40771 -2;43317 -2;46\
    782 -2;47553 -2;46797 -2;47554 -2;47658 -2;47800 -2;43449 -1;43615 -1;47667 -1;47801 -1;47669 \
    -1;47802 -1;47866 -1;47877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15827 B18048.153;36985 B18048.104;37833 B18048.105;40759 B18048.106;43315 B18048.107;40770 B18\
    048.108;43316 B18048.109;43438 B18048.110;43614 B18048.111;40771 B18048.112;43317 B18048.113;4\
    6782 B18048.114;47553 B18048.115;46797 B18048.116;47554 B18048.117;47658 B18048.118;47800 B180\
    48.119;40771 B18048.120;43317 B18048.121;46782 B18048.122;47553 B18048.123;46797 B18048.124;47\
    554 B18048.125;47658 B18048.126;47800 B18048.127;43449 B18048.128;43615 B18048.129;47667 B1804\
    8.130;47801 B18048.131;47669 B18048.132;47802 B18048.133;47866 B18048.154;47877 B18048.135"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15822 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1763927) 67108864, degreeTerms% "15822 1;15826 \
    -1;36987 -1;37833 -1;40773 -1;43315 -1;40776 -1;43316 -1;43451 -1;43614 -1;40777 -2;43317 -2;4\
    6800 -2;47553 -2;46803 -2;47554 -2;47670 -2;47800 -2;43454 -1;43615 -1;47674 -1;47801 -1;4767\
    5 -1;47802 -1;47867 -1;47877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15826 B18048.153;36987 B18048.155;37833 B18048.105;40773 B18048.138;43315 B18048.107;40776 B18\
    048.156;43316 B18048.109;43451 B18048.140;43614 B18048.111;40777 B18048.157;43317 B18048.113;4\
    6800 B18048.142;47553 B18048.115;46803 B18048.158;47554 B18048.117;47670 B18048.144;47800 B180\
    48.119;40777 B18048.159;43317 B18048.121;46800 B18048.146;47553 B18048.123;46803 B18048.160;47\
    554 B18048.125;47670 B18048.148;47800 B18048.127;43454 B18048.161;43615 B18048.129;47674 B1804\
    8.150;47801 B18048.131;47675 B18048.162;47802 B18048.133;47867 B18048.152;47877 B18048.135"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15822 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-865291) 33554432, degreeTerms% "15822 1;15825 -\
    1;38069 -1;40759 -1;40773 -1;43315 -1;40842 -1;43438 -1;43451 -1;43614 -1;44650 -2;46782 -2;46\
    800 -2;47553 -2;47071 -2;47658 -2;47670 -2;47800 -2;47091 -1;47667 -1;47674 -1;47801 -1;47793 \
    -1;47866 -1;47867 -1;47877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15825 B18048.153;38069 B18048.137;40759 B18048.106;40773 B18048.138;43315 B18048.107;40842 B18\
    048.139;43438 B18048.110;43451 B18048.140;43614 B18048.111;44650 B18048.141;46782 B18048.114;4\
    6800 B18048.142;47553 B18048.115;47071 B18048.143;47658 B18048.118;47670 B18048.144;47800 B180\
    48.119;44650 B18048.145;46782 B18048.122;46800 B18048.146;47553 B18048.123;47071 B18048.147;47\
    658 B18048.126;47670 B18048.148;47800 B18048.127;47091 B18048.149;47667 B18048.130;47674 B1804\
    8.150;47801 B18048.131;47793 B18048.151;47866 B18048.154;47867 B18048.152;47877 B18048.135"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15822 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1345165) 67108864, degreeTerms% "15822 1;15824 \
    -1;38090 -1;40770 -1;40776 -1;43316 -1;40842 -1;43438 -1;43451 -1;43614 -1;44671 -2;46797 -2;4\
    6803 -2;47554 -2;47071 -2;47658 -2;47670 -2;47800 -2;47098 -1;47669 -1;47675 -1;47802 -1;4779\
    3 -1;47866 -1;47867 -1;47877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15824 B18048.153;38090 B18048.163;40770 B18048.108;40776 B18048.156;43316 B18048.109;40842 B18\
    048.139;43438 B18048.110;43451 B18048.140;43614 B18048.111;44671 B18048.164;46797 B18048.116;4\
    6803 B18048.158;47554 B18048.117;47071 B18048.143;47658 B18048.118;47670 B18048.144;47800 B180\
    48.119;44671 B18048.165;46797 B18048.124;46803 B18048.160;47554 B18048.125;47071 B18048.147;47\
    658 B18048.126;47670 B18048.148;47800 B18048.127;47098 B18048.166;47669 B18048.132;47675 B1804\
    8.162;47802 B18048.133;47793 B18048.151;47866 B18048.154;47867 B18048.152;47877 B18048.135"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15822 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-78785) 4194304, degreeTerms% "15822 1;1582\
    3 -1;38091 -1;40771 -1;40777 -1;43317 -1;44650 -1;46782 -1;46800 -1;47553 -1;44671 -1;4679\
    7 -1;46803 -1;47554 -1;47071 -1;47658 -1;47670 -1;47800 -1;40859 -1;43449 -1;43454 -1;4361\
    5 -1;47091 -1;47667 -1;47674 -1;47801 -1;47098 -1;47669 -1;47675 -1;47802 -1;47793 -1;4786\
    6 -1;47867 -1;47877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15823 B18048.167;38091 B18048.168;40771 B18048.112;40777 B18048.157;43317 B18048.113;44650 B18\
    048.141;46782 B18048.114;46800 B18048.142;47553 B18048.115;44671 B18048.164;46797 B18048.116;4\
    6803 B18048.158;47554 B18048.117;47071 B18048.143;47658 B18048.118;47670 B18048.144;47800 B180\
    48.119;40859 B18048.169;43449 B18048.128;43454 B18048.161;43615 B18048.129;47091 B18048.149;47\
    667 B18048.130;47674 B18048.150;47801 B18048.131;47098 B18048.166;47669 B18048.132;47675 B1804\
    8.162;47802 B18048.133;47793 B18048.151;47866 B18048.154;47867 B18048.152;47877 B18048.135"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-78785) 4194304, degreeTerms% "15822 1;1582\
    3 -1;38091 -1;40771 -1;40777 -1;43317 -1;44650 -1;46782 -1;46800 -1;47553 -1;44671 -1;4679\
    7 -1;46803 -1;47554 -1;47071 -1;47658 -1;47670 -1;47800 -1;40859 -1;43449 -1;43454 -1;4361\
    5 -1;47091 -1;47667 -1;47674 -1;47801 -1;47098 -1;47669 -1;47675 -1;47802 -1;47793 -1;4786\
    6 -1;47867 -1;47877 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15828 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-812131) 67108864, degreeTerms% "15828 1;15831 -\
    1;36988 -1;37835 -1;40774 -2;43319 -2;40778 -2;43321 -2;43452 -2;43616 -2;46799 -1;47556 -1;46\
    801 -2;47557 -2;47671 -2;47803 -2;46804 -1;47559 -1;47673 -2;47804 -2;47869 -1;47879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15831 B18048.103;36988 B18048.104;37835 B18048.105;40774 B18048.106;43319 B18048.107;40778 B18\
    048.108;43321 B18048.109;43452 B18048.110;43616 B18048.111;40774 B18048.112;43319 B18048.113;4\
    6799 B18048.114;47556 B18048.115;46801 B18048.170;47557 B18048.171;47671 B18048.118;47803 B180\
    48.119;40778 B18048.120;43321 B18048.121;46801 B18048.122;47557 B18048.123;46804 B18048.124;47\
    559 B18048.125;47673 B18048.126;47804 B18048.127;43452 B18048.128;43616 B18048.129;47671 B1804\
    8.130;47803 B18048.131;47673 B18048.132;47804 B18048.133;47869 B18048.134;47879 B18048.135"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-812131) 67108864, degreeTerms% "15828 1;15831 -\
    1;36988 -1;37835 -1;40774 -2;43319 -2;40778 -2;43321 -2;43452 -2;43616 -2;46799 -1;47556 -1;46\
    801 -2;47557 -2;47671 -2;47803 -2;46804 -1;47559 -1;47673 -2;47804 -2;47869 -1;47879 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15828 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-19679) 2097152, degreeTerms% "15828 1;1583\
    0 -1;38078 -1;40774 -2;43319 -1;40851 -1;43452 -2;43616 -1;44639 -1;46799 -2;47556 -1;4705\
    8 -2;47671 -4;47803 -2;44660 -1;46801 -2;47557 -1;47080 -1;47673 -2;47804 -1;47783 -1;4786\
    9 -2;47879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15830 B18048.172;38078 B18048.137;40774 B18048.106;40774 B18048.138;43319 B18048.107;40851 B18\
    048.139;43452 B18048.110;43452 B18048.140;43616 B18048.111;44639 B18048.141;46799 B18048.114;4\
    6799 B18048.142;47556 B18048.115;47058 B18048.143;47671 B18048.118;47671 B18048.144;47803 B180\
    48.119;44660 B18048.145;46801 B18048.122;46801 B18048.146;47557 B18048.123;47080 B18048.147;47\
    673 B18048.126;47673 B18048.148;47804 B18048.127;47058 B18048.149;47671 B18048.130;47671 B1804\
    8.150;47803 B18048.131;47783 B18048.151;47869 B18048.134;47869 B18048.152;47879 B18048.135"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15828 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1220367) 67108864, degreeTerms% "15828 1;1\
    5829 -1;38092 -1;40778 -2;43321 -1;40851 -1;43452 -2;43616 -1;44660 -1;46801 -2;47557 -1;4\
    7058 -1;47671 -2;47803 -1;44672 -1;46804 -2;47559 -1;47080 -2;47673 -4;47804 -2;47783 -1;4\
    7869 -2;47879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15829 B18048.172;38092 B18048.163;40778 B18048.108;40778 B18048.156;43321 B18048.109;40851 B18\
    048.139;43452 B18048.110;43452 B18048.140;43616 B18048.111;44660 B18048.173;46801 B18048.170;4\
    6801 B18048.174;47557 B18048.171;47058 B18048.143;47671 B18048.118;47671 B18048.144;47803 B180\
    48.119;44672 B18048.165;46804 B18048.124;46804 B18048.160;47559 B18048.125;47080 B18048.147;47\
    673 B18048.126;47673 B18048.148;47804 B18048.127;47080 B18048.166;47673 B18048.132;47673 B1804\
    8.162;47804 B18048.133;47783 B18048.151;47869 B18048.134;47869 B18048.152;47879 B18048.135"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15828 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-19679) 2097152, degreeTerms% "15828 1;1583\
    0 -1;38078 -1;40774 -2;43319 -1;44639 -1;46799 -2;47556 -1;44660 -1;46801 -2;47557 -1;4705\
    8 -2;47671 -4;47803 -2;40851 -1;43452 -2;43616 -1;47080 -1;47673 -2;47804 -1;47783 -1;4786\
    9 -2;47879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15830 B18048.172;38078 B18048.137;40774 B18048.106;40774 B18048.138;43319 B18048.107;40851 B18\
    048.139;43452 B18048.110;43452 B18048.140;43616 B18048.111;44639 B18048.141;46799 B18048.114;4\
    6799 B18048.142;47556 B18048.115;47058 B18048.143;47671 B18048.118;47671 B18048.144;47803 B180\
    48.119;44660 B18048.145;46801 B18048.122;46801 B18048.146;47557 B18048.123;47080 B18048.147;47\
    673 B18048.126;47673 B18048.148;47804 B18048.127;47058 B18048.149;47671 B18048.130;47671 B1804\
    8.150;47803 B18048.131;47783 B18048.151;47869 B18048.134;47869 B18048.152;47879 B18048.135"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15828 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1220367) 67108864, degreeTerms% "15828 1;1\
    5829 -1;38092 -1;40778 -2;43321 -1;44660 -1;46801 -2;47557 -1;44672 -1;46804 -2;47559 -1;4\
    7080 -2;47673 -4;47804 -2;40851 -1;43452 -2;43616 -1;47058 -1;47671 -2;47803 -1;47783 -1;4\
    7869 -2;47879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15829 B18048.172;38092 B18048.163;40778 B18048.108;40778 B18048.156;43321 B18048.109;40851 B18\
    048.139;43452 B18048.110;43452 B18048.140;43616 B18048.111;44660 B18048.173;46801 B18048.170;4\
    6801 B18048.174;47557 B18048.171;47058 B18048.143;47671 B18048.118;47671 B18048.144;47803 B180\
    48.119;44672 B18048.165;46804 B18048.124;46804 B18048.160;47559 B18048.125;47080 B18048.147;47\
    673 B18048.126;47673 B18048.148;47804 B18048.127;47080 B18048.166;47673 B18048.132;47673 B1804\
    8.162;47804 B18048.133;47783 B18048.151;47869 B18048.134;47869 B18048.152;47879 B18048.135"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15832 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1399351) 33554432, degreeTerms% "15832 1;1\
    5837 -1;36989 -1;37836 -1;40758 -1;43322 -1;40779 -1;43333 -1;43436 -1;43617 -1;40788 -2;4\
    3342 -2;46780 -2;47560 -2;46805 -2;47576 -2;47656 -2;47806 -2;43455 -1;43625 -1;47666 -1;4\
    7819 -1;47677 -1;47829 -1;47864 -1;47880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15837 B18048.153;36989 B18048.104;37836 B18048.105;40758 B18048.106;43322 B18048.107;40779 B18\
    048.108;43333 B18048.109;43436 B18048.110;43617 B18048.111;40788 B18048.112;43342 B18048.113;4\
    6780 B18048.114;47560 B18048.115;46805 B18048.116;47576 B18048.117;47656 B18048.118;47806 B180\
    48.119;40788 B18048.120;43342 B18048.121;46780 B18048.122;47560 B18048.123;46805 B18048.124;47\
    576 B18048.125;47656 B18048.126;47806 B18048.127;43455 B18048.128;43625 B18048.129;47666 B1804\
    8.175;47819 B18048.131;47677 B18048.176;47829 B18048.133;47864 B18048.177;47880 B18048.135"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15832 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-554153) 16777216, degreeTerms% "15832 1;15836 \
    -1;37001 -1;37836 -1;40807 -1;43322 -1;40825 -1;43333 -1;43469 -1;43617 -1;40828 -2;43342 -2;4\
    6831 -2;47560 -2;46852 -2;47576 -2;47686 -2;47806 -2;43487 -1;43625 -1;47704 -1;47819 -1;4770\
    6 -1;47829 -1;47870 -1;47880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15836 B18048.153;37001 B18048.155;37836 B18048.105;40807 B18048.138;43322 B18048.107;40825 B18\
    048.156;43333 B18048.109;43469 B18048.140;43617 B18048.111;40828 B18048.157;43342 B18048.113;4\
    6831 B18048.142;47560 B18048.115;46852 B18048.158;47576 B18048.117;47686 B18048.144;47806 B180\
    48.119;40828 B18048.159;43342 B18048.121;46831 B18048.146;47560 B18048.123;46852 B18048.160;47\
    576 B18048.125;47686 B18048.148;47806 B18048.127;43487 B18048.161;43625 B18048.129;47704 B1804\
    8.150;47819 B18048.131;47706 B18048.162;47829 B18048.133;47870 B18048.178;47880 B18048.135"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18096


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15832 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1205729) 33554432, degreeTerms% "15832 1;15835 \
    -1;38065 -1;40758 -1;40807 -1;43322 -1;40834 -1;43436 -1;43469 -1;43617 -1;44642 -2;46780 -2;4\
    6831 -2;47560 -2;47060 -2;47656 -2;47686 -2;47806 -2;47088 -1;47666 -1;47704 -1;47819 -1;4778\
    4 -1;47864 -1;47870 -1;47880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15835 B18048.153;38065 B18048.137;40758 B18048.106;40807 B18048.138;43322 B18048.107;40834 B18\
    048.139;43436 B18048.110;43469 B18048.140;43617 B18048.111;44642 B18048.141;46780 B18048.114;4\
    6831 B18048.142;47560 B18048.115;47060 B18048.143;47656 B18048.118;47686 B18048.144;47806 B180\
    48.119;44642 B18048.145;46780 B18048.122;46831 B18048.146;47560 B18048.123;47060 B18048.147;47\
    656 B18048.126;47686 B18048.148;47806 B18048.127;47088 B18048.149;47666 B18048.175;47704 B1804\
    8.150;47819 B18048.131;47784 B18048.151;47864 B18048.177;47870 B18048.178;47880 B18048.135"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15832 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2222325) 67108864, degreeTerms% "15832 1;15834 \
    -1;38093 -1;40779 -1;40825 -1;43333 -1;40834 -1;43436 -1;43469 -1;43617 -1;44673 -2;46805 -2;4\
    6852 -2;47576 -2;47060 -2;47656 -2;47686 -2;47806 -2;47099 -1;47677 -1;47706 -1;47829 -1;4778\
    4 -1;47864 -1;47870 -1;47880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15834 B18048.153;38093 B18048.163;40779 B18048.108;40825 B18048.156;43333 B18048.109;40834 B18\
    048.139;43436 B18048.110;43469 B18048.140;43617 B18048.111;44673 B18048.164;46805 B18048.116;4\
    6852 B18048.158;47576 B18048.117;47060 B18048.143;47656 B18048.118;47686 B18048.144;47806 B180\
    48.119;44673 B18048.165;46805 B18048.124;46852 B18048.160;47576 B18048.125;47060 B18048.147;47\
    656 B18048.126;47686 B18048.148;47806 B18048.127;47099 B18048.166;47677 B18048.176;47706 B1804\
    8.162;47829 B18048.133;47784 B18048.151;47864 B18048.177;47870 B18048.178;47880 B18048.135"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15832 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1670475) 67108864, degreeTerms% "15832 1;15\
    833 -1;38098 -1;40788 -1;40828 -1;43342 -1;44642 -1;46780 -1;46831 -1;47560 -1;44673 -1;46\
    805 -1;46852 -1;47576 -1;47060 -1;47656 -1;47686 -1;47806 -1;40860 -1;43455 -1;43487 -1;43\
    625 -1;47088 -1;47666 -1;47704 -1;47819 -1;47099 -1;47677 -1;47706 -1;47829 -1;47784 -1;47\
    864 -1;47870 -1;47880 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15833 B18048.167;38098 B18048.168;40788 B18048.112;40828 B18048.157;43342 B18048.113;44642 B18\
    048.141;46780 B18048.114;46831 B18048.142;47560 B18048.115;44673 B18048.164;46805 B18048.116;4\
    6852 B18048.158;47576 B18048.117;47060 B18048.143;47656 B18048.118;47686 B18048.144;47806 B180\
    48.119;40860 B18048.169;43455 B18048.128;43487 B18048.161;43625 B18048.129;47088 B18048.149;47\
    666 B18048.175;47704 B18048.150;47819 B18048.131;47099 B18048.166;47677 B18048.176;47706 B1804\
    8.162;47829 B18048.133;47784 B18048.151;47864 B18048.177;47870 B18048.178;47880 B18048.135"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1670475) 67108864, degreeTerms% "15832 1;15\
    833 -1;38098 -1;40788 -1;40828 -1;43342 -1;44642 -1;46780 -1;46831 -1;47560 -1;44673 -1;46\
    805 -1;46852 -1;47576 -1;47060 -1;47656 -1;47686 -1;47806 -1;40860 -1;43455 -1;43487 -1;43\
    625 -1;47088 -1;47666 -1;47704 -1;47819 -1;47099 -1;47677 -1;47706 -1;47829 -1;47784 -1;47\
    864 -1;47870 -1;47880 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15838 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1682083) 67108864, degreeTerms% "15838 1;15842 \
    -1;36990 -1;37837 -1;40760 -2;43323 -2;43437 -1;43618 -1;40789 -2;43343 -2;46783 -4;47562 -4;4\
    7657 -2;47807 -2;43456 -1;43626 -1;47668 -2;47821 -2;47865 -1;47881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15842 B18048.153;36990 B18048.104;37837 B18048.105;40760 B18048.106;43323 B18048.107;40760 B18\
    048.108;43323 B18048.109;43437 B18048.110;43618 B18048.111;40789 B18048.112;43343 B18048.113;4\
    6783 B18048.114;47562 B18048.115;46783 B18048.116;47562 B18048.117;47657 B18048.118;47807 B180\
    48.119;40789 B18048.120;43343 B18048.121;46783 B18048.122;47562 B18048.123;46783 B18048.124;47\
    562 B18048.125;47657 B18048.126;47807 B18048.127;43456 B18048.128;43626 B18048.129;47668 B1804\
    8.175;47821 B18048.131;47668 B18048.176;47821 B18048.133;47865 B18048.177;47881 B18048.135"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15838 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1501983) 67108864, degreeTerms% "15838 1;15841 \
    -1;37002 -1;37837 -1;40810 -2;43323 -2;43472 -1;43618 -1;40829 -2;43343 -2;46837 -4;47562 -4;4\
    7690 -2;47807 -2;43488 -1;43626 -1;47705 -2;47821 -2;47871 -1;47881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15841 B18048.153;37002 B18048.155;37837 B18048.105;40810 B18048.138;43323 B18048.107;40810 B18\
    048.156;43323 B18048.109;43472 B18048.140;43618 B18048.111;40829 B18048.157;43343 B18048.113;4\
    6837 B18048.142;47562 B18048.115;46837 B18048.158;47562 B18048.117;47690 B18048.144;47807 B180\
    48.119;40829 B18048.159;43343 B18048.121;46837 B18048.146;47562 B18048.123;46837 B18048.160;47\
    562 B18048.125;47690 B18048.148;47807 B18048.127;43488 B18048.161;43626 B18048.129;47705 B1804\
    8.150;47821 B18048.131;47705 B18048.162;47821 B18048.133;47871 B18048.152;47881 B18048.135"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15838 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-243055) 16777216, degreeTerms% "15838 1;15840 -\
    1;38070 -1;40760 -1;40810 -1;43323 -1;40838 -1;43437 -1;43472 -1;43618 -1;44651 -2;46783 -2;46\
    837 -2;47562 -2;47064 -2;47657 -2;47690 -2;47807 -2;47092 -1;47668 -1;47705 -1;47821 -1;47787 \
    -1;47865 -1;47871 -1;47881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15840 B18048.179;38070 B18048.137;40760 B18048.106;40810 B18048.138;43323 B18048.107;40838 B18\
    048.139;43437 B18048.110;43472 B18048.140;43618 B18048.111;44651 B18048.141;46783 B18048.114;4\
    6837 B18048.142;47562 B18048.115;47064 B18048.143;47657 B18048.118;47690 B18048.144;47807 B180\
    48.119;44651 B18048.145;46783 B18048.122;46837 B18048.146;47562 B18048.123;47064 B18048.147;47\
    657 B18048.126;47690 B18048.148;47807 B18048.127;47092 B18048.149;47668 B18048.175;47705 B1804\
    8.150;47821 B18048.131;47787 B18048.151;47865 B18048.177;47871 B18048.152;47881 B18048.135"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-243055) 16777216, degreeTerms% "15838 1;15840 -\
    1;38070 -1;40760 -1;40810 -1;43323 -1;40838 -1;43437 -1;43472 -1;43618 -1;44651 -2;46783 -2;46\
    837 -2;47562 -2;47064 -2;47657 -2;47690 -2;47807 -2;47092 -1;47668 -1;47705 -1;47821 -1;47787 \
    -1;47865 -1;47871 -1;47881 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15838 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-368907) 16777216, degreeTerms% "15838 1;15839 -\
    1;38099 -1;40789 -1;40829 -1;43343 -1;44651 -2;46783 -2;46837 -2;47562 -2;47064 -1;47657 -1;47\
    690 -1;47807 -1;40861 -1;43456 -1;43488 -1;43626 -1;47092 -2;47668 -2;47705 -2;47821 -2;47787 \
    -1;47865 -1;47871 -1;47881 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15839 B18048.167;38099 B18048.168;40789 B18048.112;40829 B18048.157;43343 B18048.113;44651 B18\
    048.141;46783 B18048.114;46837 B18048.142;47562 B18048.115;44651 B18048.164;46783 B18048.116;4\
    6837 B18048.158;47562 B18048.117;47064 B18048.143;47657 B18048.118;47690 B18048.144;47807 B180\
    48.119;40861 B18048.169;43456 B18048.128;43488 B18048.161;43626 B18048.129;47092 B18048.149;47\
    668 B18048.175;47705 B18048.150;47821 B18048.131;47092 B18048.166;47668 B18048.176;47705 B1804\
    8.162;47821 B18048.133;47787 B18048.151;47865 B18048.177;47871 B18048.152;47881 B18048.135"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-368907) 16777216, degreeTerms% "15838 1;15839 -\
    1;38099 -1;40789 -1;40829 -1;43343 -1;44651 -2;46783 -2;46837 -2;47562 -2;47064 -1;47657 -1;47\
    690 -1;47807 -1;40861 -1;43456 -1;43488 -1;43626 -1;47092 -2;47668 -2;47705 -2;47821 -2;47787 \
    -1;47865 -1;47871 -1;47881 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15843 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-521537) 33554432, degreeTerms% "15843 1;15847 \
    -1;36991 -1;37838 -1;40761 -2;43324 -2;40780 -2;43334 -2;43439 -2;43619 -2;46781 -1;47561 -1;4\
    6784 -2;47563 -2;47658 -2;47808 -2;46806 -1;47577 -1;47659 -2;47809 -2;47866 -1;47882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15847 B18048.153;36991 B18048.104;37838 B18048.105;40761 B18048.106;43324 B18048.107;40780 B18\
    048.108;43334 B18048.109;43439 B18048.110;43619 B18048.111;40761 B18048.112;43324 B18048.113;4\
    6781 B18048.114;47561 B18048.115;46784 B18048.170;47563 B18048.171;47658 B18048.180;47808 B180\
    48.119;40780 B18048.120;43334 B18048.121;46784 B18048.122;47563 B18048.123;46806 B18048.124;47\
    577 B18048.125;47659 B18048.181;47809 B18048.127;43439 B18048.128;43619 B18048.129;47658 B1804\
    8.175;47808 B18048.131;47659 B18048.176;47809 B18048.133;47866 B18048.177;47882 B18048.135"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15843 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-520859) 33554432, degreeTerms% "15843 1;15846 \
    -1;37003 -1;37838 -1;40811 -2;43324 -2;40826 -2;43334 -2;43475 -2;43619 -2;46834 -1;47561 -1;4\
    6838 -2;47563 -2;47694 -2;47808 -2;46853 -1;47577 -1;47695 -2;47809 -2;47872 -1;47882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15846 B18048.153;37003 B18048.155;37838 B18048.105;40811 B18048.138;43324 B18048.107;40826 B18\
    048.156;43334 B18048.109;43475 B18048.140;43619 B18048.111;40811 B18048.157;43324 B18048.113;4\
    6834 B18048.142;47561 B18048.115;46838 B18048.174;47563 B18048.171;47694 B18048.144;47808 B180\
    48.119;40826 B18048.159;43334 B18048.121;46838 B18048.146;47563 B18048.123;46853 B18048.160;47\
    577 B18048.125;47695 B18048.148;47809 B18048.127;43475 B18048.161;43619 B18048.129;47694 B1804\
    8.150;47808 B18048.131;47695 B18048.162;47809 B18048.133;47872 B18048.152;47882 B18048.135"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15843 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-900163) 67108864, degreeTerms% "15843 1;15845 \
    -1;38071 -1;40761 -1;40811 -1;43324 -1;40843 -1;43439 -1;43475 -1;43619 -1;44646 -1;46781 -1;4\
    6834 -1;47561 -1;47068 -2;47658 -2;47694 -2;47808 -2;44652 -1;46784 -1;46838 -1;47563 -1;4707\
    2 -1;47659 -1;47695 -1;47809 -1;47790 -1;47866 -1;47872 -1;47882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15845 B18048.172;38071 B18048.137;40761 B18048.106;40811 B18048.138;43324 B18048.107;40843 B18\
    048.139;43439 B18048.110;43475 B18048.140;43619 B18048.111;44646 B18048.141;46781 B18048.114;4\
    6834 B18048.142;47561 B18048.115;47068 B18048.143;47658 B18048.180;47694 B18048.144;47808 B180\
    48.119;44652 B18048.145;46784 B18048.122;46838 B18048.146;47563 B18048.123;47072 B18048.147;47\
    659 B18048.181;47695 B18048.148;47809 B18048.127;47068 B18048.149;47658 B18048.175;47694 B1804\
    8.150;47808 B18048.131;47790 B18048.151;47866 B18048.177;47872 B18048.152;47882 B18048.135"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15843 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-262669) 16777216, degreeTerms% "15843 1;15844 \
    -1;38094 -1;40780 -1;40826 -1;43334 -1;40843 -1;43439 -1;43475 -1;43619 -1;44652 -1;46784 -1;4\
    6838 -1;47563 -1;47068 -1;47658 -1;47694 -1;47808 -1;44674 -1;46806 -1;46853 -1;47577 -1;4707\
    2 -2;47659 -2;47695 -2;47809 -2;47790 -1;47866 -1;47872 -1;47882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15844 B18048.172;38094 B18048.163;40780 B18048.108;40826 B18048.156;43334 B18048.109;40843 B18\
    048.139;43439 B18048.110;43475 B18048.140;43619 B18048.111;44652 B18048.173;46784 B18048.170;4\
    6838 B18048.174;47563 B18048.171;47068 B18048.143;47658 B18048.180;47694 B18048.144;47808 B180\
    48.119;44674 B18048.165;46806 B18048.124;46853 B18048.160;47577 B18048.125;47072 B18048.147;47\
    659 B18048.181;47695 B18048.148;47809 B18048.127;47072 B18048.166;47659 B18048.176;47695 B1804\
    8.162;47809 B18048.133;47790 B18048.151;47866 B18048.177;47872 B18048.152;47882 B18048.135"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15843 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-900163) 67108864, degreeTerms% "15843 1;15845 \
    -1;38071 -1;40761 -1;40811 -1;43324 -1;44646 -1;46781 -1;46834 -1;47561 -1;44652 -1;46784 -1;4\
    6838 -1;47563 -1;47068 -2;47658 -2;47694 -2;47808 -2;40843 -1;43439 -1;43475 -1;43619 -1;4707\
    2 -1;47659 -1;47695 -1;47809 -1;47790 -1;47866 -1;47872 -1;47882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15845 B18048.172;38071 B18048.137;40761 B18048.106;40811 B18048.138;43324 B18048.107;40843 B18\
    048.139;43439 B18048.110;43475 B18048.140;43619 B18048.111;44646 B18048.141;46781 B18048.114;4\
    6834 B18048.142;47561 B18048.115;47068 B18048.143;47658 B18048.180;47694 B18048.144;47808 B180\
    48.119;44652 B18048.145;46784 B18048.122;46838 B18048.146;47563 B18048.123;47072 B18048.147;47\
    659 B18048.181;47695 B18048.148;47809 B18048.127;47068 B18048.149;47658 B18048.175;47694 B1804\
    8.150;47808 B18048.131;47790 B18048.151;47866 B18048.177;47872 B18048.152;47882 B18048.135"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15843 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-262669) 16777216, degreeTerms% "15843 1;15844 \
    -1;38094 -1;40780 -1;40826 -1;43334 -1;44652 -1;46784 -1;46838 -1;47563 -1;44674 -1;46806 -1;4\
    6853 -1;47577 -1;47072 -2;47659 -2;47695 -2;47809 -2;40843 -1;43439 -1;43475 -1;43619 -1;4706\
    8 -1;47658 -1;47694 -1;47808 -1;47790 -1;47866 -1;47872 -1;47882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15844 B18048.172;38094 B18048.163;40780 B18048.108;40826 B18048.156;43334 B18048.109;40843 B18\
    048.139;43439 B18048.110;43475 B18048.140;43619 B18048.111;44652 B18048.173;46784 B18048.170;4\
    6838 B18048.174;47563 B18048.171;47068 B18048.143;47658 B18048.180;47694 B18048.144;47808 B180\
    48.119;44674 B18048.165;46806 B18048.124;46853 B18048.160;47577 B18048.125;47072 B18048.147;47\
    659 B18048.181;47695 B18048.148;47809 B18048.127;47072 B18048.166;47659 B18048.176;47695 B1804\
    8.162;47809 B18048.133;47790 B18048.151;47866 B18048.177;47872 B18048.152;47882 B18048.135"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18096
end
end

/- ENReplay.Batches.Degree.B0283 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows18112


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15848 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-455319) 33554432, degreeTerms% "15848 1;15852 -\
    1;36993 -1;37840 -1;40763 -1;43326 -1;40785 -1;43336 -1;43441 -1;43620 -1;40796 -2;43345 -2;46\
    787 -2;47565 -2;46815 -2;47579 -2;47660 -2;47810 -2;43462 -1;43627 -1;47674 -1;47822 -1;47685 \
    -1;47830 -1;47867 -1;47883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15852 B18048.103;36993 B18048.104;37840 B18048.105;40763 B18048.106;43326 B18048.107;40785 B18\
    048.108;43336 B18048.109;43441 B18048.110;43620 B18048.111;40796 B18048.112;43345 B18048.113;4\
    6787 B18048.114;47565 B18048.115;46815 B18048.116;47579 B18048.117;47660 B18048.118;47810 B180\
    48.119;40796 B18048.120;43345 B18048.121;46787 B18048.122;47565 B18048.123;46815 B18048.124;47\
    579 B18048.125;47660 B18048.126;47810 B18048.127;43462 B18048.128;43627 B18048.129;47674 B1804\
    8.175;47822 B18048.131;47685 B18048.176;47830 B18048.133;47867 B18048.154;47883 B18048.135"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-455319) 33554432, degreeTerms% "15848 1;15852 -\
    1;36993 -1;37840 -1;40763 -1;43326 -1;40785 -1;43336 -1;43441 -1;43620 -1;40796 -2;43345 -2;46\
    787 -2;47565 -2;46815 -2;47579 -2;47660 -2;47810 -2;43462 -1;43627 -1;47674 -1;47822 -1;47685 \
    -1;47830 -1;47867 -1;47883 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15848 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1329769) 67108864, degreeTerms% "15848 1;15851 \
    -1;38066 -1;40763 -2;43326 -1;40835 -1;43441 -2;43620 -1;44643 -2;46787 -4;47565 -2;47061 -2;4\
    7660 -4;47810 -2;47089 -1;47674 -2;47822 -1;47785 -1;47867 -2;47883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15851 B18048.153;38066 B18048.137;40763 B18048.106;40763 B18048.138;43326 B18048.107;40835 B18\
    048.139;43441 B18048.110;43441 B18048.140;43620 B18048.111;44643 B18048.141;46787 B18048.114;4\
    6787 B18048.142;47565 B18048.115;47061 B18048.143;47660 B18048.118;47660 B18048.144;47810 B180\
    48.119;44643 B18048.145;46787 B18048.122;46787 B18048.146;47565 B18048.123;47061 B18048.147;47\
    660 B18048.126;47660 B18048.148;47810 B18048.127;47089 B18048.149;47674 B18048.175;47674 B1804\
    8.182;47822 B18048.131;47785 B18048.151;47867 B18048.154;47867 B18048.178;47883 B18048.135"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15848 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1605747) 67108864, degreeTerms% "15848 1;15850 \
    -1;38095 -1;40785 -2;43336 -1;40835 -1;43441 -2;43620 -1;44675 -2;46815 -4;47579 -2;47061 -2;4\
    7660 -4;47810 -2;47100 -1;47685 -2;47830 -1;47785 -1;47867 -2;47883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15850 B18048.153;38095 B18048.163;40785 B18048.108;40785 B18048.156;43336 B18048.109;40835 B18\
    048.139;43441 B18048.110;43441 B18048.140;43620 B18048.111;44675 B18048.164;46815 B18048.116;4\
    6815 B18048.158;47579 B18048.117;47061 B18048.143;47660 B18048.118;47660 B18048.144;47810 B180\
    48.119;44675 B18048.165;46815 B18048.124;46815 B18048.160;47579 B18048.125;47061 B18048.147;47\
    660 B18048.126;47660 B18048.148;47810 B18048.127;47100 B18048.166;47685 B18048.176;47685 B1804\
    8.183;47830 B18048.133;47785 B18048.151;47867 B18048.154;47867 B18048.178;47883 B18048.135"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15848 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-340659) 16777216, degreeTerms% "15848 1;15849 -\
    1;38100 -1;40796 -2;43345 -1;44643 -1;46787 -2;47565 -1;44675 -1;46815 -2;47579 -1;47061 -1;47\
    660 -2;47810 -1;40862 -1;43462 -2;43627 -1;47089 -1;47674 -2;47822 -1;47100 -1;47685 -2;47830 \
    -1;47785 -1;47867 -2;47883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15849 B18048.167;38100 B18048.168;40796 B18048.112;40796 B18048.157;43345 B18048.113;44643 B18\
    048.141;46787 B18048.114;46787 B18048.142;47565 B18048.115;44675 B18048.164;46815 B18048.116;4\
    6815 B18048.158;47579 B18048.117;47061 B18048.143;47660 B18048.118;47660 B18048.144;47810 B180\
    48.119;40862 B18048.169;43462 B18048.128;43462 B18048.161;43627 B18048.129;47089 B18048.149;47\
    674 B18048.175;47674 B18048.182;47822 B18048.131;47100 B18048.166;47685 B18048.176;47685 B1804\
    8.183;47830 B18048.133;47785 B18048.151;47867 B18048.154;47867 B18048.178;47883 B18048.135"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-340659) 16777216, degreeTerms% "15848 1;15849 -\
    1;38100 -1;40796 -2;43345 -1;44643 -1;46787 -2;47565 -1;44675 -1;46815 -2;47579 -1;47061 -1;47\
    660 -2;47810 -1;40862 -1;43462 -2;43627 -1;47089 -1;47674 -2;47822 -1;47100 -1;47685 -2;47830 \
    -1;47785 -1;47867 -2;47883 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15853 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-232169) 33554432, degreeTerms% "15853 1;15856 -\
    1;36994 -1;37841 -1;40766 -1;43327 -2;40782 -1;43444 -1;43621 -1;40797 -2;43346 -2;46793 -2;47\
    567 -4;46809 -2;47662 -2;47811 -2;43463 -1;43628 -1;47676 -1;47824 -2;47683 -1;47868 -1;47884 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15856 B18048.184;36994 B18048.104;37841 B18048.105;40766 B18048.106;43327 B18048.107;40782 B18\
    048.108;43327 B18048.185;43444 B18048.110;43621 B18048.111;40797 B18048.112;43346 B18048.113;4\
    6793 B18048.114;47567 B18048.115;46809 B18048.116;47567 B18048.186;47662 B18048.118;47811 B180\
    48.119;40797 B18048.120;43346 B18048.121;46793 B18048.122;47567 B18048.123;46809 B18048.124;47\
    567 B18048.187;47662 B18048.126;47811 B18048.127;43463 B18048.128;43628 B18048.129;47676 B1804\
    8.175;47824 B18048.131;47683 B18048.176;47824 B18048.188;47868 B18048.154;47884 B18048.135"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15853 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-232169) 33554432, degreeTerms% "15853 1;15856 -\
    1;36994 -1;37841 -1;40782 -1;43327 -2;40766 -1;43444 -1;43621 -1;40797 -2;43346 -2;46809 -2;47\
    567 -4;46793 -2;47662 -2;47811 -2;43463 -1;43628 -1;47683 -1;47824 -2;47676 -1;47868 -1;47884 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15856 B18048.184;36994 B18048.104;37841 B18048.105;40766 B18048.106;43327 B18048.107;40782 B18\
    048.108;43327 B18048.185;43444 B18048.110;43621 B18048.111;40797 B18048.112;43346 B18048.113;4\
    6793 B18048.114;47567 B18048.115;46809 B18048.116;47567 B18048.186;47662 B18048.118;47811 B180\
    48.119;40797 B18048.120;43346 B18048.121;46793 B18048.122;47567 B18048.123;46809 B18048.124;47\
    567 B18048.187;47662 B18048.126;47811 B18048.127;43463 B18048.128;43628 B18048.129;47676 B1804\
    8.175;47824 B18048.131;47683 B18048.176;47824 B18048.188;47868 B18048.154;47884 B18048.135"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15853 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-43785) 16777216, degreeTerms% "15853 1;1585\
    5 -1;38072 -1;40766 -1;40782 -1;43327 -1;40839 -1;43444 -2;43621 -1;44653 -2;46793 -2;4680\
    9 -2;47567 -2;47065 -2;47662 -4;47811 -2;47093 -1;47676 -1;47683 -1;47824 -1;47788 -1;4786\
    8 -2;47884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15855 B18048.184;38072 B18048.137;40766 B18048.106;40782 B18048.138;43327 B18048.107;40839 B18\
    048.139;43444 B18048.110;43444 B18048.189;43621 B18048.111;44653 B18048.141;46793 B18048.114;4\
    6809 B18048.142;47567 B18048.115;47065 B18048.143;47662 B18048.118;47662 B18048.190;47811 B180\
    48.119;44653 B18048.145;46793 B18048.122;46809 B18048.146;47567 B18048.123;47065 B18048.147;47\
    662 B18048.126;47662 B18048.191;47811 B18048.127;47093 B18048.149;47676 B18048.175;47683 B1804\
    8.182;47824 B18048.131;47788 B18048.151;47868 B18048.154;47868 B18048.192;47884 B18048.135"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15853 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-43785) 16777216, degreeTerms% "15853 1;1585\
    5 -1;38072 -1;40782 -1;40766 -1;43327 -1;40839 -1;43444 -2;43621 -1;44653 -2;46809 -2;4679\
    3 -2;47567 -2;47065 -2;47662 -4;47811 -2;47093 -1;47683 -1;47676 -1;47824 -1;47788 -1;4786\
    8 -2;47884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15855 B18048.184;38072 B18048.137;40766 B18048.106;40782 B18048.138;43327 B18048.107;40839 B18\
    048.139;43444 B18048.110;43444 B18048.189;43621 B18048.111;44653 B18048.141;46793 B18048.114;4\
    6809 B18048.142;47567 B18048.115;47065 B18048.143;47662 B18048.118;47662 B18048.190;47811 B180\
    48.119;44653 B18048.145;46793 B18048.122;46809 B18048.146;47567 B18048.123;47065 B18048.147;47\
    662 B18048.126;47662 B18048.191;47811 B18048.127;47093 B18048.149;47676 B18048.175;47683 B1804\
    8.182;47824 B18048.131;47788 B18048.151;47868 B18048.154;47868 B18048.192;47884 B18048.135"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15853 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-416399) 33554432, degreeTerms% "15853 1;15854 \
    -1;38101 -1;40797 -2;43346 -1;44653 -2;46793 -2;46809 -2;47567 -2;47065 -1;47662 -2;47811 -1;4\
    0863 -1;43463 -2;43628 -1;47093 -2;47676 -2;47683 -2;47824 -2;47788 -1;47868 -2;47884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15854 B18048.167;38101 B18048.168;40797 B18048.112;40797 B18048.193;43346 B18048.113;44653 B18\
    048.141;46793 B18048.114;46809 B18048.142;47567 B18048.115;44653 B18048.194;46809 B18048.116;4\
    6793 B18048.158;47567 B18048.186;47065 B18048.143;47662 B18048.118;47662 B18048.190;47811 B180\
    48.119;40863 B18048.169;43463 B18048.128;43463 B18048.195;43628 B18048.129;47093 B18048.149;47\
    676 B18048.175;47683 B18048.182;47824 B18048.131;47093 B18048.196;47683 B18048.176;47676 B1804\
    8.183;47824 B18048.188;47788 B18048.151;47868 B18048.154;47868 B18048.192;47884 B18048.135"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-416399) 33554432, degreeTerms% "15853 1;15854 \
    -1;38101 -1;40797 -2;43346 -1;44653 -2;46793 -2;46809 -2;47567 -2;47065 -1;47662 -2;47811 -1;4\
    0863 -1;43463 -2;43628 -1;47093 -2;47676 -2;47683 -2;47824 -2;47788 -1;47868 -2;47884 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15857 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-571195) 16777216, degreeTerms% "15857 1;15860 \
    -1;36995 -1;37842 -1;40767 -1;43328 -2;40786 -1;43337 -2;43447 -1;43622 -2;40791 -1;46790 -1;4\
    7566 -1;46812 -1;47568 -2;47664 -1;47812 -2;40795 -1;46794 -1;46816 -1;47580 -1;47665 -1;4781\
    3 -2;43458 -1;47671 -1;47680 -1;47869 -1;47885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15860 B18048.197;36995 B18048.104;37842 B18048.105;40767 B18048.106;43328 B18048.107;40786 B18\
    048.108;43337 B18048.109;43447 B18048.110;43622 B18048.111;40791 B18048.112;43328 B18048.198;4\
    6790 B18048.114;47566 B18048.115;46812 B18048.116;47568 B18048.199;47664 B18048.118;47812 B180\
    48.119;40795 B18048.120;43337 B18048.200;46794 B18048.122;47568 B18048.123;46816 B18048.124;47\
    580 B18048.125;47665 B18048.126;47813 B18048.127;43458 B18048.128;43622 B18048.201;47671 B1804\
    8.175;47812 B18048.202;47680 B18048.176;47813 B18048.188;47869 B18048.177;47885 B18048.135"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15857 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-571195) 16777216, degreeTerms% "15857 1;15860 \
    -1;36995 -1;37842 -1;40791 -1;43328 -2;40795 -1;43337 -2;43458 -1;43622 -2;40767 -1;46790 -1;4\
    7566 -1;46794 -1;47568 -2;47671 -1;47812 -2;40786 -1;46812 -1;46816 -1;47580 -1;47680 -1;4781\
    3 -2;43447 -1;47664 -1;47665 -1;47869 -1;47885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15860 B18048.197;36995 B18048.104;37842 B18048.105;40767 B18048.106;43328 B18048.107;40786 B18\
    048.108;43337 B18048.109;43447 B18048.110;43622 B18048.111;40791 B18048.112;43328 B18048.198;4\
    6790 B18048.114;47566 B18048.115;46812 B18048.116;47568 B18048.199;47664 B18048.118;47812 B180\
    48.119;40795 B18048.120;43337 B18048.200;46794 B18048.122;47568 B18048.123;46816 B18048.124;47\
    580 B18048.125;47665 B18048.126;47813 B18048.127;43458 B18048.128;43622 B18048.201;47671 B1804\
    8.175;47812 B18048.202;47680 B18048.176;47813 B18048.188;47869 B18048.177;47885 B18048.135"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15857 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1743965) 67108864, degreeTerms% "15857 1;1\
    5859 -1;38073 -1;40767 -1;40791 -1;43328 -1;40844 -1;43447 -1;43458 -1;43622 -1;44647 -1;4\
    6790 -2;47566 -1;47069 -2;47664 -2;47671 -2;47812 -2;44654 -1;46794 -1;46812 -1;47568 -1;4\
    7073 -1;47665 -1;47680 -1;47813 -1;47791 -1;47869 -2;47885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15859 B18048.197;38073 B18048.137;40767 B18048.106;40791 B18048.138;43328 B18048.107;40844 B18\
    048.139;43447 B18048.110;43458 B18048.140;43622 B18048.111;44647 B18048.141;46790 B18048.114;4\
    6790 B18048.203;47566 B18048.115;47069 B18048.143;47664 B18048.118;47671 B18048.204;47812 B180\
    48.119;44654 B18048.145;46794 B18048.122;46812 B18048.205;47568 B18048.123;47073 B18048.147;47\
    665 B18048.126;47680 B18048.206;47813 B18048.127;47069 B18048.207;47671 B18048.175;47664 B1804\
    8.150;47812 B18048.202;47791 B18048.151;47869 B18048.177;47869 B18048.208;47885 B18048.135"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15857 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-659221) 16777216, degreeTerms% "15857 1;15858 \
    -1;38096 -1;40786 -1;40795 -1;43337 -1;40844 -1;43447 -1;43458 -1;43622 -1;44654 -1;46812 -1;4\
    6794 -1;47568 -1;47069 -1;47664 -1;47671 -1;47812 -1;44676 -1;46816 -2;47580 -1;47073 -2;4766\
    5 -2;47680 -2;47813 -2;47791 -1;47869 -2;47885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15858 B18048.197;38096 B18048.163;40786 B18048.108;40795 B18048.156;43337 B18048.109;40844 B18\
    048.139;43447 B18048.110;43458 B18048.140;43622 B18048.111;44654 B18048.209;46812 B18048.116;4\
    6794 B18048.174;47568 B18048.199;47069 B18048.143;47664 B18048.118;47671 B18048.204;47812 B180\
    48.119;44676 B18048.165;46816 B18048.124;46816 B18048.210;47580 B18048.125;47073 B18048.147;47\
    665 B18048.126;47680 B18048.206;47813 B18048.127;47073 B18048.196;47680 B18048.176;47665 B1804\
    8.162;47813 B18048.188;47791 B18048.151;47869 B18048.177;47869 B18048.208;47885 B18048.135"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18128


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15857 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1743965) 67108864, degreeTerms% "15857 1;15859 \
    -1;38073 -1;40791 -1;40767 -1;43328 -1;44647 -1;46790 -2;47566 -1;44654 -1;46812 -1;46794 -1;4\
    7568 -1;47069 -2;47664 -2;47671 -2;47812 -2;40844 -1;43458 -1;43447 -1;43622 -1;47073 -1;4768\
    0 -1;47665 -1;47813 -1;47791 -1;47869 -2;47885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15859 B18048.197;38073 B18048.137;40767 B18048.106;40791 B18048.138;43328 B18048.107;40844 B18\
    048.139;43447 B18048.110;43458 B18048.140;43622 B18048.111;44647 B18048.141;46790 B18048.114;4\
    6790 B18048.203;47566 B18048.115;47069 B18048.143;47664 B18048.118;47671 B18048.204;47812 B180\
    48.119;44654 B18048.145;46794 B18048.122;46812 B18048.205;47568 B18048.123;47073 B18048.147;47\
    665 B18048.126;47680 B18048.206;47813 B18048.127;47069 B18048.207;47671 B18048.175;47664 B1804\
    8.150;47812 B18048.202;47791 B18048.151;47869 B18048.177;47869 B18048.208;47885 B18048.135"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15857 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-659221) 16777216, degreeTerms% "15857 1;15858 -\
    1;38096 -1;40795 -1;40786 -1;43337 -1;44654 -1;46794 -1;46812 -1;47568 -1;44676 -1;46816 -2;47\
    580 -1;47073 -2;47665 -2;47680 -2;47813 -2;40844 -1;43458 -1;43447 -1;43622 -1;47069 -1;47671 \
    -1;47664 -1;47812 -1;47791 -1;47869 -2;47885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15858 B18048.197;38096 B18048.163;40786 B18048.108;40795 B18048.156;43337 B18048.109;40844 B18\
    048.139;43447 B18048.110;43458 B18048.140;43622 B18048.111;44654 B18048.209;46812 B18048.116;4\
    6794 B18048.174;47568 B18048.199;47069 B18048.143;47664 B18048.118;47671 B18048.204;47812 B180\
    48.119;44676 B18048.165;46816 B18048.124;46816 B18048.210;47580 B18048.125;47073 B18048.147;47\
    665 B18048.126;47680 B18048.206;47813 B18048.127;47073 B18048.196;47680 B18048.176;47665 B1804\
    8.162;47813 B18048.188;47791 B18048.151;47869 B18048.177;47869 B18048.208;47885 B18048.135"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15861 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-490057) 16777216, degreeTerms% "15861 1;15867 -\
    1;36996 -1;37844 -1;40764 -1;43330 -1;40787 -1;43341 -1;43442 -1;43623 -1;40792 -1;43348 -1;46\
    786 -1;47570 -1;46813 -1;47585 -1;47660 -1;47814 -1;40798 -1;43351 -1;46788 -1;47571 -1;46817 \
    -1;47587 -1;47661 -1;47815 -1;43459 -1;43629 -1;47670 -1;47825 -1;47681 -1;47832 -1;47867 -1;4\
    7886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15867 B18048.153;36996 B18048.104;37844 B18048.105;40764 B18048.106;43330 B18048.107;40787 B18\
    048.108;43341 B18048.109;43442 B18048.110;43623 B18048.111;40792 B18048.112;43348 B18048.113;4\
    6786 B18048.114;47570 B18048.115;46813 B18048.116;47585 B18048.117;47660 B18048.180;47814 B180\
    48.119;40798 B18048.120;43351 B18048.121;46788 B18048.122;47571 B18048.123;46817 B18048.124;47\
    587 B18048.125;47661 B18048.181;47815 B18048.127;43459 B18048.128;43629 B18048.129;47670 B1804\
    8.175;47825 B18048.131;47681 B18048.176;47832 B18048.133;47867 B18048.177;47886 B18048.135"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15861 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1273279) 67108864, degreeTerms% "15861 1;15\
    866 -1;37004 -1;37844 -1;40808 -1;43330 -1;40827 -1;43341 -1;43470 -1;43623 -1;40817 -1;43\
    348 -1;46826 -1;47570 -1;46845 -1;47585 -1;47687 -1;47814 -1;40830 -1;43351 -1;46832 -1;47\
    571 -1;46854 -1;47587 -1;47689 -1;47815 -1;43482 -1;43629 -1;47694 -1;47825 -1;47703 -1;47\
    832 -1;47872 -1;47886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15866 B18048.153;37004 B18048.155;37844 B18048.105;40808 B18048.138;43330 B18048.107;40827 B18\
    048.156;43341 B18048.109;43470 B18048.140;43623 B18048.111;40817 B18048.157;43348 B18048.113;4\
    6826 B18048.142;47570 B18048.115;46845 B18048.174;47585 B18048.117;47687 B18048.144;47814 B180\
    48.119;40830 B18048.159;43351 B18048.121;46832 B18048.146;47571 B18048.123;46854 B18048.160;47\
    587 B18048.125;47689 B18048.148;47815 B18048.127;43482 B18048.161;43629 B18048.129;47694 B1804\
    8.182;47825 B18048.131;47703 B18048.183;47832 B18048.133;47872 B18048.211;47886 B18048.135"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15861 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1803097) 67108864, degreeTerms% "15861 1;15\
    865 -1;38067 -1;40764 -1;40808 -1;43330 -1;40836 -1;43442 -1;43470 -1;43623 -1;44636 -1;46\
    786 -1;46826 -1;47570 -1;47049 -1;47660 -1;47687 -1;47814 -1;44644 -1;46788 -1;46832 -1;47\
    571 -1;47062 -1;47661 -1;47689 -1;47815 -1;47056 -1;47670 -1;47694 -1;47825 -1;47778 -1;47\
    867 -1;47872 -1;47886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15865 B18048.153;38067 B18048.137;40764 B18048.106;40808 B18048.138;43330 B18048.107;40836 B18\
    048.139;43442 B18048.110;43470 B18048.140;43623 B18048.111;44636 B18048.141;46786 B18048.114;4\
    6826 B18048.142;47570 B18048.115;47049 B18048.143;47660 B18048.180;47687 B18048.144;47814 B180\
    48.119;44644 B18048.145;46788 B18048.122;46832 B18048.146;47571 B18048.123;47062 B18048.147;47\
    661 B18048.181;47689 B18048.148;47815 B18048.127;47056 B18048.149;47670 B18048.175;47694 B1804\
    8.182;47825 B18048.131;47778 B18048.151;47867 B18048.177;47872 B18048.211;47886 B18048.135"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15861 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1363557) 67108864, degreeTerms% "15861 1;15\
    864 -1;38097 -1;40787 -1;40827 -1;43341 -1;40836 -1;43442 -1;43470 -1;43623 -1;44662 -1;46\
    813 -1;46845 -1;47585 -1;47049 -1;47660 -1;47687 -1;47814 -1;44677 -1;46817 -1;46854 -1;47\
    587 -1;47062 -1;47661 -1;47689 -1;47815 -1;47081 -1;47681 -1;47703 -1;47832 -1;47778 -1;47\
    867 -1;47872 -1;47886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15864 B18048.153;38097 B18048.163;40787 B18048.108;40827 B18048.156;43341 B18048.109;40836 B18\
    048.139;43442 B18048.110;43470 B18048.140;43623 B18048.111;44662 B18048.173;46813 B18048.116;4\
    6845 B18048.174;47585 B18048.117;47049 B18048.143;47660 B18048.180;47687 B18048.144;47814 B180\
    48.119;44677 B18048.165;46817 B18048.124;46854 B18048.160;47587 B18048.125;47062 B18048.147;47\
    661 B18048.181;47689 B18048.148;47815 B18048.127;47081 B18048.166;47681 B18048.176;47703 B1804\
    8.183;47832 B18048.133;47778 B18048.151;47867 B18048.177;47872 B18048.211;47886 B18048.135"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15861 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-693183) 33554432, degreeTerms% "15861 1;15863 -\
    1;38080 -1;40792 -1;40817 -1;43348 -1;44636 -1;46786 -1;46826 -1;47570 -1;44662 -1;46813 -1;46\
    845 -1;47585 -1;47049 -1;47660 -1;47687 -1;47814 -1;40852 -1;43459 -1;43482 -1;43629 -1;47056 \
    -1;47670 -1;47694 -1;47825 -1;47081 -1;47681 -1;47703 -1;47832 -1;47778 -1;47867 -1;47872 -1;4\
    7886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15863 B18048.153;38080 B18048.168;40792 B18048.112;40817 B18048.157;43348 B18048.113;44636 B18\
    048.141;46786 B18048.114;46826 B18048.142;47570 B18048.115;44662 B18048.173;46813 B18048.116;4\
    6845 B18048.174;47585 B18048.117;47049 B18048.143;47660 B18048.180;47687 B18048.144;47814 B180\
    48.119;40852 B18048.169;43459 B18048.128;43482 B18048.161;43629 B18048.129;47056 B18048.149;47\
    670 B18048.175;47694 B18048.182;47825 B18048.131;47081 B18048.166;47681 B18048.176;47703 B1804\
    8.183;47832 B18048.133;47778 B18048.151;47867 B18048.177;47872 B18048.211;47886 B18048.135"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15861 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-695959) 33554432, degreeTerms% "15861 1;15862 -\
    1;38102 -1;40798 -1;40830 -1;43351 -1;44644 -1;46788 -1;46832 -1;47571 -1;44677 -1;46817 -1;46\
    854 -1;47587 -1;47062 -1;47661 -1;47689 -1;47815 -1;40852 -1;43459 -1;43482 -1;43629 -1;47056 \
    -1;47670 -1;47694 -1;47825 -1;47081 -1;47681 -1;47703 -1;47832 -1;47778 -1;47867 -1;47872 -1;4\
    7886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15862 B18048.153;38102 B18048.212;40798 B18048.120;40830 B18048.159;43351 B18048.121;44644 B18\
    048.145;46788 B18048.122;46832 B18048.146;47571 B18048.123;44677 B18048.165;46817 B18048.124;4\
    6854 B18048.160;47587 B18048.125;47062 B18048.147;47661 B18048.181;47689 B18048.148;47815 B180\
    48.127;40852 B18048.169;43459 B18048.128;43482 B18048.161;43629 B18048.129;47056 B18048.149;47\
    670 B18048.175;47694 B18048.182;47825 B18048.131;47081 B18048.166;47681 B18048.176;47703 B1804\
    8.183;47832 B18048.133;47778 B18048.151;47867 B18048.177;47872 B18048.211;47886 B18048.135"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15868 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2729557) 67108864, degreeTerms% "15868 1;15\
    874 -1;36997 -1;37845 -1;40768 -1;43332 -1;40783 -1;43339 -1;43445 -1;43624 -1;40793 -1;43\
    349 -1;46791 -1;47573 -1;46808 -1;47582 -1;47662 -1;47816 -1;40799 -1;43352 -1;46795 -1;47\
    575 -1;46810 -1;47583 -1;47663 -1;47817 -1;43460 -1;43630 -1;47672 -1;47827 -1;47679 -1;47\
    831 -1;47868 -1;47887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15874 B18048.153;36997 B18048.104;37845 B18048.105;40768 B18048.106;43332 B18048.107;40783 B18\
    048.108;43339 B18048.109;43445 B18048.110;43624 B18048.111;40793 B18048.112;43349 B18048.113;4\
    6791 B18048.114;47573 B18048.115;46808 B18048.116;47582 B18048.117;47662 B18048.180;47816 B180\
    48.119;40799 B18048.120;43352 B18048.121;46795 B18048.122;47575 B18048.123;46810 B18048.124;47\
    583 B18048.125;47663 B18048.181;47817 B18048.127;43460 B18048.128;43630 B18048.129;47672 B1804\
    8.175;47827 B18048.131;47679 B18048.176;47831 B18048.133;47868 B18048.177;47887 B18048.135"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15868 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2518117) 67108864, degreeTerms% "15868 1;15\
    873 -1;37005 -1;37845 -1;40812 -1;43332 -1;40816 -1;43339 -1;43473 -1;43624 -1;40818 -1;43\
    349 -1;46835 -1;47573 -1;46829 -1;47582 -1;47691 -1;47816 -1;40831 -1;43352 -1;46839 -1;47\
    575 -1;46844 -1;47583 -1;47693 -1;47817 -1;43483 -1;43630 -1;47701 -1;47827 -1;47696 -1;47\
    831 -1;47874 -1;47887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15873 B18048.153;37005 B18048.155;37845 B18048.105;40812 B18048.138;43332 B18048.107;40816 B18\
    048.156;43339 B18048.109;43473 B18048.140;43624 B18048.111;40818 B18048.193;43349 B18048.113;4\
    6835 B18048.142;47573 B18048.115;46829 B18048.158;47582 B18048.117;47691 B18048.144;47816 B180\
    48.119;40831 B18048.159;43352 B18048.121;46839 B18048.146;47575 B18048.123;46844 B18048.160;47\
    583 B18048.125;47693 B18048.148;47817 B18048.127;43483 B18048.195;43630 B18048.129;47701 B1804\
    8.182;47827 B18048.131;47696 B18048.183;47831 B18048.133;47874 B18048.178;47887 B18048.135"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15868 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-129235) 4194304, degreeTerms% "15868 1;15872 -\
    1;38074 -1;40768 -1;40812 -1;43332 -1;40840 -1;43445 -1;43473 -1;43624 -1;44648 -1;46791 -1;46\
    835 -1;47573 -1;47053 -1;47662 -1;47691 -1;47816 -1;44655 -1;46795 -1;46839 -1;47575 -1;47066 \
    -1;47663 -1;47693 -1;47817 -1;47078 -1;47672 -1;47701 -1;47827 -1;47781 -1;47868 -1;47874 -1;4\
    7887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15872 B18048.153;38074 B18048.137;40768 B18048.106;40812 B18048.138;43332 B18048.107;40840 B18\
    048.139;43445 B18048.110;43473 B18048.140;43624 B18048.111;44648 B18048.141;46791 B18048.114;4\
    6835 B18048.142;47573 B18048.115;47053 B18048.213;47662 B18048.180;47691 B18048.144;47816 B180\
    48.119;44655 B18048.145;46795 B18048.122;46839 B18048.146;47575 B18048.123;47066 B18048.147;47\
    663 B18048.181;47693 B18048.148;47817 B18048.127;47078 B18048.149;47672 B18048.175;47701 B1804\
    8.182;47827 B18048.131;47781 B18048.214;47868 B18048.177;47874 B18048.178;47887 B18048.135"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15868 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1655861) 67108864, degreeTerms% "15868 1;1\
    5871 -1;38079 -1;40783 -1;40816 -1;43339 -1;40840 -1;43445 -1;43473 -1;43624 -1;44640 -1;4\
    6808 -1;46829 -1;47582 -1;47053 -1;47662 -1;47691 -1;47816 -1;44661 -1;46810 -1;46844 -1;4\
    7583 -1;47066 -1;47663 -1;47693 -1;47817 -1;47059 -1;47679 -1;47696 -1;47831 -1;47781 -1;4\
    7868 -1;47874 -1;47887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15871 B18048.153;38079 B18048.163;40783 B18048.108;40816 B18048.156;43339 B18048.109;40840 B18\
    048.139;43445 B18048.110;43473 B18048.140;43624 B18048.111;44640 B18048.164;46808 B18048.116;4\
    6829 B18048.158;47582 B18048.117;47053 B18048.213;47662 B18048.180;47691 B18048.144;47816 B180\
    48.119;44661 B18048.165;46810 B18048.124;46844 B18048.160;47583 B18048.125;47066 B18048.147;47\
    663 B18048.181;47693 B18048.148;47817 B18048.127;47059 B18048.166;47679 B18048.176;47696 B1804\
    8.183;47831 B18048.133;47781 B18048.214;47868 B18048.177;47874 B18048.178;47887 B18048.135"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15868 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2210751) 67108864, degreeTerms% "15868 1;1\
    5870 -1;38081 -1;40793 -1;40818 -1;43349 -1;44648 -1;46791 -1;46835 -1;47573 -1;44640 -1;4\
    6808 -1;46829 -1;47582 -1;47053 -1;47662 -1;47691 -1;47816 -1;40853 -1;43460 -1;43483 -1;4\
    3630 -1;47078 -1;47672 -1;47701 -1;47827 -1;47059 -1;47679 -1;47696 -1;47831 -1;47781 -1;4\
    7868 -1;47874 -1;47887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15870 B18048.153;38081 B18048.215;40793 B18048.112;40818 B18048.193;43349 B18048.113;44648 B18\
    048.141;46791 B18048.114;46835 B18048.142;47573 B18048.115;44640 B18048.164;46808 B18048.116;4\
    6829 B18048.158;47582 B18048.117;47053 B18048.213;47662 B18048.180;47691 B18048.144;47816 B180\
    48.119;40853 B18048.216;43460 B18048.128;43483 B18048.195;43630 B18048.129;47078 B18048.149;47\
    672 B18048.175;47701 B18048.182;47827 B18048.131;47059 B18048.166;47679 B18048.176;47696 B1804\
    8.183;47831 B18048.133;47781 B18048.214;47868 B18048.177;47874 B18048.178;47887 B18048.135"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15868 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1941923) 67108864, degreeTerms% "15868 1;1\
    5869 -1;38103 -1;40799 -1;40831 -1;43352 -1;44655 -1;46795 -1;46839 -1;47575 -1;44661 -1;4\
    6810 -1;46844 -1;47583 -1;47066 -1;47663 -1;47693 -1;47817 -1;40853 -1;43460 -1;43483 -1;4\
    3630 -1;47078 -1;47672 -1;47701 -1;47827 -1;47059 -1;47679 -1;47696 -1;47831 -1;47781 -1;4\
    7868 -1;47874 -1;47887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15869 B18048.153;38103 B18048.212;40799 B18048.120;40831 B18048.159;43352 B18048.121;44655 B18\
    048.145;46795 B18048.122;46839 B18048.146;47575 B18048.123;44661 B18048.165;46810 B18048.124;4\
    6844 B18048.160;47583 B18048.125;47066 B18048.147;47663 B18048.181;47693 B18048.148;47817 B180\
    48.127;40853 B18048.216;43460 B18048.128;43483 B18048.195;43630 B18048.129;47078 B18048.149;47\
    672 B18048.175;47701 B18048.182;47827 B18048.131;47059 B18048.166;47679 B18048.176;47696 B1804\
    8.183;47831 B18048.133;47781 B18048.214;47868 B18048.177;47874 B18048.178;47887 B18048.135"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15875 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1612831) 67108864, degreeTerms% "15875 1;1\
    5878 -1;37006 -1;37849 -1;40813 -2;43358 -2;40832 -2;43365 -2;43476 -2;43631 -2;46825 -1;4\
    7594 -1;46840 -2;47598 -2;47686 -2;47834 -2;46855 -1;47606 -1;47697 -2;47841 -2;47870 -1;4\
    7888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15878 B18048.103;37006 B18048.104;37849 B18048.105;40813 B18048.106;43358 B18048.107;40832 B18\
    048.108;43365 B18048.109;43476 B18048.110;43631 B18048.111;40813 B18048.112;43358 B18048.113;4\
    6825 B18048.114;47594 B18048.115;46840 B18048.170;47598 B18048.171;47686 B18048.180;47834 B180\
    48.119;40832 B18048.120;43365 B18048.121;46840 B18048.122;47598 B18048.123;46855 B18048.124;47\
    606 B18048.125;47697 B18048.181;47841 B18048.127;43476 B18048.128;43631 B18048.129;47686 B1804\
    8.175;47834 B18048.131;47697 B18048.176;47841 B18048.133;47870 B18048.177;47888 B18048.135"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1612831) 67108864, degreeTerms% "15875 1;1\
    5878 -1;37006 -1;37849 -1;40813 -2;43358 -2;40832 -2;43365 -2;43476 -2;43631 -2;46825 -1;4\
    7594 -1;46840 -2;47598 -2;47686 -2;47834 -2;46855 -1;47606 -1;47697 -2;47841 -2;47870 -1;4\
    7888 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows18128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18144


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15875 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1763415) 67108864, degreeTerms% "15875 1;15877 \
    -1;38075 -1;40813 -2;43358 -1;40845 -1;43476 -2;43631 -1;44635 -1;46825 -2;47594 -1;47048 -2;4\
    7686 -4;47834 -2;44656 -1;46840 -2;47598 -1;47074 -1;47697 -2;47841 -1;47776 -1;47870 -2;4788\
    8 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15877 B18048.172;38075 B18048.137;40813 B18048.106;40813 B18048.138;43358 B18048.107;40845 B18\
    048.139;43476 B18048.110;43476 B18048.140;43631 B18048.111;44635 B18048.141;46825 B18048.114;4\
    6825 B18048.142;47594 B18048.115;47048 B18048.143;47686 B18048.180;47686 B18048.204;47834 B180\
    48.119;44656 B18048.145;46840 B18048.122;46840 B18048.146;47598 B18048.123;47074 B18048.147;47\
    697 B18048.181;47697 B18048.206;47841 B18048.127;47048 B18048.149;47686 B18048.175;47686 B1804\
    8.182;47834 B18048.131;47776 B18048.151;47870 B18048.177;47870 B18048.211;47888 B18048.135"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15875 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-383221) 16777216, degreeTerms% "15875 1;15876 -\
    1;38104 -1;40832 -2;43365 -1;40845 -1;43476 -2;43631 -1;44656 -1;46840 -2;47598 -1;47048 -1;47\
    686 -2;47834 -1;44678 -1;46855 -2;47606 -1;47074 -2;47697 -4;47841 -2;47776 -1;47870 -2;47888 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15876 B18048.172;38104 B18048.163;40832 B18048.108;40832 B18048.156;43365 B18048.109;40845 B18\
    048.139;43476 B18048.110;43476 B18048.140;43631 B18048.111;44656 B18048.173;46840 B18048.170;4\
    6840 B18048.174;47598 B18048.171;47048 B18048.143;47686 B18048.180;47686 B18048.204;47834 B180\
    48.119;44678 B18048.165;46855 B18048.124;46855 B18048.160;47606 B18048.125;47074 B18048.147;47\
    697 B18048.181;47697 B18048.206;47841 B18048.127;47074 B18048.166;47697 B18048.176;47697 B1804\
    8.183;47841 B18048.133;47776 B18048.151;47870 B18048.177;47870 B18048.211;47888 B18048.135"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15875 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1763415) 67108864, degreeTerms% "15875 1;15877 \
    -1;38075 -1;40813 -2;43358 -1;44635 -1;46825 -2;47594 -1;44656 -1;46840 -2;47598 -1;47048 -2;4\
    7686 -4;47834 -2;40845 -1;43476 -2;43631 -1;47074 -1;47697 -2;47841 -1;47776 -1;47870 -2;4788\
    8 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15877 B18048.172;38075 B18048.137;40813 B18048.106;40813 B18048.138;43358 B18048.107;40845 B18\
    048.139;43476 B18048.110;43476 B18048.140;43631 B18048.111;44635 B18048.141;46825 B18048.114;4\
    6825 B18048.142;47594 B18048.115;47048 B18048.143;47686 B18048.180;47686 B18048.204;47834 B180\
    48.119;44656 B18048.145;46840 B18048.122;46840 B18048.146;47598 B18048.123;47074 B18048.147;47\
    697 B18048.181;47697 B18048.206;47841 B18048.127;47048 B18048.149;47686 B18048.175;47686 B1804\
    8.182;47834 B18048.131;47776 B18048.151;47870 B18048.177;47870 B18048.211;47888 B18048.135"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15875 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-383221) 16777216, degreeTerms% "15875 1;15876 -\
    1;38104 -1;40832 -2;43365 -1;44656 -1;46840 -2;47598 -1;44678 -1;46855 -2;47606 -1;47074 -2;47\
    697 -4;47841 -2;40845 -1;43476 -2;43631 -1;47048 -1;47686 -2;47834 -1;47776 -1;47870 -2;47888 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15876 B18048.172;38104 B18048.163;40832 B18048.108;40832 B18048.156;43365 B18048.109;40845 B18\
    048.139;43476 B18048.110;43476 B18048.140;43631 B18048.111;44656 B18048.173;46840 B18048.170;4\
    6840 B18048.174;47598 B18048.171;47048 B18048.143;47686 B18048.180;47686 B18048.204;47834 B180\
    48.119;44678 B18048.165;46855 B18048.124;46855 B18048.160;47606 B18048.125;47074 B18048.147;47\
    697 B18048.181;47697 B18048.206;47841 B18048.127;47074 B18048.166;47697 B18048.176;47697 B1804\
    8.183;47841 B18048.133;47776 B18048.151;47870 B18048.177;47870 B18048.211;47888 B18048.135"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15879 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1513361) 67108864, degreeTerms% "15879 1;15883 \
    -1;37007 -1;37850 -1;40814 -1;43359 -1;40833 -1;43366 -1;43477 -1;43632 -1;40819 -2;43361 -2;4\
    6827 -2;47595 -2;46846 -2;47602 -2;47688 -2;47836 -2;43479 -1;43633 -1;47690 -1;47837 -1;4769\
    9 -1;47842 -1;47871 -1;47889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15883 B18048.103;37007 B18048.104;37850 B18048.105;40814 B18048.106;43359 B18048.107;40833 B18\
    048.108;43366 B18048.109;43477 B18048.110;43632 B18048.111;40819 B18048.112;43361 B18048.113;4\
    6827 B18048.114;47595 B18048.115;46846 B18048.170;47602 B18048.171;47688 B18048.180;47836 B180\
    48.119;40819 B18048.120;43361 B18048.121;46827 B18048.122;47595 B18048.123;46846 B18048.217;47\
    602 B18048.218;47688 B18048.181;47836 B18048.127;43479 B18048.128;43633 B18048.129;47690 B1804\
    8.175;47837 B18048.131;47699 B18048.176;47842 B18048.133;47871 B18048.177;47889 B18048.135"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1513361) 67108864, degreeTerms% "15879 1;15883 \
    -1;37007 -1;37850 -1;40814 -1;43359 -1;40833 -1;43366 -1;43477 -1;43632 -1;40819 -2;43361 -2;4\
    6827 -2;47595 -2;46846 -2;47602 -2;47688 -2;47836 -2;43479 -1;43633 -1;47690 -1;47837 -1;4769\
    9 -1;47842 -1;47871 -1;47889 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15879 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1547221) 67108864, degreeTerms% "15879 1;15882 \
    -1;38076 -1;40814 -2;43359 -1;40846 -1;43477 -2;43632 -1;44637 -2;46827 -4;47595 -2;47050 -2;4\
    7688 -4;47836 -2;47052 -1;47690 -2;47837 -1;47777 -1;47871 -2;47889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15882 B18048.153;38076 B18048.137;40814 B18048.106;40814 B18048.138;43359 B18048.107;40846 B18\
    048.139;43477 B18048.110;43477 B18048.140;43632 B18048.111;44637 B18048.141;46827 B18048.114;4\
    6827 B18048.142;47595 B18048.115;47050 B18048.143;47688 B18048.180;47688 B18048.204;47836 B180\
    48.119;44637 B18048.145;46827 B18048.122;46827 B18048.146;47595 B18048.123;47050 B18048.147;47\
    688 B18048.181;47688 B18048.206;47836 B18048.127;47052 B18048.149;47690 B18048.175;47690 B1804\
    8.182;47837 B18048.131;47777 B18048.151;47871 B18048.177;47871 B18048.211;47889 B18048.135"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15879 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-932537) 33554432, degreeTerms% "15879 1;15881 -\
    1;38105 -1;40833 -2;43366 -1;40846 -1;43477 -2;43632 -1;44663 -2;46846 -4;47602 -2;47050 -2;47\
    688 -4;47836 -2;47076 -1;47699 -2;47842 -1;47777 -1;47871 -2;47889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15881 B18048.153;38105 B18048.163;40833 B18048.108;40833 B18048.156;43366 B18048.109;40846 B18\
    048.139;43477 B18048.110;43477 B18048.140;43632 B18048.111;44663 B18048.173;46846 B18048.170;4\
    6846 B18048.174;47602 B18048.171;47050 B18048.143;47688 B18048.180;47688 B18048.204;47836 B180\
    48.119;44663 B18048.219;46846 B18048.217;46846 B18048.210;47602 B18048.218;47050 B18048.147;47\
    688 B18048.181;47688 B18048.206;47836 B18048.127;47076 B18048.166;47699 B18048.176;47699 B1804\
    8.183;47842 B18048.133;47777 B18048.151;47871 B18048.177;47871 B18048.211;47889 B18048.135"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15879 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1482907) 67108864, degreeTerms% "15879 1;15880 \
    -1;38082 -1;40819 -2;43361 -1;44637 -1;46827 -2;47595 -1;44663 -1;46846 -2;47602 -1;47050 -1;4\
    7688 -2;47836 -1;40848 -1;43479 -2;43633 -1;47052 -1;47690 -2;47837 -1;47076 -1;47699 -2;4784\
    2 -1;47777 -1;47871 -2;47889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15880 B18048.167;38082 B18048.168;40819 B18048.112;40819 B18048.157;43361 B18048.113;44637 B18\
    048.141;46827 B18048.114;46827 B18048.142;47595 B18048.115;44663 B18048.173;46846 B18048.170;4\
    6846 B18048.174;47602 B18048.171;47050 B18048.143;47688 B18048.180;47688 B18048.204;47836 B180\
    48.119;40848 B18048.169;43479 B18048.128;43479 B18048.161;43633 B18048.129;47052 B18048.149;47\
    690 B18048.175;47690 B18048.182;47837 B18048.131;47076 B18048.166;47699 B18048.176;47699 B1804\
    8.183;47842 B18048.133;47777 B18048.151;47871 B18048.177;47871 B18048.211;47889 B18048.135"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1482907) 67108864, degreeTerms% "15879 1;15880 \
    -1;38082 -1;40819 -2;43361 -1;44637 -1;46827 -2;47595 -1;44663 -1;46846 -2;47602 -1;47050 -1;4\
    7688 -2;47836 -1;40848 -1;43479 -2;43633 -1;47052 -1;47690 -2;47837 -1;47076 -1;47699 -2;4784\
    2 -1;47777 -1;47871 -2;47889 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (3, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15884 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-235947) 67108864, degreeTerms% "15884 1;15886 \
    -1;37008 -1;37851 -1;40820 -4;43362 -4;43480 -2;43634 -2;46830 -2;47597 -2;46842 -2;47600 -2;4\
    7692 -4;47839 -4;47873 -1;47890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15886 B18048.103;37008 B18048.104;37851 B18048.105;40820 B18048.106;43362 B18048.107;40820 B18\
    048.220;43362 B18048.221;43480 B18048.110;43634 B18048.111;40820 B18048.112;43362 B18048.113;4\
    6830 B18048.114;47597 B18048.115;46842 B18048.116;47600 B18048.117;47692 B18048.180;47839 B180\
    48.119;40820 B18048.222;43362 B18048.223;46842 B18048.122;47600 B18048.123;46830 B18048.124;47\
    597 B18048.125;47692 B18048.224;47839 B18048.225;43480 B18048.128;43634 B18048.129;47692 B1804\
    8.175;47839 B18048.131;47692 B18048.226;47839 B18048.227;47873 B18048.177;47890 B18048.135"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-235947) 67108864, degreeTerms% "15884 1;15886 \
    -1;37008 -1;37851 -1;40820 -4;43362 -4;43480 -2;43634 -2;46830 -2;47597 -2;46842 -2;47600 -2;4\
    7692 -4;47839 -4;47873 -1;47890 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (3, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15884 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-155385) 33554432, degreeTerms% "15884 1;15885 \
    -1;38083 -1;40820 -2;43362 -1;40849 -1;43480 -2;43634 -1;44641 -1;46830 -2;47597 -1;47054 -3;4\
    7692 -6;47839 -3;44658 -1;46842 -2;47600 -1;47780 -1;47873 -2;47890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15885 B18048.136;38083 B18048.137;40820 B18048.106;40820 B18048.138;43362 B18048.107;40849 B18\
    048.139;43480 B18048.110;43480 B18048.140;43634 B18048.111;44641 B18048.141;46830 B18048.114;4\
    6830 B18048.142;47597 B18048.115;47054 B18048.143;47692 B18048.180;47692 B18048.204;47839 B180\
    48.119;44658 B18048.145;46842 B18048.122;46842 B18048.146;47600 B18048.123;47054 B18048.228;47\
    692 B18048.224;47692 B18048.229;47839 B18048.225;47054 B18048.149;47692 B18048.175;47692 B1804\
    8.182;47839 B18048.131;47780 B18048.151;47873 B18048.177;47873 B18048.211;47890 B18048.135"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (3, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15884 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-155385) 33554432, degreeTerms% "15884 1;15885 \
    -1;38083 -1;40820 -2;43362 -1;40849 -1;43480 -2;43634 -1;44658 -1;46842 -2;47600 -1;47054 -3;4\
    7692 -6;47839 -3;44641 -1;46830 -2;47597 -1;47780 -1;47873 -2;47890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15885 B18048.136;38083 B18048.137;40820 B18048.106;40820 B18048.138;43362 B18048.107;40849 B18\
    048.139;43480 B18048.110;43480 B18048.140;43634 B18048.111;44641 B18048.141;46830 B18048.114;4\
    6830 B18048.142;47597 B18048.115;47054 B18048.143;47692 B18048.180;47692 B18048.204;47839 B180\
    48.119;44658 B18048.145;46842 B18048.122;46842 B18048.146;47600 B18048.123;47054 B18048.228;47\
    692 B18048.224;47692 B18048.229;47839 B18048.225;47054 B18048.149;47692 B18048.175;47692 B1804\
    8.182;47839 B18048.131;47780 B18048.151;47873 B18048.177;47873 B18048.211;47890 B18048.135"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (3, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15884 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-155385) 33554432, degreeTerms% "15884 1;15885 \
    -1;38083 -1;40820 -2;43362 -1;44641 -1;46830 -2;47597 -1;44658 -1;46842 -2;47600 -1;47054 -3;4\
    7692 -6;47839 -3;40849 -1;43480 -2;43634 -1;47780 -1;47873 -2;47890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15885 B18048.136;38083 B18048.137;40820 B18048.106;40820 B18048.138;43362 B18048.107;40849 B18\
    048.139;43480 B18048.110;43480 B18048.140;43634 B18048.111;44641 B18048.141;46830 B18048.114;4\
    6830 B18048.142;47597 B18048.115;47054 B18048.143;47692 B18048.180;47692 B18048.204;47839 B180\
    48.119;44658 B18048.145;46842 B18048.122;46842 B18048.146;47600 B18048.123;47054 B18048.228;47\
    692 B18048.224;47692 B18048.229;47839 B18048.225;47054 B18048.149;47692 B18048.175;47692 B1804\
    8.182;47839 B18048.131;47780 B18048.151;47873 B18048.177;47873 B18048.211;47890 B18048.135"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (3, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15884 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-155385) 33554432, degreeTerms% "15884 1;15885 \
    -1;38083 -1;40820 -2;43362 -1;44658 -1;46842 -2;47600 -1;44641 -1;46830 -2;47597 -1;47054 -3;4\
    7692 -6;47839 -3;40849 -1;43480 -2;43634 -1;47780 -1;47873 -2;47890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15885 B18048.136;38083 B18048.137;40820 B18048.106;40820 B18048.138;43362 B18048.107;40849 B18\
    048.139;43480 B18048.110;43480 B18048.140;43634 B18048.111;44641 B18048.141;46830 B18048.114;4\
    6830 B18048.142;47597 B18048.115;47054 B18048.143;47692 B18048.180;47692 B18048.204;47839 B180\
    48.119;44658 B18048.145;46842 B18048.122;46842 B18048.146;47600 B18048.123;47054 B18048.228;47\
    692 B18048.224;47692 B18048.229;47839 B18048.225;47054 B18048.149;47692 B18048.175;47692 B1804\
    8.182;47839 B18048.131;47780 B18048.151;47873 B18048.177;47873 B18048.211;47890 B18048.135"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18160


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15887 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4315397) 67108864, degreeTerms% "15887 1;15890 \
    -1;38106 -1;40864 -1;40870 -2;43489 -2;43498 -1;43635 -1;44725 -2;47101 -2;47122 -4;47708 -4;4\
    7716 -2;47845 -2;47203 -1;47799 -1;47819 -2;47875 -2;47880 -1;47891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15890 B18048.230;38106 B18048.231;40864 B18048.232;40870 B18048.233;43489 B18048.234;40870 B18\
    048.235;43489 B18048.236;43498 B18048.237;43635 B18048.238;44725 B18048.239;47101 B18048.240;4\
    7122 B18048.241;47708 B18048.242;47122 B18048.243;47708 B18048.244;47716 B18048.245;47845 B180\
    48.246;44725 B18048.247;47101 B18048.248;47122 B18048.249;47708 B18048.250;47122 B18048.251;47\
    708 B18048.252;47716 B18048.253;47845 B18048.254;47203 B18048.255;47799 B18048.256;47819 B1804\
    8.257;47875 B18048.258;47819 B18048.259;47875 B18048.260;47880 B18048.261;47891 B18048.262"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4315397) 67108864, degreeTerms% "15887 1;15890 \
    -1;38106 -1;40864 -1;40870 -2;43489 -2;43498 -1;43635 -1;44725 -2;47101 -2;47122 -4;47708 -4;4\
    7716 -2;47845 -2;47203 -1;47799 -1;47819 -2;47875 -2;47880 -1;47891 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15887 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1861687) 33554432, degreeTerms% "15887 1;15889 \
    -1;38123 -1;40870 -2;43489 -1;40894 -1;43498 -2;43635 -1;44757 -2;47122 -4;47708 -2;47159 -2;4\
    7716 -4;47845 -2;47226 -1;47819 -2;47875 -1;47844 -1;47880 -2;47891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15889 B18048.263;38123 B18048.264;40870 B18048.233;40870 B18048.265;43489 B18048.234;40894 B18\
    048.266;43498 B18048.237;43498 B18048.267;43635 B18048.238;44757 B18048.268;47122 B18048.241;4\
    7122 B18048.269;47708 B18048.242;47159 B18048.270;47716 B18048.245;47716 B18048.271;47845 B180\
    48.246;44757 B18048.272;47122 B18048.249;47122 B18048.273;47708 B18048.250;47159 B18048.274;47\
    716 B18048.253;47716 B18048.275;47845 B18048.254;47226 B18048.276;47819 B18048.257;47819 B1804\
    8.277;47875 B18048.258;47844 B18048.278;47880 B18048.261;47880 B18048.279;47891 B18048.262"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1861687) 33554432, degreeTerms% "15887 1;15889 \
    -1;38123 -1;40870 -2;43489 -1;40894 -1;43498 -2;43635 -1;44757 -2;47122 -4;47708 -2;47159 -2;4\
    7716 -4;47845 -2;47226 -1;47819 -2;47875 -1;47844 -1;47880 -2;47891 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15887 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-617893) 16777216, degreeTerms% "15887 1;15888 -\
    1;43713 -1;44725 -2;47101 -1;44757 -2;47122 -4;47708 -2;47159 -1;47716 -2;47845 -1;44774 -1;47\
    203 -2;47799 -1;47226 -2;47819 -4;47875 -2;47844 -1;47880 -2;47891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15888 B18048.280;43713 B18048.281;44725 B18048.239;44725 B18048.282;47101 B18048.240;44757 B18\
    048.268;47122 B18048.241;47122 B18048.269;47708 B18048.242;44757 B18048.283;47122 B18048.243;4\
    7122 B18048.284;47708 B18048.244;47159 B18048.270;47716 B18048.245;47716 B18048.271;47845 B180\
    48.246;44774 B18048.285;47203 B18048.255;47203 B18048.286;47799 B18048.256;47226 B18048.276;47\
    819 B18048.257;47819 B18048.277;47875 B18048.258;47226 B18048.287;47819 B18048.259;47819 B1804\
    8.288;47875 B18048.260;47844 B18048.278;47880 B18048.261;47880 B18048.279;47891 B18048.262"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-617893) 16777216, degreeTerms% "15887 1;15888 -\
    1;43713 -1;44725 -2;47101 -1;44757 -2;47122 -4;47708 -2;47159 -1;47716 -2;47845 -1;44774 -1;47\
    203 -2;47799 -1;47226 -2;47819 -4;47875 -2;47844 -1;47880 -2;47891 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15891 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3291571) 67108864, degreeTerms% "15891 1;15895 \
    -1;38107 -1;40865 -2;43490 -1;40871 -1;43491 -2;43636 -1;44726 -2;47103 -4;47709 -2;47123 -2;4\
    7710 -4;47846 -2;47204 -1;47801 -2;47876 -1;47820 -1;47877 -2;47892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15895 B18048.289;38107 B18048.231;40865 B18048.232;40865 B18048.233;43490 B18048.234;40871 B18\
    048.235;43491 B18048.236;43491 B18048.237;43636 B18048.238;44726 B18048.239;47103 B18048.240;4\
    7103 B18048.241;47709 B18048.242;47123 B18048.243;47710 B18048.244;47710 B18048.245;47846 B180\
    48.246;44726 B18048.247;47103 B18048.248;47103 B18048.249;47709 B18048.250;47123 B18048.251;47\
    710 B18048.252;47710 B18048.253;47846 B18048.254;47204 B18048.255;47801 B18048.256;47801 B1804\
    8.257;47876 B18048.258;47820 B18048.259;47877 B18048.290;47877 B18048.261;47892 B18048.262"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15891 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-226953) 8388608, degreeTerms% "15891 1;1589\
    4 -1;38110 -1;40865 -1;40874 -1;43490 -1;40878 -1;43491 -1;43501 -1;43636 -1;44732 -2;4710\
    3 -2;47126 -2;47709 -2;47133 -2;47710 -2;47720 -2;47846 -2;47209 -1;47801 -1;47822 -1;4787\
    6 -1;47828 -1;47877 -1;47883 -1;47892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15894 B18048.291;38110 B18048.292;40865 B18048.232;40874 B18048.265;43490 B18048.234;40878 B18\
    048.293;43491 B18048.236;43501 B18048.267;43636 B18048.238;44732 B18048.282;47103 B18048.240;4\
    7126 B18048.269;47709 B18048.242;47133 B18048.284;47710 B18048.244;47720 B18048.271;47846 B180\
    48.246;44732 B18048.294;47103 B18048.248;47126 B18048.273;47709 B18048.250;47133 B18048.295;47\
    710 B18048.252;47720 B18048.275;47846 B18048.254;47209 B18048.286;47801 B18048.256;47822 B1804\
    8.277;47876 B18048.258;47828 B18048.288;47877 B18048.290;47883 B18048.279;47892 B18048.262"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-226953) 8388608, degreeTerms% "15891 1;1589\
    4 -1;38110 -1;40865 -1;40874 -1;43490 -1;40878 -1;43491 -1;43501 -1;43636 -1;44732 -2;4710\
    3 -2;47126 -2;47709 -2;47133 -2;47710 -2;47720 -2;47846 -2;47209 -1;47801 -1;47822 -1;4787\
    6 -1;47828 -1;47877 -1;47883 -1;47892 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15891 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-272867) 33554432, degreeTerms% "15891 1;15893 -\
    1;38124 -1;40871 -1;40878 -2;43491 -2;43501 -1;43636 -1;44758 -2;47123 -2;47133 -4;47710 -4;47\
    720 -2;47846 -2;47227 -1;47820 -1;47828 -2;47877 -2;47883 -1;47892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15893 B18048.289;38124 B18048.296;40871 B18048.235;40878 B18048.293;43491 B18048.236;40878 B18\
    048.266;43491 B18048.237;43501 B18048.267;43636 B18048.238;44758 B18048.283;47123 B18048.243;4\
    7133 B18048.284;47710 B18048.244;47133 B18048.270;47710 B18048.245;47720 B18048.271;47846 B180\
    48.246;44758 B18048.297;47123 B18048.251;47133 B18048.295;47710 B18048.252;47133 B18048.274;47\
    710 B18048.253;47720 B18048.275;47846 B18048.254;47227 B18048.287;47820 B18048.259;47828 B1804\
    8.288;47877 B18048.290;47828 B18048.278;47877 B18048.261;47883 B18048.279;47892 B18048.262"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15891 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1960495) 67108864, degreeTerms% "15891 1;1\
    5892 -1;43714 -1;44726 -1;44732 -2;47103 -2;47126 -1;47709 -1;44758 -1;47123 -1;47133 -2;4\
    7710 -2;47720 -1;47846 -1;44775 -1;47204 -1;47209 -2;47801 -2;47822 -1;47876 -1;47227 -1;4\
    7820 -1;47828 -2;47877 -2;47883 -1;47892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15892 B18048.280;43714 B18048.281;44726 B18048.239;44732 B18048.282;47103 B18048.240;44732 B18\
    048.268;47103 B18048.241;47126 B18048.269;47709 B18048.242;44758 B18048.283;47123 B18048.243;4\
    7133 B18048.284;47710 B18048.244;47133 B18048.270;47710 B18048.245;47720 B18048.271;47846 B180\
    48.246;44775 B18048.285;47204 B18048.255;47209 B18048.286;47801 B18048.256;47209 B18048.276;47\
    801 B18048.257;47822 B18048.277;47876 B18048.258;47227 B18048.287;47820 B18048.259;47828 B1804\
    8.288;47877 B18048.290;47828 B18048.278;47877 B18048.261;47883 B18048.279;47892 B18048.262"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1960495) 67108864, degreeTerms% "15891 1;1\
    5892 -1;43714 -1;44726 -1;44732 -2;47103 -2;47126 -1;47709 -1;44758 -1;47123 -1;47133 -2;4\
    7710 -2;47720 -1;47846 -1;44775 -1;47204 -1;47209 -2;47801 -2;47822 -1;47876 -1;47227 -1;4\
    7820 -1;47828 -2;47877 -2;47883 -1;47892 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15896 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1632883) 67108864, degreeTerms% "15896 1;1\
    5901 -1;38108 -1;40866 -1;40872 -2;43492 -2;43499 -1;43637 -1;44718 -1;47102 -1;47111 -2;4\
    7710 -2;47717 -1;47847 -1;44727 -1;47104 -1;47124 -2;47711 -2;47719 -1;47848 -1;47196 -1;4\
    7800 -1;47808 -2;47877 -2;47882 -1;47893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15901 B18048.289;38108 B18048.231;40866 B18048.232;40872 B18048.233;43492 B18048.234;40872 B18\
    048.235;43492 B18048.236;43499 B18048.237;43637 B18048.238;44718 B18048.239;47102 B18048.240;4\
    7111 B18048.241;47710 B18048.298;47111 B18048.243;47710 B18048.299;47717 B18048.245;47847 B180\
    48.246;44727 B18048.247;47104 B18048.248;47124 B18048.249;47711 B18048.300;47124 B18048.251;47\
    711 B18048.301;47719 B18048.253;47848 B18048.254;47196 B18048.255;47800 B18048.256;47808 B1804\
    8.257;47877 B18048.258;47808 B18048.259;47877 B18048.260;47882 B18048.302;47893 B18048.262"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15896 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-32207) 1048576, degreeTerms% "15896 1;1590\
    0 -1;38111 -1;40866 -1;40879 -2;43492 -2;43504 -1;43637 -1;44729 -1;47102 -1;47130 -2;4771\
    0 -2;47724 -1;47847 -1;44733 -1;47104 -1;47134 -2;47711 -2;47725 -1;47848 -1;47206 -1;4780\
    0 -1;47825 -2;47877 -2;47886 -1;47893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15900 B18048.289;38111 B18048.292;40866 B18048.232;40879 B18048.265;43492 B18048.234;40879 B18\
    048.293;43492 B18048.236;43504 B18048.267;43637 B18048.238;44729 B18048.282;47102 B18048.240;4\
    7130 B18048.269;47710 B18048.298;47130 B18048.284;47710 B18048.299;47724 B18048.271;47847 B180\
    48.246;44733 B18048.294;47104 B18048.248;47134 B18048.273;47711 B18048.300;47134 B18048.295;47\
    711 B18048.301;47725 B18048.275;47848 B18048.254;47206 B18048.286;47800 B18048.256;47825 B1804\
    8.277;47877 B18048.258;47825 B18048.288;47877 B18048.260;47886 B18048.279;47893 B18048.262"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15896 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-547079) 16777216, degreeTerms% "15896 1;15\
    899 -1;38125 -1;40872 -1;40879 -1;43492 -1;40895 -1;43499 -1;43504 -1;43637 -1;44750 -1;47\
    111 -1;47130 -1;47710 -1;47153 -1;47717 -1;47724 -1;47847 -1;44759 -1;47124 -1;47134 -1;47\
    711 -1;47160 -1;47719 -1;47725 -1;47848 -1;47221 -1;47808 -1;47825 -1;47877 -1;47840 -1;47\
    882 -1;47886 -1;47893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15899 B18048.263;38125 B18048.264;40872 B18048.233;40879 B18048.265;43492 B18048.234;40895 B18\
    048.266;43499 B18048.237;43504 B18048.267;43637 B18048.238;44750 B18048.268;47111 B18048.241;4\
    7130 B18048.269;47710 B18048.298;47153 B18048.270;47717 B18048.245;47724 B18048.271;47847 B180\
    48.246;44759 B18048.272;47124 B18048.249;47134 B18048.273;47711 B18048.300;47160 B18048.274;47\
    719 B18048.253;47725 B18048.275;47848 B18048.254;47221 B18048.276;47808 B18048.257;47825 B1804\
    8.277;47877 B18048.258;47840 B18048.278;47882 B18048.302;47886 B18048.279;47893 B18048.262"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-547079) 16777216, degreeTerms% "15896 1;15\
    899 -1;38125 -1;40872 -1;40879 -1;43492 -1;40895 -1;43499 -1;43504 -1;43637 -1;44750 -1;47\
    111 -1;47130 -1;47710 -1;47153 -1;47717 -1;47724 -1;47847 -1;44759 -1;47124 -1;47134 -1;47\
    711 -1;47160 -1;47719 -1;47725 -1;47848 -1;47221 -1;47808 -1;47825 -1;47877 -1;47840 -1;47\
    882 -1;47886 -1;47893 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows18160
end
end
end
