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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows16704
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Replay.Keys.P077
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P066

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0268 -/
section
/- ENReplay.Batches.Degree.B0268 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17152


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14906 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-852159) 67108864, degreeTerms% "14906 1;14912 -\
    1;26386 -1;30149 -1;30161 -1;36347 -1;33755 -1;36518 -1;41416 -1;42670 -1;33766 -1;41407 -1;36\
    537 -1;42684 -1;45267 -1;45960 -1;45971 -1;46785 -1;37441 -1;41729 -1;41744 -1;46043 -1;42284 \
    -1;43195 -1;46512 -1;46963 -1;42285 -1;46524 -1;43215 -1;46985 -1;47338 -1;47436 -1;47451 -1;4\
    7564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14912 B17088.80;26386 B17088.81;30149 B17088.82;30161 B17088.83;36347 B17088.84;33755 B17088.8\
    5;36518 B17088.86;41416 B17088.87;42670 B17088.88;33766 B17088.89;41407 B17088.149;36537 B1708\
    8.91;42684 B17088.92;45267 B17088.93;45960 B17088.94;45971 B17088.95;46785 B17088.96;37441 B17\
    088.97;41729 B17088.98;41744 B17088.99;46043 B17088.100;42284 B17088.101;43195 B17088.102;4651\
    2 B17088.103;46963 B17088.104;42285 B17088.147;46524 B17088.150;43215 B17088.107;46985 B17088.\
    108;47338 B17088.154;47436 B17088.110;47451 B17088.111;47564 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14906 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-251417) 16777216, degreeTerms% "14906 1;14911 -\
    1;27126 -1;30149 -1;33993 -1;36347 -1;34205 -1;36518 -1;41983 -1;42670 -1;39054 -1;41407 -1;42\
    010 -1;42684 -1;45464 -1;45960 -1;46578 -1;46785 -1;39362 -1;41729 -1;45375 -1;46043 -1;42569 \
    -1;43195 -1;46667 -1;46963 -1;46236 -1;46524 -1;46736 -1;46985 -1;47369 -1;47436 -1;47509 -1;4\
    7564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14911 B17088.80;27126 B17088.113;30149 B17088.82;33993 B17088.114;36347 B17088.84;34205 B17088\
    .115;36518 B17088.86;41983 B17088.116;42670 B17088.88;39054 B17088.117;41407 B17088.149;42010 \
    B17088.118;42684 B17088.92;45464 B17088.119;45960 B17088.94;46578 B17088.120;46785 B17088.96;3\
    9362 B17088.121;41729 B17088.98;45375 B17088.122;46043 B17088.100;42569 B17088.123;43195 B1708\
    8.102;46667 B17088.124;46963 B17088.104;46236 B17088.125;46524 B17088.150;46736 B17088.126;469\
    85 B17088.108;47369 B17088.127;47436 B17088.110;47509 B17088.128;47564 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14906 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-547085) 33554432, degreeTerms% "14906 1;14910 -\
    1;27171 -1;30161 -1;33993 -1;36347 -1;39110 -1;41416 -1;41983 -1;42670 -1;34277 -1;36537 -1;42\
    010 -1;42684 -1;45519 -1;45971 -1;46578 -1;46785 -1;39404 -1;41744 -1;45375 -1;46043 -1;46227 \
    -1;46512 -1;46667 -1;46963 -1;42651 -1;43215 -1;46736 -1;46985 -1;47390 -1;47451 -1;47509 -1;4\
    7564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14910 B17088.80;27171 B17088.129;30161 B17088.83;33993 B17088.114;36347 B17088.84;39110 B17088\
    .130;41416 B17088.87;41983 B17088.116;42670 B17088.88;34277 B17088.131;36537 B17088.91;42010 B\
    17088.118;42684 B17088.92;45519 B17088.132;45971 B17088.95;46578 B17088.120;46785 B17088.96;39\
    404 B17088.133;41744 B17088.99;45375 B17088.122;46043 B17088.100;46227 B17088.134;46512 B17088\
    .103;46667 B17088.124;46963 B17088.104;42651 B17088.135;43215 B17088.107;46736 B17088.126;4698\
    5 B17088.108;47390 B17088.136;47451 B17088.111;47509 B17088.128;47564 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14906 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-131731) 8388608, degreeTerms% "14906 1;1490\
    9 -1;31061 -1;33755 -1;34205 -1;36518 -1;39110 -1;41416 -1;41983 -1;42670 -1;44218 -1;4526\
    7 -1;45464 -1;45960 -1;45519 -1;45971 -1;46578 -1;46785 -1;40054 -1;42284 -1;42569 -1;4319\
    5 -1;46227 -1;46512 -1;46667 -1;46963 -1;46607 -1;47338 -1;47369 -1;47436 -1;47390 -1;4745\
    1 -1;47509 -1;47564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14909 B17088.80;31061 B17088.137;33755 B17088.85;34205 B17088.115;36518 B17088.86;39110 B17088\
    .130;41416 B17088.87;41983 B17088.116;42670 B17088.88;44218 B17088.138;45267 B17088.93;45464 B\
    17088.119;45960 B17088.94;45519 B17088.132;45971 B17088.95;46578 B17088.120;46785 B17088.96;40\
    054 B17088.139;42284 B17088.101;42569 B17088.123;43195 B17088.102;46227 B17088.134;46512 B1708\
    8.103;46667 B17088.124;46963 B17088.104;46607 B17088.140;47338 B17088.154;47369 B17088.127;474\
    36 B17088.110;47390 B17088.136;47451 B17088.111;47509 B17088.128;47564 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14906 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-11693) 1048576, degreeTerms% "14906 1;1490\
    8 -1;31068 -1;33766 -1;39054 -1;41407 -1;34277 -1;36537 -1;42010 -1;42684 -1;44218 -1;4526\
    7 -1;45464 -1;45960 -1;45519 -1;45971 -1;46578 -1;46785 -1;40055 -1;42285 -1;46236 -1;4652\
    4 -1;42651 -1;43215 -1;46736 -1;46985 -1;46607 -1;47338 -1;47369 -1;47436 -1;47390 -1;4745\
    1 -1;47509 -1;47564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14908 B17088.80;31068 B17088.141;33766 B17088.89;39054 B17088.117;41407 B17088.149;34277 B1708\
    8.131;36537 B17088.91;42010 B17088.118;42684 B17088.92;44218 B17088.138;45267 B17088.93;45464 \
    B17088.119;45960 B17088.94;45519 B17088.132;45971 B17088.95;46578 B17088.120;46785 B17088.96;4\
    0055 B17088.142;42285 B17088.147;46236 B17088.125;46524 B17088.150;42651 B17088.135;43215 B170\
    88.107;46736 B17088.126;46985 B17088.108;46607 B17088.140;47338 B17088.154;47369 B17088.127;47\
    436 B17088.110;47390 B17088.136;47451 B17088.111;47509 B17088.128;47564 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14906 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-64427) 4194304, degreeTerms% "14906 1;1490\
    7 -1;36820 -1;37441 -1;39362 -1;41729 -1;39404 -1;41744 -1;45375 -1;46043 -1;40054 -1;4228\
    4 -1;42569 -1;43195 -1;46227 -1;46512 -1;46667 -1;46963 -1;40055 -1;42285 -1;46236 -1;4652\
    4 -1;42651 -1;43215 -1;46736 -1;46985 -1;46607 -1;47338 -1;47369 -1;47436 -1;47390 -1;4745\
    1 -1;47509 -1;47564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14907 B17088.80;36820 B17088.143;37441 B17088.97;39362 B17088.121;41729 B17088.98;39404 B17088\
    .133;41744 B17088.99;45375 B17088.122;46043 B17088.100;40054 B17088.139;42284 B17088.101;4256\
    9 B17088.123;43195 B17088.102;46227 B17088.134;46512 B17088.103;46667 B17088.124;46963 B17088.\
    104;40055 B17088.142;42285 B17088.147;46236 B17088.125;46524 B17088.150;42651 B17088.135;4321\
    5 B17088.107;46736 B17088.126;46985 B17088.108;46607 B17088.140;47338 B17088.154;47369 B17088.\
    127;47436 B17088.110;47390 B17088.136;47451 B17088.111;47509 B17088.128;47564 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14913 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-667509) 33554432, degreeTerms% "14913 1;14919 -\
    1;26388 -1;30151 -1;30163 -1;36348 -1;33761 -1;36520 -1;41417 -1;42671 -1;33772 -1;41408 -1;36\
    539 -1;42685 -1;45268 -1;45961 -1;45972 -1;46786 -1;37457 -1;41735 -1;41771 -1;46045 -1;42292 \
    -1;43199 -1;46514 -1;46965 -1;42301 -1;46526 -1;43227 -1;46987 -1;47340 -1;47439 -1;47456 -1;4\
    7570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14919 B17088.80;26388 B17088.81;30151 B17088.82;30163 B17088.83;36348 B17088.84;33761 B17088.8\
    5;36520 B17088.86;41417 B17088.87;42671 B17088.88;33772 B17088.89;41408 B17088.90;36539 B17088\
    .91;42685 B17088.92;45268 B17088.93;45961 B17088.94;45972 B17088.95;46786 B17088.96;37457 B170\
    88.97;41735 B17088.98;41771 B17088.99;46045 B17088.100;42292 B17088.101;43199 B17088.102;4651\
    4 B17088.103;46965 B17088.104;42301 B17088.105;46526 B17088.106;43227 B17088.107;46987 B17088.\
    108;47340 B17088.144;47439 B17088.110;47456 B17088.111;47570 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14913 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2157607) 67108864, degreeTerms% "14913 1;14\
    918 -1;27119 -1;30151 -1;33976 -1;36348 -1;34196 -1;36520 -1;41976 -1;42671 -1;39046 -1;41\
    408 -1;41980 -1;42685 -1;45457 -1;45961 -1;46575 -1;46786 -1;39359 -1;41735 -1;45349 -1;46\
    045 -1;42562 -1;43199 -1;46661 -1;46965 -1;46236 -1;46526 -1;46680 -1;46987 -1;47369 -1;47\
    439 -1;47515 -1;47570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14918 B17088.80;27119 B17088.113;30151 B17088.82;33976 B17088.114;36348 B17088.84;34196 B17088\
    .115;36520 B17088.86;41976 B17088.116;42671 B17088.88;39046 B17088.117;41408 B17088.90;41980 B\
    17088.155;42685 B17088.92;45457 B17088.119;45961 B17088.94;46575 B17088.156;46786 B17088.96;39\
    359 B17088.121;41735 B17088.98;45349 B17088.122;46045 B17088.100;42562 B17088.123;43199 B17088\
    .102;46661 B17088.124;46965 B17088.104;46236 B17088.157;46526 B17088.106;46680 B17088.126;4698\
    7 B17088.108;47369 B17088.158;47439 B17088.110;47515 B17088.128;47570 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14913 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-642879) 33554432, degreeTerms% "14913 1;14917 -\
    1;27134 -1;30163 -1;33976 -1;36348 -1;39063 -1;41417 -1;41976 -1;42671 -1;34216 -1;36539 -1;41\
    980 -1;42685 -1;45474 -1;45972 -1;46575 -1;46786 -1;39377 -1;41771 -1;45349 -1;46045 -1;46229 \
    -1;46514 -1;46661 -1;46965 -1;42595 -1;43227 -1;46680 -1;46987 -1;47392 -1;47456 -1;47515 -1;4\
    7570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14917 B17088.80;27134 B17088.129;30163 B17088.83;33976 B17088.114;36348 B17088.84;39063 B17088\
    .130;41417 B17088.87;41976 B17088.116;42671 B17088.88;34216 B17088.131;36539 B17088.91;41980 B\
    17088.155;42685 B17088.92;45474 B17088.132;45972 B17088.95;46575 B17088.156;46786 B17088.96;39\
    377 B17088.133;41771 B17088.99;45349 B17088.122;46045 B17088.100;46229 B17088.134;46514 B17088\
    .103;46661 B17088.124;46965 B17088.104;42595 B17088.135;43227 B17088.107;46680 B17088.126;4698\
    7 B17088.108;47392 B17088.136;47456 B17088.111;47515 B17088.128;47570 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14913 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1483467) 67108864, degreeTerms% "14913 1;14\
    916 -1;31063 -1;33761 -1;34196 -1;36520 -1;39063 -1;41417 -1;41976 -1;42671 -1;44219 -1;45\
    268 -1;45457 -1;45961 -1;45474 -1;45972 -1;46575 -1;46786 -1;40083 -1;42292 -1;42562 -1;43\
    199 -1;46229 -1;46514 -1;46661 -1;46965 -1;46658 -1;47340 -1;47369 -1;47439 -1;47392 -1;47\
    456 -1;47515 -1;47570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14916 B17088.80;31063 B17088.137;33761 B17088.85;34196 B17088.115;36520 B17088.86;39063 B17088\
    .130;41417 B17088.87;41976 B17088.116;42671 B17088.88;44219 B17088.138;45268 B17088.93;45457 B\
    17088.119;45961 B17088.94;45474 B17088.132;45972 B17088.95;46575 B17088.156;46786 B17088.96;40\
    083 B17088.139;42292 B17088.101;42562 B17088.123;43199 B17088.102;46229 B17088.134;46514 B1708\
    8.103;46661 B17088.124;46965 B17088.104;46658 B17088.140;47340 B17088.144;47369 B17088.158;474\
    39 B17088.110;47392 B17088.136;47456 B17088.111;47515 B17088.128;47570 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14913 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1300087) 67108864, degreeTerms% "14913 1;1\
    4915 -1;31070 -1;33772 -1;39046 -1;41408 -1;34216 -1;36539 -1;41980 -1;42685 -1;44219 -1;4\
    5268 -1;45457 -1;45961 -1;45474 -1;45972 -1;46575 -1;46786 -1;40087 -1;42301 -1;46236 -1;4\
    6526 -1;42595 -1;43227 -1;46680 -1;46987 -1;46658 -1;47340 -1;47369 -1;47439 -1;47392 -1;4\
    7456 -1;47515 -1;47570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14915 B17088.80;31070 B17088.141;33772 B17088.89;39046 B17088.117;41408 B17088.90;34216 B17088\
    .131;36539 B17088.91;41980 B17088.155;42685 B17088.92;44219 B17088.138;45268 B17088.93;45457 B\
    17088.119;45961 B17088.94;45474 B17088.132;45972 B17088.95;46575 B17088.156;46786 B17088.96;40\
    087 B17088.142;42301 B17088.105;46236 B17088.157;46526 B17088.106;42595 B17088.135;43227 B1708\
    8.107;46680 B17088.126;46987 B17088.108;46658 B17088.140;47340 B17088.144;47369 B17088.158;474\
    39 B17088.110;47392 B17088.136;47456 B17088.111;47515 B17088.128;47570 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14913 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-614295) 33554432, degreeTerms% "14913 1;14\
    914 -1;36846 -1;37457 -1;39359 -1;41735 -1;39377 -1;41771 -1;45349 -1;46045 -1;40083 -1;42\
    292 -1;42562 -1;43199 -1;46229 -1;46514 -1;46661 -1;46965 -1;40087 -1;42301 -1;46236 -1;46\
    526 -1;42595 -1;43227 -1;46680 -1;46987 -1;46658 -1;47340 -1;47369 -1;47439 -1;47392 -1;47\
    456 -1;47515 -1;47570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14914 B17088.80;36846 B17088.143;37457 B17088.97;39359 B17088.121;41735 B17088.98;39377 B17088\
    .133;41771 B17088.99;45349 B17088.122;46045 B17088.100;40083 B17088.139;42292 B17088.101;4256\
    2 B17088.123;43199 B17088.102;46229 B17088.134;46514 B17088.103;46661 B17088.124;46965 B17088.\
    104;40087 B17088.142;42301 B17088.105;46236 B17088.157;46526 B17088.106;42595 B17088.135;4322\
    7 B17088.107;46680 B17088.126;46987 B17088.108;46658 B17088.140;47340 B17088.144;47369 B17088.\
    158;47439 B17088.110;47392 B17088.136;47456 B17088.111;47515 B17088.128;47570 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14920 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-810405) 67108864, degreeTerms% "14920 1;14\
    926 -1;26389 -1;30152 -1;30167 -1;36349 -1;33763 -1;36522 -1;41421 -1;42673 -1;33769 -1;41\
    408 -1;36542 -1;42689 -1;45269 -1;45962 -1;45975 -1;46788 -1;37458 -1;41736 -1;41776 -1;46\
    047 -1;42293 -1;43200 -1;46516 -1;46967 -1;42298 -1;46526 -1;43230 -1;46991 -1;47341 -1;47\
    441 -1;47459 -1;47571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14926 B17088.80;26389 B17088.81;30152 B17088.82;30167 B17088.83;36349 B17088.84;33763 B17088.8\
    5;36522 B17088.86;41421 B17088.87;42673 B17088.88;33769 B17088.89;41408 B17088.149;36542 B1708\
    8.91;42689 B17088.92;45269 B17088.93;45962 B17088.94;45975 B17088.95;46788 B17088.96;37458 B17\
    088.97;41736 B17088.98;41776 B17088.99;46047 B17088.100;42293 B17088.101;43200 B17088.102;4651\
    6 B17088.103;46967 B17088.104;42298 B17088.105;46526 B17088.150;43230 B17088.107;46991 B17088.\
    108;47341 B17088.109;47441 B17088.110;47459 B17088.111;47571 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14920 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-920147) 67108864, degreeTerms% "14920 1;14\
    925 -1;27120 -1;30152 -1;33984 -1;36349 -1;34198 -1;36522 -1;41978 -1;42673 -1;39033 -1;41\
    408 -1;42008 -1;42689 -1;45458 -1;45962 -1;46577 -1;46788 -1;39360 -1;41736 -1;45370 -1;46\
    047 -1;42564 -1;43200 -1;46664 -1;46967 -1;46204 -1;46526 -1;46738 -1;46991 -1;47370 -1;47\
    441 -1;47516 -1;47571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14925 B17088.80;27120 B17088.113;30152 B17088.82;33984 B17088.114;36349 B17088.84;34198 B17088\
    .115;36522 B17088.86;41978 B17088.116;42673 B17088.88;39033 B17088.117;41408 B17088.149;42008 \
    B17088.155;42689 B17088.92;45458 B17088.119;45962 B17088.94;46577 B17088.156;46788 B17088.96;3\
    9360 B17088.121;41736 B17088.98;45370 B17088.122;46047 B17088.100;42564 B17088.123;43200 B1708\
    8.102;46664 B17088.124;46967 B17088.104;46204 B17088.157;46526 B17088.150;46738 B17088.126;469\
    91 B17088.108;47370 B17088.158;47441 B17088.110;47516 B17088.128;47571 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14920 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-219617) 16777216, degreeTerms% "14920 1;14\
    924 -1;27172 -1;30167 -1;33984 -1;36349 -1;39111 -1;41421 -1;41978 -1;42673 -1;34261 -1;36\
    542 -1;42008 -1;42689 -1;45520 -1;45975 -1;46577 -1;46788 -1;39428 -1;41776 -1;45370 -1;46\
    047 -1;46231 -1;46516 -1;46664 -1;46967 -1;42633 -1;43230 -1;46738 -1;46991 -1;47398 -1;47\
    459 -1;47516 -1;47571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14924 B17088.80;27172 B17088.129;30167 B17088.83;33984 B17088.114;36349 B17088.84;39111 B17088\
    .130;41421 B17088.87;41978 B17088.116;42673 B17088.88;34261 B17088.131;36542 B17088.91;42008 B\
    17088.155;42689 B17088.92;45520 B17088.132;45975 B17088.95;46577 B17088.156;46788 B17088.96;39\
    428 B17088.133;41776 B17088.99;45370 B17088.122;46047 B17088.100;46231 B17088.134;46516 B17088\
    .103;46664 B17088.124;46967 B17088.104;42633 B17088.135;43230 B17088.107;46738 B17088.126;4699\
    1 B17088.108;47398 B17088.136;47459 B17088.111;47516 B17088.128;47571 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14920 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1112939) 67108864, degreeTerms% "14920 1;1\
    4923 -1;31065 -1;33763 -1;34198 -1;36522 -1;39111 -1;41421 -1;41978 -1;42673 -1;44203 -1;4\
    5269 -1;45458 -1;45962 -1;45520 -1;45975 -1;46577 -1;46788 -1;40084 -1;42293 -1;42564 -1;4\
    3200 -1;46231 -1;46516 -1;46664 -1;46967 -1;46649 -1;47341 -1;47370 -1;47441 -1;47398 -1;4\
    7459 -1;47516 -1;47571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14923 B17088.80;31065 B17088.137;33763 B17088.85;34198 B17088.115;36522 B17088.86;39111 B17088\
    .130;41421 B17088.87;41978 B17088.116;42673 B17088.88;44203 B17088.152;45269 B17088.93;45458 B\
    17088.119;45962 B17088.94;45520 B17088.132;45975 B17088.95;46577 B17088.156;46788 B17088.96;40\
    084 B17088.139;42293 B17088.101;42564 B17088.123;43200 B17088.102;46231 B17088.134;46516 B1708\
    8.103;46664 B17088.124;46967 B17088.104;46649 B17088.153;47341 B17088.109;47370 B17088.158;474\
    41 B17088.110;47398 B17088.136;47459 B17088.111;47516 B17088.128;47571 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17168


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14920 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-204261) 16777216, degreeTerms% "14920 1;14922 -\
    1;31033 -1;33769 -1;39033 -1;41408 -1;34261 -1;36542 -1;42008 -1;42689 -1;44203 -1;45269 -1;45\
    458 -1;45962 -1;45520 -1;45975 -1;46577 -1;46788 -1;40025 -1;42298 -1;46204 -1;46526 -1;42633 \
    -1;43230 -1;46738 -1;46991 -1;46649 -1;47341 -1;47370 -1;47441 -1;47398 -1;47459 -1;47516 -1;4\
    7571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14922 B17088.80;31033 B17088.141;33769 B17088.89;39033 B17088.117;41408 B17088.149;34261 B1708\
    8.131;36542 B17088.91;42008 B17088.155;42689 B17088.92;44203 B17088.152;45269 B17088.93;45458 \
    B17088.119;45962 B17088.94;45520 B17088.132;45975 B17088.95;46577 B17088.156;46788 B17088.96;4\
    0025 B17088.142;42298 B17088.105;46204 B17088.157;46526 B17088.150;42633 B17088.135;43230 B170\
    88.107;46738 B17088.126;46991 B17088.108;46649 B17088.153;47341 B17088.109;47370 B17088.158;47\
    441 B17088.110;47398 B17088.136;47459 B17088.111;47516 B17088.128;47571 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14920 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-866355) 67108864, degreeTerms% "14920 1;14921 -\
    1;36847 -1;37458 -1;39360 -1;41736 -1;39428 -1;41776 -1;45370 -1;46047 -1;40084 -1;42293 -1;42\
    564 -1;43200 -1;46231 -1;46516 -1;46664 -1;46967 -1;40025 -1;42298 -1;46204 -1;46526 -1;42633 \
    -1;43230 -1;46738 -1;46991 -1;46649 -1;47341 -1;47370 -1;47441 -1;47398 -1;47459 -1;47516 -1;4\
    7571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14921 B17088.80;36847 B17088.143;37458 B17088.97;39360 B17088.121;41736 B17088.98;39428 B17088\
    .133;41776 B17088.99;45370 B17088.122;46047 B17088.100;40084 B17088.139;42293 B17088.101;4256\
    4 B17088.123;43200 B17088.102;46231 B17088.134;46516 B17088.103;46664 B17088.124;46967 B17088.\
    104;40025 B17088.142;42298 B17088.105;46204 B17088.157;46526 B17088.150;42633 B17088.135;4323\
    0 B17088.107;46738 B17088.126;46991 B17088.108;46649 B17088.153;47341 B17088.109;47370 B17088.\
    158;47441 B17088.110;47398 B17088.136;47459 B17088.111;47516 B17088.128;47571 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14927 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-355151) 33554432, degreeTerms% "14927 1;14933 -\
    1;26390 -1;30153 -1;30168 -1;36350 -1;33762 -1;36521 -1;41422 -1;42674 -1;33775 -1;41409 -1;36\
    544 -1;42691 -1;45270 -1;45963 -1;45976 -1;46789 -1;37454 -1;41734 -1;41774 -1;46046 -1;42291 \
    -1;43198 -1;46515 -1;46966 -1;42301 -1;46529 -1;43233 -1;46995 -1;47340 -1;47440 -1;47460 -1;4\
    7572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14933 B17088.80;26390 B17088.81;30153 B17088.82;30168 B17088.83;36350 B17088.84;33762 B17088.8\
    5;36521 B17088.86;41422 B17088.87;42674 B17088.88;33775 B17088.89;41409 B17088.149;36544 B1708\
    8.91;42691 B17088.92;45270 B17088.93;45963 B17088.94;45976 B17088.95;46789 B17088.96;37454 B17\
    088.97;41734 B17088.98;41774 B17088.99;46046 B17088.100;42291 B17088.101;43198 B17088.102;4651\
    5 B17088.103;46966 B17088.104;42301 B17088.147;46529 B17088.150;43233 B17088.107;46995 B17088.\
    108;47340 B17088.109;47440 B17088.110;47460 B17088.111;47572 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14927 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-801761) 67108864, degreeTerms% "14927 1;14932 -\
    1;27121 -1;30153 -1;33985 -1;36350 -1;34197 -1;36521 -1;41979 -1;42674 -1;39047 -1;41409 -1;42\
    010 -1;42691 -1;45460 -1;45963 -1;46578 -1;46789 -1;39346 -1;41734 -1;45357 -1;46046 -1;42561 \
    -1;43198 -1;46663 -1;46966 -1;46226 -1;46529 -1;46742 -1;46995 -1;47368 -1;47440 -1;47517 -1;4\
    7572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14932 B17088.80;27121 B17088.113;30153 B17088.82;33985 B17088.114;36350 B17088.84;34197 B17088\
    .115;36521 B17088.86;41979 B17088.116;42674 B17088.88;39047 B17088.117;41409 B17088.149;42010 \
    B17088.155;42691 B17088.92;45460 B17088.119;45963 B17088.94;46578 B17088.156;46789 B17088.96;3\
    9346 B17088.121;41734 B17088.98;45357 B17088.122;46046 B17088.100;42561 B17088.123;43198 B1708\
    8.102;46663 B17088.124;46966 B17088.104;46226 B17088.157;46529 B17088.150;46742 B17088.126;469\
    95 B17088.108;47368 B17088.158;47440 B17088.110;47517 B17088.128;47572 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14927 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-740505) 67108864, degreeTerms% "14927 1;14931 -\
    1;27173 -1;30168 -1;33985 -1;36350 -1;39112 -1;41422 -1;41979 -1;42674 -1;34279 -1;36544 -1;42\
    010 -1;42691 -1;45521 -1;45976 -1;46578 -1;46789 -1;39411 -1;41774 -1;45357 -1;46046 -1;46230 \
    -1;46515 -1;46663 -1;46966 -1;42657 -1;43233 -1;46742 -1;46995 -1;47400 -1;47460 -1;47517 -1;4\
    7572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14931 B17088.80;27173 B17088.129;30168 B17088.83;33985 B17088.114;36350 B17088.84;39112 B17088\
    .130;41422 B17088.87;41979 B17088.116;42674 B17088.88;34279 B17088.131;36544 B17088.91;42010 B\
    17088.155;42691 B17088.92;45521 B17088.132;45976 B17088.95;46578 B17088.156;46789 B17088.96;39\
    411 B17088.133;41774 B17088.99;45357 B17088.122;46046 B17088.100;46230 B17088.134;46515 B17088\
    .103;46663 B17088.124;46966 B17088.104;42657 B17088.135;43233 B17088.107;46742 B17088.126;4699\
    5 B17088.108;47400 B17088.136;47460 B17088.111;47517 B17088.128;47572 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14927 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-481243) 33554432, degreeTerms% "14927 1;14930 -\
    1;31064 -1;33762 -1;34197 -1;36521 -1;39112 -1;41422 -1;41979 -1;42674 -1;44220 -1;45270 -1;45\
    460 -1;45963 -1;45521 -1;45976 -1;46578 -1;46789 -1;40062 -1;42291 -1;42561 -1;43198 -1;46230 \
    -1;46515 -1;46663 -1;46966 -1;46619 -1;47340 -1;47368 -1;47440 -1;47400 -1;47460 -1;47517 -1;4\
    7572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14930 B17088.80;31064 B17088.137;33762 B17088.85;34197 B17088.115;36521 B17088.86;39112 B17088\
    .130;41422 B17088.87;41979 B17088.116;42674 B17088.88;44220 B17088.138;45270 B17088.93;45460 B\
    17088.119;45963 B17088.94;45521 B17088.132;45976 B17088.95;46578 B17088.156;46789 B17088.96;40\
    062 B17088.139;42291 B17088.101;42561 B17088.123;43198 B17088.102;46230 B17088.134;46515 B1708\
    8.103;46663 B17088.124;46966 B17088.104;46619 B17088.140;47340 B17088.109;47368 B17088.158;474\
    40 B17088.110;47400 B17088.136;47460 B17088.111;47517 B17088.128;47572 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14927 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-296433) 33554432, degreeTerms% "14927 1;14929 -\
    1;31073 -1;33775 -1;39047 -1;41409 -1;34279 -1;36544 -1;42010 -1;42691 -1;44220 -1;45270 -1;45\
    460 -1;45963 -1;45521 -1;45976 -1;46578 -1;46789 -1;40070 -1;42301 -1;46226 -1;46529 -1;42657 \
    -1;43233 -1;46742 -1;46995 -1;46619 -1;47340 -1;47368 -1;47440 -1;47400 -1;47460 -1;47517 -1;4\
    7572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14929 B17088.80;31073 B17088.141;33775 B17088.89;39047 B17088.117;41409 B17088.149;34279 B1708\
    8.131;36544 B17088.91;42010 B17088.155;42691 B17088.92;44220 B17088.138;45270 B17088.93;45460 \
    B17088.119;45963 B17088.94;45521 B17088.132;45976 B17088.95;46578 B17088.156;46789 B17088.96;4\
    0070 B17088.142;42301 B17088.147;46226 B17088.157;46529 B17088.150;42657 B17088.135;43233 B170\
    88.107;46742 B17088.126;46995 B17088.108;46619 B17088.140;47340 B17088.109;47368 B17088.158;47\
    440 B17088.110;47400 B17088.136;47460 B17088.111;47517 B17088.128;47572 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14927 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-876055) 67108864, degreeTerms% "14927 1;14928 -\
    1;36828 -1;37454 -1;39346 -1;41734 -1;39411 -1;41774 -1;45357 -1;46046 -1;40062 -1;42291 -1;42\
    561 -1;43198 -1;46230 -1;46515 -1;46663 -1;46966 -1;40070 -1;42301 -1;46226 -1;46529 -1;42657 \
    -1;43233 -1;46742 -1;46995 -1;46619 -1;47340 -1;47368 -1;47440 -1;47400 -1;47460 -1;47517 -1;4\
    7572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14928 B17088.80;36828 B17088.143;37454 B17088.97;39346 B17088.121;41734 B17088.98;39411 B17088\
    .133;41774 B17088.99;45357 B17088.122;46046 B17088.100;40062 B17088.139;42291 B17088.101;4256\
    1 B17088.123;43198 B17088.102;46230 B17088.134;46515 B17088.103;46663 B17088.124;46966 B17088.\
    104;40070 B17088.142;42301 B17088.147;46226 B17088.157;46529 B17088.150;42657 B17088.135;4323\
    3 B17088.107;46742 B17088.126;46995 B17088.108;46619 B17088.140;47340 B17088.109;47368 B17088.\
    158;47440 B17088.110;47400 B17088.136;47460 B17088.111;47517 B17088.128;47572 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14934 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-7263) 524288, degreeTerms% "14934 1;14940 -1;26\
    391 -1;30155 -1;30164 -1;36351 -1;33758 -1;36523 -1;41418 -1;42675 -1;33774 -1;41410 -1;36541 \
    -1;42687 -1;45271 -1;45964 -1;45973 -1;46791 -1;37459 -1;41740 -1;41772 -1;46048 -1;42288 -1;4\
    3201 -1;46517 -1;46968 -1;42302 -1;46528 -1;43229 -1;46990 -1;47343 -1;47445 -1;47457 -1;4757\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14940 B17088.80;26391 B17088.81;30155 B17088.82;30164 B17088.83;36351 B17088.84;33758 B17088.8\
    5;36523 B17088.86;41418 B17088.87;42675 B17088.88;33774 B17088.89;41410 B17088.90;36541 B17088\
    .91;42687 B17088.92;45271 B17088.93;45964 B17088.94;45973 B17088.95;46791 B17088.96;37459 B170\
    88.97;41740 B17088.98;41772 B17088.99;46048 B17088.100;42288 B17088.101;43201 B17088.102;4651\
    7 B17088.103;46968 B17088.104;42302 B17088.105;46528 B17088.106;43229 B17088.107;46990 B17088.\
    108;47343 B17088.109;47445 B17088.110;47457 B17088.111;47573 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14934 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-459527) 67108864, degreeTerms% "14934 1;14939 -\
    1;27127 -1;30155 -1;33988 -1;36351 -1;34201 -1;36523 -1;41984 -1;42675 -1;39055 -1;41410 -1;41\
    992 -1;42687 -1;45465 -1;45964 -1;46579 -1;46791 -1;39368 -1;41740 -1;45373 -1;46048 -1;42566 \
    -1;43201 -1;46669 -1;46968 -1;46239 -1;46528 -1;46716 -1;46990 -1;47372 -1;47445 -1;47518 -1;4\
    7573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14939 B17088.80;27127 B17088.113;30155 B17088.82;33988 B17088.114;36351 B17088.84;34201 B17088\
    .115;36523 B17088.86;41984 B17088.116;42675 B17088.88;39055 B17088.117;41410 B17088.90;41992 B\
    17088.155;42687 B17088.92;45465 B17088.119;45964 B17088.94;46579 B17088.156;46791 B17088.96;39\
    368 B17088.121;41740 B17088.98;45373 B17088.122;46048 B17088.100;42566 B17088.123;43201 B17088\
    .102;46669 B17088.124;46968 B17088.104;46239 B17088.125;46528 B17088.106;46716 B17088.126;4699\
    0 B17088.108;47372 B17088.158;47445 B17088.110;47518 B17088.128;47573 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14934 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-874997) 33554432, degreeTerms% "14934 1;14\
    938 -1;27144 -1;30164 -1;33988 -1;36351 -1;39040 -1;41418 -1;41984 -1;42675 -1;34237 -1;36\
    541 -1;41992 -1;42687 -1;45486 -1;45973 -1;46579 -1;46791 -1;39387 -1;41772 -1;45373 -1;46\
    048 -1;46210 -1;46517 -1;46669 -1;46968 -1;42616 -1;43229 -1;46716 -1;46990 -1;47394 -1;47\
    457 -1;47518 -1;47573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14938 B17088.80;27144 B17088.129;30164 B17088.83;33988 B17088.114;36351 B17088.84;39040 B17088\
    .130;41418 B17088.87;41984 B17088.116;42675 B17088.88;34237 B17088.131;36541 B17088.91;41992 B\
    17088.155;42687 B17088.92;45486 B17088.132;45973 B17088.95;46579 B17088.156;46791 B17088.96;39\
    387 B17088.133;41772 B17088.99;45373 B17088.122;46048 B17088.100;46210 B17088.159;46517 B17088\
    .103;46669 B17088.124;46968 B17088.104;42616 B17088.135;43229 B17088.107;46716 B17088.126;4699\
    0 B17088.108;47394 B17088.136;47457 B17088.111;47518 B17088.128;47573 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14934 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-625455) 67108864, degreeTerms% "14934 1;14\
    937 -1;31032 -1;33758 -1;34201 -1;36523 -1;39040 -1;41418 -1;41984 -1;42675 -1;44202 -1;45\
    271 -1;45465 -1;45964 -1;45486 -1;45973 -1;46579 -1;46791 -1;40024 -1;42288 -1;42566 -1;43\
    201 -1;46210 -1;46517 -1;46669 -1;46968 -1;46648 -1;47343 -1;47372 -1;47445 -1;47394 -1;47\
    457 -1;47518 -1;47573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14937 B17088.80;31032 B17088.137;33758 B17088.85;34201 B17088.115;36523 B17088.86;39040 B17088\
    .130;41418 B17088.87;41984 B17088.116;42675 B17088.88;44202 B17088.138;45271 B17088.93;45465 B\
    17088.119;45964 B17088.94;45486 B17088.132;45973 B17088.95;46579 B17088.156;46791 B17088.96;40\
    024 B17088.139;42288 B17088.101;42566 B17088.123;43201 B17088.102;46210 B17088.159;46517 B1708\
    8.103;46669 B17088.124;46968 B17088.104;46648 B17088.140;47343 B17088.109;47372 B17088.158;474\
    45 B17088.110;47394 B17088.136;47457 B17088.111;47518 B17088.128;47573 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14934 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-6913) 262144, degreeTerms% "14934 1;14936 \
    -1;31072 -1;33774 -1;39055 -1;41410 -1;34237 -1;36541 -1;41992 -1;42687 -1;44202 -1;45271 \
    -1;45465 -1;45964 -1;45486 -1;45973 -1;46579 -1;46791 -1;40088 -1;42302 -1;46239 -1;46528 \
    -1;42616 -1;43229 -1;46716 -1;46990 -1;46648 -1;47343 -1;47372 -1;47445 -1;47394 -1;47457 \
    -1;47518 -1;47573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14936 B17088.80;31072 B17088.141;33774 B17088.89;39055 B17088.117;41410 B17088.90;34237 B17088\
    .131;36541 B17088.91;41992 B17088.155;42687 B17088.92;44202 B17088.138;45271 B17088.93;45465 B\
    17088.119;45964 B17088.94;45486 B17088.132;45973 B17088.95;46579 B17088.156;46791 B17088.96;40\
    088 B17088.142;42302 B17088.105;46239 B17088.125;46528 B17088.106;42616 B17088.135;43229 B1708\
    8.107;46716 B17088.126;46990 B17088.108;46648 B17088.140;47343 B17088.109;47372 B17088.158;474\
    45 B17088.110;47394 B17088.136;47457 B17088.111;47518 B17088.128;47573 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14934 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-919357) 33554432, degreeTerms% "14934 1;14\
    935 -1;36848 -1;37459 -1;39368 -1;41740 -1;39387 -1;41772 -1;45373 -1;46048 -1;40024 -1;42\
    288 -1;42566 -1;43201 -1;46210 -1;46517 -1;46669 -1;46968 -1;40088 -1;42302 -1;46239 -1;46\
    528 -1;42616 -1;43229 -1;46716 -1;46990 -1;46648 -1;47343 -1;47372 -1;47445 -1;47394 -1;47\
    457 -1;47518 -1;47573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14935 B17088.80;36848 B17088.143;37459 B17088.97;39368 B17088.121;41740 B17088.98;39387 B17088\
    .133;41772 B17088.99;45373 B17088.122;46048 B17088.100;40024 B17088.139;42288 B17088.101;4256\
    6 B17088.123;43201 B17088.102;46210 B17088.159;46517 B17088.103;46669 B17088.124;46968 B17088.\
    104;40088 B17088.142;42302 B17088.105;46239 B17088.125;46528 B17088.106;42616 B17088.135;4322\
    9 B17088.107;46716 B17088.126;46990 B17088.108;46648 B17088.140;47343 B17088.109;47372 B17088.\
    158;47445 B17088.110;47394 B17088.136;47457 B17088.111;47518 B17088.128;47573 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14941 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-95605) 8388608, degreeTerms% "14941 1;1494\
    7 -1;26392 -1;30156 -1;30165 -1;36352 -1;33764 -1;36525 -1;41420 -1;42677 -1;33773 -1;4141\
    1 -1;36540 -1;42688 -1;45272 -1;45965 -1;45974 -1;46792 -1;37455 -1;41738 -1;41770 -1;4605\
    0 -1;42294 -1;43203 -1;46521 -1;46971 -1;42300 -1;46527 -1;43226 -1;46989 -1;47345 -1;4744\
    7 -1;47458 -1;47574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14947 B17088.80;26392 B17088.81;30156 B17088.82;30165 B17088.83;36352 B17088.84;33764 B17088.8\
    5;36525 B17088.86;41420 B17088.87;42677 B17088.88;33773 B17088.89;41411 B17088.90;36540 B17088\
    .91;42688 B17088.92;45272 B17088.93;45965 B17088.94;45974 B17088.95;46792 B17088.96;37455 B170\
    88.97;41738 B17088.98;41770 B17088.99;46050 B17088.100;42294 B17088.101;43203 B17088.102;4652\
    1 B17088.103;46971 B17088.104;42300 B17088.105;46527 B17088.106;43226 B17088.107;46989 B17088.\
    108;47345 B17088.109;47447 B17088.110;47458 B17088.111;47574 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14941 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-985803) 67108864, degreeTerms% "14941 1;14\
    946 -1;27128 -1;30156 -1;33989 -1;36352 -1;34207 -1;36525 -1;41986 -1;42677 -1;39056 -1;41\
    411 -1;42002 -1;42688 -1;45466 -1;45965 -1;46580 -1;46792 -1;39363 -1;41738 -1;45361 -1;46\
    050 -1;42572 -1;43203 -1;46673 -1;46971 -1;46238 -1;46527 -1;46705 -1;46989 -1;47374 -1;47\
    447 -1;47519 -1;47574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14946 B17088.80;27128 B17088.113;30156 B17088.82;33989 B17088.114;36352 B17088.84;34207 B17088\
    .115;36525 B17088.86;41986 B17088.116;42677 B17088.88;39056 B17088.117;41411 B17088.90;42002 B\
    17088.118;42688 B17088.92;45466 B17088.119;45965 B17088.94;46580 B17088.120;46792 B17088.96;39\
    363 B17088.121;41738 B17088.98;45361 B17088.160;46050 B17088.100;42572 B17088.123;43203 B17088\
    .102;46673 B17088.124;46971 B17088.104;46238 B17088.125;46527 B17088.106;46705 B17088.126;4698\
    9 B17088.108;47374 B17088.127;47447 B17088.110;47519 B17088.128;47574 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17184


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14941 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-12719) 1048576, degreeTerms% "14941 1;1494\
    5 -1;27153 -1;30165 -1;33989 -1;36352 -1;39073 -1;41420 -1;41986 -1;42677 -1;34227 -1;3654\
    0 -1;42002 -1;42688 -1;45507 -1;45974 -1;46580 -1;46792 -1;39354 -1;41770 -1;45361 -1;4605\
    0 -1;46232 -1;46521 -1;46673 -1;46971 -1;42583 -1;43226 -1;46705 -1;46989 -1;47393 -1;4745\
    8 -1;47519 -1;47574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14945 B17088.80;27153 B17088.129;30165 B17088.83;33989 B17088.114;36352 B17088.84;39073 B17088\
    .130;41420 B17088.87;41986 B17088.116;42677 B17088.88;34227 B17088.131;36540 B17088.91;42002 B\
    17088.118;42688 B17088.92;45507 B17088.132;45974 B17088.95;46580 B17088.120;46792 B17088.96;39\
    354 B17088.133;41770 B17088.99;45361 B17088.160;46050 B17088.100;46232 B17088.134;46521 B17088\
    .103;46673 B17088.124;46971 B17088.104;42583 B17088.135;43226 B17088.107;46705 B17088.126;4698\
    9 B17088.108;47393 B17088.136;47458 B17088.111;47519 B17088.128;47574 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14941 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-584565) 33554432, degreeTerms% "14941 1;14944 -\
    1;31066 -1;33764 -1;34207 -1;36525 -1;39073 -1;41420 -1;41986 -1;42677 -1;44221 -1;45272 -1;45\
    466 -1;45965 -1;45507 -1;45974 -1;46580 -1;46792 -1;40069 -1;42294 -1;42572 -1;43203 -1;46232 \
    -1;46521 -1;46673 -1;46971 -1;46620 -1;47345 -1;47374 -1;47447 -1;47393 -1;47458 -1;47519 -1;4\
    7574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14944 B17088.80;31066 B17088.137;33764 B17088.85;34207 B17088.115;36525 B17088.86;39073 B17088\
    .130;41420 B17088.87;41986 B17088.116;42677 B17088.88;44221 B17088.138;45272 B17088.93;45466 B\
    17088.119;45965 B17088.94;45507 B17088.132;45974 B17088.95;46580 B17088.120;46792 B17088.96;40\
    069 B17088.139;42294 B17088.101;42572 B17088.123;43203 B17088.102;46232 B17088.134;46521 B1708\
    8.103;46673 B17088.124;46971 B17088.104;46620 B17088.153;47345 B17088.109;47374 B17088.127;474\
    47 B17088.110;47393 B17088.136;47458 B17088.111;47519 B17088.128;47574 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14941 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-974891) 67108864, degreeTerms% "14941 1;14943 -\
    1;31071 -1;33773 -1;39056 -1;41411 -1;34227 -1;36540 -1;42002 -1;42688 -1;44221 -1;45272 -1;45\
    466 -1;45965 -1;45507 -1;45974 -1;46580 -1;46792 -1;40063 -1;42300 -1;46238 -1;46527 -1;42583 \
    -1;43226 -1;46705 -1;46989 -1;46620 -1;47345 -1;47374 -1;47447 -1;47393 -1;47458 -1;47519 -1;4\
    7574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14943 B17088.80;31071 B17088.141;33773 B17088.89;39056 B17088.117;41411 B17088.90;34227 B17088\
    .131;36540 B17088.91;42002 B17088.118;42688 B17088.92;44221 B17088.138;45272 B17088.93;45466 B\
    17088.119;45965 B17088.94;45507 B17088.132;45974 B17088.95;46580 B17088.120;46792 B17088.96;40\
    063 B17088.142;42300 B17088.105;46238 B17088.125;46527 B17088.106;42583 B17088.135;43226 B1708\
    8.107;46705 B17088.126;46989 B17088.108;46620 B17088.153;47345 B17088.109;47374 B17088.127;474\
    47 B17088.110;47393 B17088.136;47458 B17088.111;47519 B17088.128;47574 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14941 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-952655) 67108864, degreeTerms% "14941 1;14942 -\
    1;36830 -1;37455 -1;39363 -1;41738 -1;39354 -1;41770 -1;45361 -1;46050 -1;40069 -1;42294 -1;42\
    572 -1;43203 -1;46232 -1;46521 -1;46673 -1;46971 -1;40063 -1;42300 -1;46238 -1;46527 -1;42583 \
    -1;43226 -1;46705 -1;46989 -1;46620 -1;47345 -1;47374 -1;47447 -1;47393 -1;47458 -1;47519 -1;4\
    7574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14942 B17088.80;36830 B17088.161;37455 B17088.97;39363 B17088.121;41738 B17088.98;39354 B17088\
    .133;41770 B17088.99;45361 B17088.160;46050 B17088.100;40069 B17088.139;42294 B17088.101;4257\
    2 B17088.123;43203 B17088.102;46232 B17088.134;46521 B17088.103;46673 B17088.124;46971 B17088.\
    104;40063 B17088.142;42300 B17088.105;46238 B17088.125;46527 B17088.106;42583 B17088.135;4322\
    6 B17088.107;46705 B17088.126;46989 B17088.108;46620 B17088.153;47345 B17088.109;47374 B17088.\
    127;47447 B17088.110;47393 B17088.136;47458 B17088.111;47519 B17088.128;47574 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14948 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-582691) 67108864, degreeTerms% "14948 1;14954 -\
    1;26393 -1;30157 -1;30169 -1;36353 -1;33759 -1;36524 -1;41423 -1;42679 -1;33770 -1;41410 -1;36\
    543 -1;42693 -1;45273 -1;45966 -1;45977 -1;46795 -1;37460 -1;41741 -1;41777 -1;46049 -1;42290 \
    -1;43202 -1;46519 -1;46969 -1;42299 -1;46528 -1;43232 -1;46993 -1;47344 -1;47446 -1;47461 -1;4\
    7575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14954 B17088.80;26393 B17088.81;30157 B17088.82;30169 B17088.83;36353 B17088.84;33759 B17088.8\
    5;36524 B17088.86;41423 B17088.87;42679 B17088.88;33770 B17088.89;41410 B17088.149;36543 B1708\
    8.91;42693 B17088.92;45273 B17088.93;45966 B17088.94;45977 B17088.95;46795 B17088.96;37460 B17\
    088.97;41741 B17088.98;41777 B17088.99;46049 B17088.100;42290 B17088.101;43202 B17088.102;4651\
    9 B17088.103;46969 B17088.104;42299 B17088.147;46528 B17088.150;43232 B17088.107;46993 B17088.\
    108;47344 B17088.109;47446 B17088.110;47461 B17088.111;47575 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14948 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-81045) 33554432, degreeTerms% "14948 1;1495\
    3 -1;27129 -1;30157 -1;33994 -1;36353 -1;34202 -1;36524 -1;41988 -1;42679 -1;39050 -1;4141\
    0 -1;42011 -1;42693 -1;45467 -1;45966 -1;46582 -1;46795 -1;39369 -1;41741 -1;45379 -1;4604\
    9 -1;42568 -1;43202 -1;46671 -1;46969 -1;46216 -1;46528 -1;46740 -1;46993 -1;47373 -1;4744\
    6 -1;47520 -1;47575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14953 B17088.80;27129 B17088.113;30157 B17088.82;33994 B17088.114;36353 B17088.84;34202 B17088\
    .115;36524 B17088.86;41988 B17088.116;42679 B17088.88;39050 B17088.117;41410 B17088.149;42011 \
    B17088.155;42693 B17088.92;45467 B17088.119;45966 B17088.94;46582 B17088.156;46795 B17088.96;3\
    9369 B17088.121;41741 B17088.98;45379 B17088.122;46049 B17088.100;42568 B17088.123;43202 B1708\
    8.102;46671 B17088.124;46969 B17088.104;46216 B17088.157;46528 B17088.150;46740 B17088.126;469\
    93 B17088.108;47373 B17088.158;47446 B17088.110;47520 B17088.128;47575 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14948 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1147521) 67108864, degreeTerms% "14948 1;14\
    952 -1;27174 -1;30169 -1;33994 -1;36353 -1;39097 -1;41423 -1;41988 -1;42679 -1;34267 -1;36\
    543 -1;42011 -1;42693 -1;45522 -1;45977 -1;46582 -1;46795 -1;39429 -1;41777 -1;45379 -1;46\
    049 -1;46222 -1;46519 -1;46671 -1;46969 -1;42646 -1;43232 -1;46740 -1;46993 -1;47399 -1;47\
    461 -1;47520 -1;47575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14952 B17088.80;27174 B17088.129;30169 B17088.83;33994 B17088.114;36353 B17088.84;39097 B17088\
    .130;41423 B17088.87;41988 B17088.116;42679 B17088.88;34267 B17088.131;36543 B17088.91;42011 B\
    17088.155;42693 B17088.92;45522 B17088.132;45977 B17088.95;46582 B17088.156;46795 B17088.96;39\
    429 B17088.133;41777 B17088.99;45379 B17088.122;46049 B17088.100;46222 B17088.159;46519 B17088\
    .103;46671 B17088.124;46969 B17088.104;42646 B17088.135;43232 B17088.107;46740 B17088.126;4699\
    3 B17088.108;47399 B17088.136;47461 B17088.111;47520 B17088.128;47575 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14948 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-204457) 67108864, degreeTerms% "14948 1;14951 -\
    1;31042 -1;33759 -1;34202 -1;36524 -1;39097 -1;41423 -1;41988 -1;42679 -1;44182 -1;45273 -1;45\
    467 -1;45966 -1;45522 -1;45977 -1;46582 -1;46795 -1;40035 -1;42290 -1;42568 -1;43202 -1;46222 \
    -1;46519 -1;46671 -1;46969 -1;46633 -1;47344 -1;47373 -1;47446 -1;47399 -1;47461 -1;47520 -1;4\
    7575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14951 B17088.80;31042 B17088.137;33759 B17088.85;34202 B17088.115;36524 B17088.86;39097 B17088\
    .130;41423 B17088.87;41988 B17088.116;42679 B17088.88;44182 B17088.138;45273 B17088.93;45467 B\
    17088.119;45966 B17088.94;45522 B17088.132;45977 B17088.95;46582 B17088.156;46795 B17088.96;40\
    035 B17088.139;42290 B17088.101;42568 B17088.123;43202 B17088.102;46222 B17088.159;46519 B1708\
    8.103;46671 B17088.124;46969 B17088.104;46633 B17088.140;47344 B17088.109;47373 B17088.158;474\
    46 B17088.110;47399 B17088.136;47461 B17088.111;47520 B17088.128;47575 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14948 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-12057) 16777216, degreeTerms% "14948 1;1495\
    0 -1;31043 -1;33770 -1;39050 -1;41410 -1;34267 -1;36543 -1;42011 -1;42693 -1;44182 -1;4527\
    3 -1;45467 -1;45966 -1;45522 -1;45977 -1;46582 -1;46795 -1;40036 -1;42299 -1;46216 -1;4652\
    8 -1;42646 -1;43232 -1;46740 -1;46993 -1;46633 -1;47344 -1;47373 -1;47446 -1;47399 -1;4746\
    1 -1;47520 -1;47575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14950 B17088.80;31043 B17088.141;33770 B17088.89;39050 B17088.117;41410 B17088.149;34267 B1708\
    8.131;36543 B17088.91;42011 B17088.155;42693 B17088.92;44182 B17088.138;45273 B17088.93;45467 \
    B17088.119;45966 B17088.94;45522 B17088.132;45977 B17088.95;46582 B17088.156;46795 B17088.96;4\
    0036 B17088.142;42299 B17088.147;46216 B17088.157;46528 B17088.150;42646 B17088.135;43232 B170\
    88.107;46740 B17088.126;46993 B17088.108;46633 B17088.140;47344 B17088.109;47373 B17088.158;47\
    446 B17088.110;47399 B17088.136;47461 B17088.111;47520 B17088.128;47575 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14948 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1417) 8388608, degreeTerms% "14948 1;14949 -1;36\
    849 -1;37460 -1;39369 -1;41741 -1;39429 -1;41777 -1;45379 -1;46049 -1;40035 -1;42290 -1;42568 \
    -1;43202 -1;46222 -1;46519 -1;46671 -1;46969 -1;40036 -1;42299 -1;46216 -1;46528 -1;42646 -1;4\
    3232 -1;46740 -1;46993 -1;46633 -1;47344 -1;47373 -1;47446 -1;47399 -1;47461 -1;47520 -1;4757\
    5 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14949 B17088.80;36849 B17088.143;37460 B17088.97;39369 B17088.121;41741 B17088.98;39429 B17088\
    .133;41777 B17088.99;45379 B17088.122;46049 B17088.100;40035 B17088.139;42290 B17088.101;4256\
    8 B17088.123;43202 B17088.102;46222 B17088.159;46519 B17088.103;46671 B17088.124;46969 B17088.\
    104;40036 B17088.142;42299 B17088.147;46216 B17088.157;46528 B17088.150;42646 B17088.135;4323\
    2 B17088.107;46740 B17088.126;46993 B17088.108;46633 B17088.140;47344 B17088.109;47373 B17088.\
    158;47446 B17088.110;47399 B17088.136;47461 B17088.111;47520 B17088.128;47575 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14955 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1102613) 67108864, degreeTerms% "14955 1;1\
    4961 -1;26394 -1;30170 -1;30181 -1;36354 -1;33740 -1;36526 -1;41412 -1;42694 -1;33786 -1;4\
    1425 -1;36553 -1;42719 -1;45262 -1;45979 -1;45989 -1;46805 -1;37461 -1;41755 -1;41778 -1;4\
    6052 -1;42274 -1;43204 -1;46508 -1;46972 -1;42303 -1;46543 -1;43235 -1;47006 -1;47336 -1;4\
    7448 -1;47462 -1;47576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14961 B17088.80;26394 B17088.81;30170 B17088.82;30181 B17088.83;36354 B17088.84;33740 B17088.8\
    5;36526 B17088.86;41412 B17088.162;42694 B17088.88;33786 B17088.89;41425 B17088.90;36553 B1708\
    8.91;42719 B17088.92;45262 B17088.163;45979 B17088.94;45989 B17088.95;46805 B17088.96;37461 B1\
    7088.97;41755 B17088.98;41778 B17088.99;46052 B17088.100;42274 B17088.101;43204 B17088.102;465\
    08 B17088.164;46972 B17088.104;42303 B17088.147;46543 B17088.106;43235 B17088.107;47006 B17088\
    .108;47336 B17088.165;47448 B17088.110;47462 B17088.111;47576 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14955 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-257919) 16777216, degreeTerms% "14955 1;14\
    960 -1;27175 -1;30170 -1;34019 -1;36354 -1;34250 -1;36526 -1;42012 -1;42694 -1;39113 -1;41\
    425 -1;42020 -1;42719 -1;45525 -1;45979 -1;46583 -1;46805 -1;39421 -1;41755 -1;45403 -1;46\
    052 -1;42620 -1;43204 -1;46725 -1;46972 -1;46247 -1;46543 -1;46752 -1;47006 -1;47375 -1;47\
    448 -1;47521 -1;47576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14960 B17088.80;27175 B17088.113;30170 B17088.82;34019 B17088.114;36354 B17088.84;34250 B17088\
    .115;36526 B17088.86;42012 B17088.116;42694 B17088.88;39113 B17088.117;41425 B17088.90;42020 B\
    17088.118;42719 B17088.92;45525 B17088.119;45979 B17088.94;46583 B17088.120;46805 B17088.96;39\
    421 B17088.121;41755 B17088.98;45403 B17088.122;46052 B17088.100;42620 B17088.123;43204 B17088\
    .102;46725 B17088.124;46972 B17088.104;46247 B17088.125;46543 B17088.106;46752 B17088.126;4700\
    6 B17088.108;47375 B17088.127;47448 B17088.110;47521 B17088.128;47576 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14955 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-113713) 8388608, degreeTerms% "14955 1;14959 -\
    1;27181 -1;30181 -1;34019 -1;36354 -1;39087 -1;41412 -1;42012 -1;42694 -1;34283 -1;36553 -1;42\
    020 -1;42719 -1;45533 -1;45989 -1;46583 -1;46805 -1;39430 -1;41778 -1;45403 -1;46052 -1;46199 \
    -1;46508 -1;46725 -1;46972 -1;42659 -1;43235 -1;46752 -1;47006 -1;47411 -1;47462 -1;47521 -1;4\
    7576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14959 B17088.80;27181 B17088.129;30181 B17088.83;34019 B17088.114;36354 B17088.84;39087 B17088\
    .130;41412 B17088.162;42012 B17088.116;42694 B17088.88;34283 B17088.131;36553 B17088.91;42020 \
    B17088.118;42719 B17088.92;45533 B17088.132;45989 B17088.95;46583 B17088.120;46805 B17088.96;3\
    9430 B17088.133;41778 B17088.99;45403 B17088.122;46052 B17088.100;46199 B17088.134;46508 B1708\
    8.164;46725 B17088.124;46972 B17088.104;42659 B17088.135;43235 B17088.107;46752 B17088.126;470\
    06 B17088.108;47411 B17088.136;47462 B17088.111;47521 B17088.128;47576 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14955 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-21739) 4194304, degreeTerms% "14955 1;1495\
    8 -1;31017 -1;33740 -1;34250 -1;36526 -1;39087 -1;41412 -1;42012 -1;42694 -1;44186 -1;4526\
    2 -1;45525 -1;45979 -1;45533 -1;45989 -1;46583 -1;46805 -1;40004 -1;42274 -1;42620 -1;4320\
    4 -1;46199 -1;46508 -1;46725 -1;46972 -1;46635 -1;47336 -1;47375 -1;47448 -1;47411 -1;4746\
    2 -1;47521 -1;47576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14958 B17088.80;31017 B17088.137;33740 B17088.85;34250 B17088.115;36526 B17088.86;39087 B\
      17088.130;41412 B17088.162;42012 B17088.116;42694 B17088.88;44186 B17088.138;45262 B1708\
      8.163;45525 B17088.119;45979 B17088.94;45533 B17088.132;45989 B17088.95;46583 B17088.120\
      \x3b46805 B17088.96;40004 B17088.139;42274 B17088.101;42620 B17088.123;43204 B17088.102;\
      46199 B17088.134;46508 B17088.164;46725 B17088.124;46972 B17088.104;46635 B17088.140;473\
      36 B17088.165;47375 B17088.127;47448 B17088.110;47411 B17088.136;47462 B17088.111;47521 \
      B17088.128;47576 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14955 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-387133) 33554432, degreeTerms% "14955 1;14\
    957 -1;31080 -1;33786 -1;39113 -1;41425 -1;34283 -1;36553 -1;42020 -1;42719 -1;44186 -1;45\
    262 -1;45525 -1;45979 -1;45533 -1;45989 -1;46583 -1;46805 -1;40089 -1;42303 -1;46247 -1;46\
    543 -1;42659 -1;43235 -1;46752 -1;47006 -1;46635 -1;47336 -1;47375 -1;47448 -1;47411 -1;47\
    462 -1;47521 -1;47576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14957 B17088.80;31080 B17088.141;33786 B17088.89;39113 B17088.117;41425 B17088.90;34283 B17088\
    .131;36553 B17088.91;42020 B17088.118;42719 B17088.92;44186 B17088.138;45262 B17088.163;45525 \
    B17088.119;45979 B17088.94;45533 B17088.132;45989 B17088.95;46583 B17088.120;46805 B17088.96;4\
    0089 B17088.142;42303 B17088.147;46247 B17088.125;46543 B17088.106;42659 B17088.135;43235 B170\
    88.107;46752 B17088.126;47006 B17088.108;46635 B17088.140;47336 B17088.165;47375 B17088.127;47\
    448 B17088.110;47411 B17088.136;47462 B17088.111;47521 B17088.128;47576 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14955 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-306417) 33554432, degreeTerms% "14955 1;14\
    956 -1;36850 -1;37461 -1;39421 -1;41755 -1;39430 -1;41778 -1;45403 -1;46052 -1;40004 -1;42\
    274 -1;42620 -1;43204 -1;46199 -1;46508 -1;46725 -1;46972 -1;40089 -1;42303 -1;46247 -1;46\
    543 -1;42659 -1;43235 -1;46752 -1;47006 -1;46635 -1;47336 -1;47375 -1;47448 -1;47411 -1;47\
    462 -1;47521 -1;47576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14956 B17088.80;36850 B17088.143;37461 B17088.97;39421 B17088.121;41755 B17088.98;39430 B17088\
    .133;41778 B17088.99;45403 B17088.122;46052 B17088.100;40004 B17088.139;42274 B17088.101;4262\
    0 B17088.123;43204 B17088.102;46199 B17088.134;46508 B17088.164;46725 B17088.124;46972 B17088.\
    104;40089 B17088.142;42303 B17088.147;46247 B17088.125;46543 B17088.106;42659 B17088.135;4323\
    5 B17088.107;46752 B17088.126;47006 B17088.108;46635 B17088.140;47336 B17088.165;47375 B17088.\
    127;47448 B17088.110;47411 B17088.136;47462 B17088.111;47521 B17088.128;47576 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17200


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14962 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1305725) 67108864, degreeTerms% "14962 1;14966 \
    -1;26395 -1;30171 -2;36355 -1;33744 -2;36529 -2;41414 -2;42696 -2;45263 -1;45980 -2;46806 -1;3\
    7462 -1;41757 -2;46054 -1;42277 -2;43207 -2;46513 -2;46975 -2;47338 -1;47451 -2;47577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14966 B17088.80;26395 B17088.81;30171 B17088.82;30171 B17088.83;36355 B17088.84;33744 B17088.8\
    5;36529 B17088.86;41414 B17088.162;42696 B17088.88;33744 B17088.89;41414 B17088.149;36529 B170\
    88.91;42696 B17088.92;45263 B17088.163;45980 B17088.94;45980 B17088.95;46806 B17088.96;37462 B\
    17088.97;41757 B17088.98;41757 B17088.99;46054 B17088.100;42277 B17088.166;43207 B17088.102;46\
    513 B17088.164;46975 B17088.104;42277 B17088.147;46513 B17088.150;43207 B17088.107;46975 B1708\
    8.108;47338 B17088.165;47451 B17088.110;47451 B17088.145;47577 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14962 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-509299) 67108864, degreeTerms% "14962 1;14965 -\
    1;27176 -1;30171 -1;34020 -1;36355 -1;34256 -1;36529 -1;42013 -2;42696 -2;39091 -1;41414 -1;45\
    526 -1;45980 -1;46584 -1;46806 -1;39423 -1;41757 -1;45404 -1;46054 -1;42626 -1;43207 -1;46728 \
    -2;46975 -2;46206 -1;46513 -1;47378 -1;47451 -1;47522 -1;47577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14965 B17088.146;27176 B17088.113;30171 B17088.82;34020 B17088.114;36355 B17088.84;34256 \
      B17088.115;36529 B17088.86;42013 B17088.116;42696 B17088.88;39091 B17088.117;41414 B1708\
      8.149;42013 B17088.118;42696 B17088.92;45526 B17088.119;45980 B17088.94;46584 B17088.120\
      \x3b46806 B17088.96;39423 B17088.121;41757 B17088.98;45404 B17088.122;46054 B17088.100;4\
      2626 B17088.123;43207 B17088.102;46728 B17088.124;46975 B17088.104;46206 B17088.125;4651\
      3 B17088.150;46728 B17088.126;46975 B17088.108;47378 B17088.127;47451 B17088.110;47522 B\
      17088.128;47577 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14962 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-509299) 67108864, degreeTerms% "14962 1;14965 -\
    1;27176 -1;30171 -1;34020 -1;36355 -1;39091 -1;41414 -1;42013 -2;42696 -2;34256 -1;36529 -1;45\
    526 -1;45980 -1;46584 -1;46806 -1;39423 -1;41757 -1;45404 -1;46054 -1;46206 -1;46513 -1;46728 \
    -2;46975 -2;42626 -1;43207 -1;47378 -1;47451 -1;47522 -1;47577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14965 B17088.146;27176 B17088.113;30171 B17088.82;34020 B17088.114;36355 B17088.84;34256 \
      B17088.115;36529 B17088.86;42013 B17088.116;42696 B17088.88;39091 B17088.117;41414 B1708\
      8.149;42013 B17088.118;42696 B17088.92;45526 B17088.119;45980 B17088.94;46584 B17088.120\
      \x3b46806 B17088.96;39423 B17088.121;41757 B17088.98;45404 B17088.122;46054 B17088.100;4\
      2626 B17088.123;43207 B17088.102;46728 B17088.124;46975 B17088.104;46206 B17088.125;4651\
      3 B17088.150;46728 B17088.126;46975 B17088.108;47378 B17088.127;47451 B17088.110;47522 B\
      17088.128;47577 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14962 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-399969) 67108864, degreeTerms% "14962 1;14964 -\
    1;31024 -1;33744 -1;34256 -1;36529 -1;39091 -1;41414 -1;42013 -1;42696 -1;44189 -1;45263 -1;45\
    526 -2;45980 -2;46584 -1;46806 -1;40014 -1;42277 -1;42626 -1;43207 -1;46206 -1;46513 -1;46728 \
    -1;46975 -1;46638 -1;47338 -1;47378 -2;47451 -2;47522 -1;47577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14964 B17088.146;31024 B17088.137;33744 B17088.85;34256 B17088.115;36529 B17088.86;39091 \
      B17088.130;41414 B17088.162;42013 B17088.116;42696 B17088.88;44189 B17088.138;45263 B170\
      88.163;45526 B17088.119;45980 B17088.94;45526 B17088.132;45980 B17088.95;46584 B17088.12\
      0;46806 B17088.96;40014 B17088.139;42277 B17088.166;42626 B17088.123;43207 B17088.102;46\
      206 B17088.134;46513 B17088.164;46728 B17088.124;46975 B17088.104;46638 B17088.140;4733\
      8 B17088.165;47378 B17088.127;47451 B17088.110;47378 B17088.136;47451 B17088.145;47522 B\
      17088.128;47577 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14962 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-399969) 67108864, degreeTerms% "14962 1;14964 -\
    1;31024 -1;33744 -1;39091 -1;41414 -1;34256 -1;36529 -1;42013 -1;42696 -1;44189 -1;45263 -1;45\
    526 -2;45980 -2;46584 -1;46806 -1;40014 -1;42277 -1;46206 -1;46513 -1;42626 -1;43207 -1;46728 \
    -1;46975 -1;46638 -1;47338 -1;47378 -2;47451 -2;47522 -1;47577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14964 B17088.146;31024 B17088.137;33744 B17088.85;34256 B17088.115;36529 B17088.86;39091 \
      B17088.130;41414 B17088.162;42013 B17088.116;42696 B17088.88;44189 B17088.138;45263 B170\
      88.163;45526 B17088.119;45980 B17088.94;45526 B17088.132;45980 B17088.95;46584 B17088.12\
      0;46806 B17088.96;40014 B17088.139;42277 B17088.166;42626 B17088.123;43207 B17088.102;46\
      206 B17088.134;46513 B17088.164;46728 B17088.124;46975 B17088.104;46638 B17088.140;4733\
      8 B17088.165;47378 B17088.127;47451 B17088.110;47378 B17088.136;47451 B17088.145;47522 B\
      17088.128;47577 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14962 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-308695) 33554432, degreeTerms% "14962 1;14963 -\
    1;36851 -1;37462 -1;39423 -2;41757 -2;45404 -1;46054 -1;40014 -2;42277 -2;42626 -2;43207 -2;46\
    206 -2;46513 -2;46728 -2;46975 -2;46638 -1;47338 -1;47378 -2;47451 -2;47522 -1;47577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14963 B17088.80;36851 B17088.143;37462 B17088.97;39423 B17088.121;41757 B17088.98;39423 B17088\
    .133;41757 B17088.99;45404 B17088.122;46054 B17088.100;40014 B17088.139;42277 B17088.166;4262\
    6 B17088.123;43207 B17088.102;46206 B17088.134;46513 B17088.164;46728 B17088.124;46975 B17088.\
    104;40014 B17088.142;42277 B17088.147;46206 B17088.125;46513 B17088.150;42626 B17088.135;4320\
    7 B17088.107;46728 B17088.126;46975 B17088.108;46638 B17088.140;47338 B17088.165;47378 B17088.\
    127;47451 B17088.110;47378 B17088.136;47451 B17088.145;47522 B17088.128;47577 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14967 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-410511) 33554432, degreeTerms% "14967 1;14973 -\
    1;26396 -1;30172 -1;30182 -1;36356 -1;33743 -1;36528 -1;41415 -1;42697 -1;33777 -1;41426 -1;36\
    546 -1;42720 -1;45266 -1;45981 -1;45991 -1;46807 -1;37442 -1;41743 -1;41745 -1;46053 -1;42275 \
    -1;43205 -1;46511 -1;46974 -1;42286 -1;46533 -1;43216 -1;46998 -1;47337 -1;47450 -1;47463 -1;4\
    7578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14973 B17088.80;26396 B17088.81;30172 B17088.82;30182 B17088.83;36356 B17088.84;33743 B17088.8\
    5;36528 B17088.86;41415 B17088.162;42697 B17088.88;33777 B17088.89;41426 B17088.149;36546 B170\
    88.91;42720 B17088.92;45266 B17088.163;45981 B17088.94;45991 B17088.95;46807 B17088.96;37442 B\
    17088.97;41743 B17088.98;41745 B17088.99;46053 B17088.100;42275 B17088.166;43205 B17088.102;46\
    511 B17088.164;46974 B17088.104;42286 B17088.147;46533 B17088.150;43216 B17088.107;46998 B1708\
    8.108;47337 B17088.154;47450 B17088.110;47463 B17088.145;47578 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14967 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1018711) 67108864, degreeTerms% "14967 1;14\
    972 -1;27177 -1;30172 -1;34021 -1;36356 -1;34255 -1;36528 -1;42014 -1;42697 -1;39114 -1;41\
    426 -1;42021 -1;42720 -1;45527 -1;45981 -1;46585 -1;46807 -1;39403 -1;41743 -1;45398 -1;46\
    053 -1;42624 -1;43205 -1;46727 -1;46974 -1;46241 -1;46533 -1;46745 -1;46998 -1;47377 -1;47\
    450 -1;47523 -1;47578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14972 B17088.80;27177 B17088.113;30172 B17088.82;34021 B17088.114;36356 B17088.84;34255 B17088\
    .115;36528 B17088.86;42014 B17088.116;42697 B17088.88;39114 B17088.117;41426 B17088.149;42021 \
    B17088.118;42720 B17088.92;45527 B17088.119;45981 B17088.94;46585 B17088.120;46807 B17088.96;3\
    9403 B17088.121;41743 B17088.98;45398 B17088.122;46053 B17088.100;42624 B17088.123;43205 B1708\
    8.102;46727 B17088.124;46974 B17088.104;46241 B17088.125;46533 B17088.150;46745 B17088.126;469\
    98 B17088.108;47377 B17088.127;47450 B17088.110;47523 B17088.128;47578 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14967 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-243767) 16777216, degreeTerms% "14967 1;14971 -\
    1;27182 -1;30182 -1;34021 -1;36356 -1;39092 -1;41415 -1;42014 -1;42697 -1;34281 -1;36546 -1;42\
    021 -1;42720 -1;45534 -1;45991 -1;46585 -1;46807 -1;39405 -1;41745 -1;45398 -1;46053 -1;46205 \
    -1;46511 -1;46727 -1;46974 -1;42652 -1;43216 -1;46745 -1;46998 -1;47402 -1;47463 -1;47523 -1;4\
    7578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14971 B17088.80;27182 B17088.129;30182 B17088.83;34021 B17088.114;36356 B17088.84;39092 B17088\
    .130;41415 B17088.162;42014 B17088.116;42697 B17088.88;34281 B17088.131;36546 B17088.91;42021 \
    B17088.118;42720 B17088.92;45534 B17088.132;45991 B17088.95;46585 B17088.120;46807 B17088.96;3\
    9405 B17088.133;41745 B17088.99;45398 B17088.122;46053 B17088.100;46205 B17088.134;46511 B1708\
    8.164;46727 B17088.124;46974 B17088.104;42652 B17088.135;43216 B17088.107;46745 B17088.126;469\
    98 B17088.108;47402 B17088.136;47463 B17088.145;47523 B17088.128;47578 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14967 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-521237) 33554432, degreeTerms% "14967 1;14970 -\
    1;31023 -1;33743 -1;34255 -1;36528 -1;39092 -1;41415 -1;42014 -1;42697 -1;44194 -1;45266 -1;45\
    527 -1;45981 -1;45534 -1;45991 -1;46585 -1;46807 -1;40008 -1;42275 -1;42624 -1;43205 -1;46205 \
    -1;46511 -1;46727 -1;46974 -1;46604 -1;47337 -1;47377 -1;47450 -1;47402 -1;47463 -1;47523 -1;4\
    7578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14970 B17088.80;31023 B17088.137;33743 B17088.85;34255 B17088.115;36528 B17088.86;39092 B\
      17088.130;41415 B17088.162;42014 B17088.116;42697 B17088.88;44194 B17088.138;45266 B1708\
      8.163;45527 B17088.119;45981 B17088.94;45534 B17088.132;45991 B17088.95;46585 B17088.120\
      \x3b46807 B17088.96;40008 B17088.139;42275 B17088.166;42624 B17088.123;43205 B17088.102;\
      46205 B17088.134;46511 B17088.164;46727 B17088.124;46974 B17088.104;46604 B17088.140;473\
      37 B17088.154;47377 B17088.127;47450 B17088.110;47402 B17088.136;47463 B17088.145;47523 \
      B17088.128;47578 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14967 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-815065) 67108864, degreeTerms% "14967 1;14\
    969 -1;31075 -1;33777 -1;39114 -1;41426 -1;34281 -1;36546 -1;42021 -1;42720 -1;44194 -1;45\
    266 -1;45527 -1;45981 -1;45534 -1;45991 -1;46585 -1;46807 -1;40056 -1;42286 -1;46241 -1;46\
    533 -1;42652 -1;43216 -1;46745 -1;46998 -1;46604 -1;47337 -1;47377 -1;47450 -1;47402 -1;47\
    463 -1;47523 -1;47578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14969 B17088.80;31075 B17088.141;33777 B17088.89;39114 B17088.117;41426 B17088.149;34281 \
      B17088.131;36546 B17088.91;42021 B17088.118;42720 B17088.92;44194 B17088.138;45266 B1708\
      8.163;45527 B17088.119;45981 B17088.94;45534 B17088.132;45991 B17088.95;46585 B17088.120\
      \x3b46807 B17088.96;40056 B17088.142;42286 B17088.147;46241 B17088.125;46533 B17088.150;\
      42652 B17088.135;43216 B17088.107;46745 B17088.126;46998 B17088.108;46604 B17088.140;473\
      37 B17088.154;47377 B17088.127;47450 B17088.110;47402 B17088.136;47463 B17088.145;47523 \
      B17088.128;47578 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14967 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-237675) 16777216, degreeTerms% "14967 1;14\
    968 -1;36821 -1;37442 -1;39403 -1;41743 -1;39405 -1;41745 -1;45398 -1;46053 -1;40008 -1;42\
    275 -1;42624 -1;43205 -1;46205 -1;46511 -1;46727 -1;46974 -1;40056 -1;42286 -1;46241 -1;46\
    533 -1;42652 -1;43216 -1;46745 -1;46998 -1;46604 -1;47337 -1;47377 -1;47450 -1;47402 -1;47\
    463 -1;47523 -1;47578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14968 B17088.80;36821 B17088.143;37442 B17088.97;39403 B17088.121;41743 B17088.98;39405 B17088\
    .133;41745 B17088.99;45398 B17088.122;46053 B17088.100;40008 B17088.139;42275 B17088.166;4262\
    4 B17088.123;43205 B17088.102;46205 B17088.134;46511 B17088.164;46727 B17088.124;46974 B17088.\
    104;40056 B17088.142;42286 B17088.147;46241 B17088.125;46533 B17088.150;42652 B17088.135;4321\
    6 B17088.107;46745 B17088.126;46998 B17088.108;46604 B17088.140;47337 B17088.154;47377 B17088.\
    127;47450 B17088.110;47402 B17088.136;47463 B17088.145;47523 B17088.128;47578 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14974 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-285771) 33554432, degreeTerms% "14974 1;14\
    980 -1;26398 -1;30174 -1;30184 -1;36357 -1;33749 -1;36530 -1;41418 -1;42698 -1;33791 -1;41\
    427 -1;36555 -1;42721 -1;45273 -1;45982 -1;45992 -1;46808 -1;37467 -1;41760 -1;41781 -1;46\
    055 -1;42281 -1;43209 -1;46517 -1;46976 -1;42311 -1;46544 -1;43237 -1;47007 -1;47344 -1;47\
    453 -1;47468 -1;47582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14980 B17088.80;26398 B17088.81;30174 B17088.82;30184 B17088.83;36357 B17088.84;33749 B17088.8\
    5;36530 B17088.86;41418 B17088.162;42698 B17088.88;33791 B17088.89;41427 B17088.90;36555 B1708\
    8.91;42721 B17088.92;45273 B17088.163;45982 B17088.94;45992 B17088.95;46808 B17088.96;37467 B1\
    7088.97;41760 B17088.98;41781 B17088.99;46055 B17088.100;42281 B17088.101;43209 B17088.102;465\
    17 B17088.164;46976 B17088.104;42311 B17088.147;46544 B17088.106;43237 B17088.107;47007 B17088\
    .108;47344 B17088.148;47453 B17088.110;47468 B17088.111;47582 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14974 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-827593) 67108864, degreeTerms% "14974 1;14\
    979 -1;27135 -1;30174 -1;33980 -1;36357 -1;34212 -1;36530 -1;41984 -1;42698 -1;39064 -1;41\
    427 -1;41985 -1;42721 -1;45475 -1;45982 -1;46579 -1;46808 -1;39376 -1;41760 -1;45354 -1;46\
    055 -1;42590 -1;43209 -1;46679 -1;46976 -1;46245 -1;46544 -1;46682 -1;47007 -1;47380 -1;47\
    453 -1;47527 -1;47582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14979 B17088.80;27135 B17088.113;30174 B17088.82;33980 B17088.114;36357 B17088.84;34212 B17088\
    .115;36530 B17088.86;41984 B17088.167;42698 B17088.88;39064 B17088.117;41427 B17088.90;41985 B\
    17088.155;42721 B17088.92;45475 B17088.119;45982 B17088.94;46579 B17088.168;46808 B17088.96;39\
    376 B17088.121;41760 B17088.98;45354 B17088.122;46055 B17088.100;42590 B17088.123;43209 B17088\
    .102;46679 B17088.124;46976 B17088.104;46245 B17088.157;46544 B17088.106;46682 B17088.126;4700\
    7 B17088.108;47380 B17088.127;47453 B17088.110;47527 B17088.128;47582 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14974 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-230689) 67108864, degreeTerms% "14974 1;14\
    978 -1;27136 -1;30184 -1;33980 -1;36357 -1;39060 -1;41418 -1;41984 -1;42698 -1;34218 -1;36\
    555 -1;41985 -1;42721 -1;45476 -1;45992 -1;46579 -1;46808 -1;39378 -1;41781 -1;45354 -1;46\
    055 -1;46207 -1;46517 -1;46679 -1;46976 -1;42596 -1;43237 -1;46682 -1;47007 -1;47404 -1;47\
    468 -1;47527 -1;47582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14978 B17088.80;27136 B17088.129;30184 B17088.83;33980 B17088.114;36357 B17088.84;39060 B17088\
    .130;41418 B17088.162;41984 B17088.167;42698 B17088.88;34218 B17088.131;36555 B17088.91;41985 \
    B17088.155;42721 B17088.92;45476 B17088.132;45992 B17088.95;46579 B17088.168;46808 B17088.96;3\
    9378 B17088.133;41781 B17088.99;45354 B17088.122;46055 B17088.100;46207 B17088.134;46517 B1708\
    8.164;46679 B17088.124;46976 B17088.104;42596 B17088.135;43237 B17088.107;46682 B17088.126;470\
    07 B17088.108;47404 B17088.169;47468 B17088.111;47527 B17088.128;47582 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14974 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-656543) 67108864, degreeTerms% "14974 1;14\
    977 -1;31025 -1;33749 -1;34212 -1;36530 -1;39060 -1;41418 -1;41984 -1;42698 -1;44195 -1;45\
    273 -1;45475 -1;45982 -1;45476 -1;45992 -1;46579 -1;46808 -1;40015 -1;42281 -1;42590 -1;43\
    209 -1;46207 -1;46517 -1;46679 -1;46976 -1;46643 -1;47344 -1;47380 -1;47453 -1;47404 -1;47\
    468 -1;47527 -1;47582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14977 B17088.80;31025 B17088.137;33749 B17088.85;34212 B17088.115;36530 B17088.86;39060 B\
      17088.130;41418 B17088.162;41984 B17088.167;42698 B17088.88;44195 B17088.138;45273 B1708\
      8.163;45475 B17088.119;45982 B17088.94;45476 B17088.132;45992 B17088.95;46579 B17088.168\
      \x3b46808 B17088.96;40015 B17088.139;42281 B17088.101;42590 B17088.123;43209 B17088.102;\
      46207 B17088.134;46517 B17088.164;46679 B17088.124;46976 B17088.104;46643 B17088.140;473\
      44 B17088.148;47380 B17088.127;47453 B17088.110;47404 B17088.169;47468 B17088.111;47527 \
      B17088.128;47582 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17200
end
end

/- ENReplay.Batches.Degree.B0269 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17216


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14974 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1140757) 67108864, degreeTerms% "14974 1;14\
    976 -1;31081 -1;33791 -1;39064 -1;41427 -1;34218 -1;36555 -1;41985 -1;42721 -1;44195 -1;45\
    273 -1;45475 -1;45982 -1;45476 -1;45992 -1;46579 -1;46808 -1;40090 -1;42311 -1;46245 -1;46\
    544 -1;42596 -1;43237 -1;46682 -1;47007 -1;46643 -1;47344 -1;47380 -1;47453 -1;47404 -1;47\
    468 -1;47527 -1;47582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14976 B17088.80;31081 B17088.141;33791 B17088.89;39064 B17088.117;41427 B17088.90;34218 B17088\
    .131;36555 B17088.91;41985 B17088.155;42721 B17088.92;44195 B17088.138;45273 B17088.163;45475 \
    B17088.119;45982 B17088.94;45476 B17088.132;45992 B17088.95;46579 B17088.168;46808 B17088.96;4\
    0090 B17088.142;42311 B17088.147;46245 B17088.157;46544 B17088.106;42596 B17088.135;43237 B170\
    88.107;46682 B17088.126;47007 B17088.108;46643 B17088.140;47344 B17088.148;47380 B17088.127;47\
    453 B17088.110;47404 B17088.169;47468 B17088.111;47527 B17088.128;47582 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14974 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-394559) 67108864, degreeTerms% "14974 1;14975 -\
    1;36852 -1;37467 -1;39376 -1;41760 -1;39378 -1;41781 -1;45354 -1;46055 -1;40015 -1;42281 -1;42\
    590 -1;43209 -1;46207 -1;46517 -1;46679 -1;46976 -1;40090 -1;42311 -1;46245 -1;46544 -1;42596 \
    -1;43237 -1;46682 -1;47007 -1;46643 -1;47344 -1;47380 -1;47453 -1;47404 -1;47468 -1;47527 -1;4\
    7582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14975 B17088.80;36852 B17088.143;37467 B17088.97;39376 B17088.121;41760 B17088.98;39378 B17088\
    .133;41781 B17088.99;45354 B17088.122;46055 B17088.100;40015 B17088.139;42281 B17088.101;4259\
    0 B17088.123;43209 B17088.102;46207 B17088.134;46517 B17088.164;46679 B17088.124;46976 B17088.\
    104;40090 B17088.142;42311 B17088.147;46245 B17088.157;46544 B17088.106;42596 B17088.135;4323\
    7 B17088.107;46682 B17088.126;47007 B17088.108;46643 B17088.140;47344 B17088.148;47380 B17088.\
    127;47453 B17088.110;47404 B17088.169;47468 B17088.111;47527 B17088.128;47582 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14981 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-536915) 33554432, degreeTerms% "14981 1;14987 -\
    1;26399 -1;30175 -1;30188 -1;36358 -1;33751 -1;36532 -1;41423 -1;42700 -1;33788 -1;41427 -1;36\
    559 -1;42725 -1;45271 -1;45983 -1;45996 -1;46810 -1;37468 -1;41761 -1;41786 -1;46057 -1;42282 \
    -1;43210 -1;46519 -1;46978 -1;42305 -1;46544 -1;43239 -1;47010 -1;47343 -1;47455 -1;47471 -1;4\
    7583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14987 B17088.80;26399 B17088.81;30175 B17088.82;30188 B17088.83;36358 B17088.84;33751 B17088.8\
    5;36532 B17088.86;41423 B17088.162;42700 B17088.88;33788 B17088.89;41427 B17088.149;36559 B170\
    88.91;42725 B17088.92;45271 B17088.163;45983 B17088.94;45996 B17088.95;46810 B17088.96;37468 B\
    17088.97;41761 B17088.98;41786 B17088.99;46057 B17088.100;42282 B17088.101;43210 B17088.102;46\
    519 B17088.164;46978 B17088.104;42305 B17088.147;46544 B17088.150;43239 B17088.107;47010 B1708\
    8.108;47343 B17088.148;47455 B17088.110;47471 B17088.111;47583 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14981 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1010805) 67108864, degreeTerms% "14981 1;14\
    986 -1;27145 -1;30175 -1;34001 -1;36358 -1;34233 -1;36532 -1;41996 -1;42700 -1;39041 -1;41\
    427 -1;42016 -1;42725 -1;45487 -1;45983 -1;46587 -1;46810 -1;39386 -1;41761 -1;45386 -1;46\
    057 -1;42611 -1;43210 -1;46715 -1;46978 -1;46211 -1;46544 -1;46753 -1;47010 -1;47382 -1;47\
    455 -1;47528 -1;47583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14986 B17088.80;27145 B17088.113;30175 B17088.82;34001 B17088.114;36358 B17088.84;34233 B17088\
    .115;36532 B17088.86;41996 B17088.167;42700 B17088.88;39041 B17088.117;41427 B17088.149;42016 \
    B17088.155;42725 B17088.92;45487 B17088.119;45983 B17088.94;46587 B17088.120;46810 B17088.96;3\
    9386 B17088.121;41761 B17088.98;45386 B17088.122;46057 B17088.100;42611 B17088.123;43210 B1708\
    8.102;46715 B17088.124;46978 B17088.104;46211 B17088.157;46544 B17088.150;46753 B17088.126;470\
    10 B17088.108;47382 B17088.127;47455 B17088.110;47528 B17088.128;47583 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14981 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-860985) 67108864, degreeTerms% "14981 1;14985 -\
    1;27183 -1;30188 -1;34001 -1;36358 -1;39093 -1;41423 -1;41996 -1;42700 -1;34263 -1;36559 -1;42\
    016 -1;42725 -1;45535 -1;45996 -1;46587 -1;46810 -1;39431 -1;41786 -1;45386 -1;46057 -1;46209 \
    -1;46519 -1;46715 -1;46978 -1;42634 -1;43239 -1;46753 -1;47010 -1;47416 -1;47471 -1;47528 -1;4\
    7583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14985 B17088.80;27183 B17088.129;30188 B17088.83;34001 B17088.114;36358 B17088.84;39093 B17088\
    .130;41423 B17088.162;41996 B17088.167;42700 B17088.88;34263 B17088.131;36559 B17088.91;42016 \
    B17088.155;42725 B17088.92;45535 B17088.132;45996 B17088.95;46587 B17088.120;46810 B17088.96;3\
    9431 B17088.133;41786 B17088.99;45386 B17088.122;46057 B17088.100;46209 B17088.134;46519 B1708\
    8.164;46715 B17088.124;46978 B17088.104;42634 B17088.135;43239 B17088.107;46753 B17088.126;470\
    10 B17088.108;47416 B17088.136;47471 B17088.111;47528 B17088.128;47583 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14981 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1011309) 67108864, degreeTerms% "14981 1;14\
    984 -1;31027 -1;33751 -1;34233 -1;36532 -1;39093 -1;41423 -1;41996 -1;42700 -1;44190 -1;45\
    271 -1;45487 -1;45983 -1;45535 -1;45996 -1;46587 -1;46810 -1;40016 -1;42282 -1;42611 -1;43\
    210 -1;46209 -1;46519 -1;46715 -1;46978 -1;46639 -1;47343 -1;47382 -1;47455 -1;47416 -1;47\
    471 -1;47528 -1;47583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14984 B17088.80;31027 B17088.137;33751 B17088.85;34233 B17088.115;36532 B17088.86;39093 B\
      17088.130;41423 B17088.162;41996 B17088.167;42700 B17088.88;44190 B17088.138;45271 B1708\
      8.163;45487 B17088.119;45983 B17088.94;45535 B17088.132;45996 B17088.95;46587 B17088.120\
      \x3b46810 B17088.96;40016 B17088.139;42282 B17088.101;42611 B17088.123;43210 B17088.102;\
      46209 B17088.134;46519 B17088.164;46715 B17088.124;46978 B17088.104;46639 B17088.140;473\
      43 B17088.148;47382 B17088.127;47455 B17088.110;47416 B17088.136;47471 B17088.111;47528 \
      B17088.128;47583 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14981 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-655169) 67108864, degreeTerms% "14981 1;14983 -\
    1;31035 -1;33788 -1;39041 -1;41427 -1;34263 -1;36559 -1;42016 -1;42725 -1;44190 -1;45271 -1;45\
    487 -1;45983 -1;45535 -1;45996 -1;46587 -1;46810 -1;40026 -1;42305 -1;46211 -1;46544 -1;42634 \
    -1;43239 -1;46753 -1;47010 -1;46639 -1;47343 -1;47382 -1;47455 -1;47416 -1;47471 -1;47528 -1;4\
    7583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14983 B17088.80;31035 B17088.141;33788 B17088.89;39041 B17088.117;41427 B17088.149;34263 \
      B17088.131;36559 B17088.91;42016 B17088.155;42725 B17088.92;44190 B17088.138;45271 B1708\
      8.163;45487 B17088.119;45983 B17088.94;45535 B17088.132;45996 B17088.95;46587 B17088.120\
      \x3b46810 B17088.96;40026 B17088.142;42305 B17088.147;46211 B17088.157;46544 B17088.150;\
      42634 B17088.135;43239 B17088.107;46753 B17088.126;47010 B17088.108;46639 B17088.140;473\
      43 B17088.148;47382 B17088.127;47455 B17088.110;47416 B17088.136;47471 B17088.111;47528 \
      B17088.128;47583 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14981 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-777395) 67108864, degreeTerms% "14981 1;14982 -\
    1;36853 -1;37468 -1;39386 -1;41761 -1;39431 -1;41786 -1;45386 -1;46057 -1;40016 -1;42282 -1;42\
    611 -1;43210 -1;46209 -1;46519 -1;46715 -1;46978 -1;40026 -1;42305 -1;46211 -1;46544 -1;42634 \
    -1;43239 -1;46753 -1;47010 -1;46639 -1;47343 -1;47382 -1;47455 -1;47416 -1;47471 -1;47528 -1;4\
    7583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14982 B17088.80;36853 B17088.143;37468 B17088.97;39386 B17088.121;41761 B17088.98;39431 B17088\
    .133;41786 B17088.99;45386 B17088.122;46057 B17088.100;40016 B17088.139;42282 B17088.101;4261\
    1 B17088.123;43210 B17088.102;46209 B17088.134;46519 B17088.164;46715 B17088.124;46978 B17088.\
    104;40026 B17088.142;42305 B17088.147;46211 B17088.157;46544 B17088.150;42634 B17088.135;4323\
    9 B17088.107;46753 B17088.126;47010 B17088.108;46639 B17088.140;47343 B17088.148;47382 B17088.\
    127;47455 B17088.110;47416 B17088.136;47471 B17088.111;47528 B17088.128;47583 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14988 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-587795) 67108864, degreeTerms% "14988 1;14994 -\
    1;26400 -1;30176 -1;30189 -1;36359 -1;33750 -1;36531 -1;41424 -1;42701 -1;33794 -1;41428 -1;36\
    562 -1;42727 -1;45274 -1;45984 -1;45997 -1;46811 -1;37464 -1;41759 -1;41784 -1;46056 -1;42280 \
    -1;43208 -1;46518 -1;46977 -1;42309 -1;46547 -1;43241 -1;47013 -1;47342 -1;47454 -1;47472 -1;4\
    7584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14994 B17088.80;26400 B17088.81;30176 B17088.82;30189 B17088.83;36359 B17088.84;33750 B17088.8\
    5;36531 B17088.86;41424 B17088.162;42701 B17088.88;33794 B17088.89;41428 B17088.149;36562 B170\
    88.91;42727 B17088.92;45274 B17088.163;45984 B17088.94;45997 B17088.95;46811 B17088.96;37464 B\
    17088.97;41759 B17088.98;41784 B17088.99;46056 B17088.100;42280 B17088.101;43208 B17088.102;46\
    518 B17088.164;46977 B17088.104;42309 B17088.147;46547 B17088.150;43241 B17088.107;47013 B1708\
    8.108;47342 B17088.165;47454 B17088.110;47472 B17088.111;47584 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14988 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-160501) 16777216, degreeTerms% "14988 1;14993 -\
    1;27154 -1;30176 -1;34009 -1;36359 -1;34223 -1;36531 -1;42003 -1;42701 -1;39074 -1;41428 -1;42\
    023 -1;42727 -1;45508 -1;45984 -1;46588 -1;46811 -1;39353 -1;41759 -1;45366 -1;46056 -1;42578 \
    -1;43208 -1;46704 -1;46977 -1;46233 -1;46547 -1;46757 -1;47013 -1;47381 -1;47454 -1;47529 -1;4\
    7584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14993 B17088.80;27154 B17088.113;30176 B17088.82;34009 B17088.114;36359 B17088.84;34223 B17088\
    .115;36531 B17088.86;42003 B17088.116;42701 B17088.88;39074 B17088.117;41428 B17088.149;42023 \
    B17088.118;42727 B17088.92;45508 B17088.119;45984 B17088.94;46588 B17088.120;46811 B17088.96;3\
    9353 B17088.121;41759 B17088.98;45366 B17088.122;46056 B17088.100;42578 B17088.123;43208 B1708\
    8.102;46704 B17088.124;46977 B17088.104;46233 B17088.157;46547 B17088.150;46757 B17088.126;470\
    13 B17088.108;47381 B17088.127;47454 B17088.110;47529 B17088.128;47584 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14988 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-28981) 2097152, degreeTerms% "14988 1;1499\
    2 -1;27184 -1;30189 -1;34009 -1;36359 -1;39094 -1;41424 -1;42003 -1;42701 -1;34284 -1;3656\
    2 -1;42023 -1;42727 -1;45536 -1;45997 -1;46588 -1;46811 -1;39412 -1;41784 -1;45366 -1;4605\
    6 -1;46208 -1;46518 -1;46704 -1;46977 -1;42660 -1;43241 -1;46757 -1;47013 -1;47418 -1;4747\
    2 -1;47529 -1;47584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14992 B17088.80;27184 B17088.129;30189 B17088.83;34009 B17088.114;36359 B17088.84;39094 B17088\
    .130;41424 B17088.162;42003 B17088.116;42701 B17088.88;34284 B17088.131;36562 B17088.91;42023 \
    B17088.118;42727 B17088.92;45536 B17088.132;45997 B17088.95;46588 B17088.120;46811 B17088.96;3\
    9412 B17088.133;41784 B17088.99;45366 B17088.122;46056 B17088.100;46208 B17088.134;46518 B1708\
    8.164;46704 B17088.124;46977 B17088.104;42660 B17088.135;43241 B17088.107;46757 B17088.126;470\
    13 B17088.108;47418 B17088.136;47472 B17088.111;47529 B17088.128;47584 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14988 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-19085) 2097152, degreeTerms% "14988 1;1499\
    1 -1;31026 -1;33750 -1;34223 -1;36531 -1;39094 -1;41424 -1;42003 -1;42701 -1;44196 -1;4527\
    4 -1;45508 -1;45984 -1;45536 -1;45997 -1;46588 -1;46811 -1;40009 -1;42280 -1;42578 -1;4320\
    8 -1;46208 -1;46518 -1;46704 -1;46977 -1;46613 -1;47342 -1;47381 -1;47454 -1;47418 -1;4747\
    2 -1;47529 -1;47584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14991 B17088.80;31026 B17088.137;33750 B17088.85;34223 B17088.115;36531 B17088.86;39094 B\
      17088.130;41424 B17088.162;42003 B17088.116;42701 B17088.88;44196 B17088.138;45274 B1708\
      8.163;45508 B17088.119;45984 B17088.94;45536 B17088.132;45997 B17088.95;46588 B17088.120\
      \x3b46811 B17088.96;40009 B17088.139;42280 B17088.101;42578 B17088.123;43208 B17088.102;\
      46208 B17088.134;46518 B17088.164;46704 B17088.124;46977 B17088.104;46613 B17088.140;473\
      42 B17088.165;47381 B17088.127;47454 B17088.110;47418 B17088.136;47472 B17088.111;47529 \
      B17088.128;47584 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14988 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-317361) 67108864, degreeTerms% "14988 1;14\
    990 -1;31084 -1;33794 -1;39074 -1;41428 -1;34284 -1;36562 -1;42023 -1;42727 -1;44196 -1;45\
    274 -1;45508 -1;45984 -1;45536 -1;45997 -1;46588 -1;46811 -1;40071 -1;42309 -1;46233 -1;46\
    547 -1;42660 -1;43241 -1;46757 -1;47013 -1;46613 -1;47342 -1;47381 -1;47454 -1;47418 -1;47\
    472 -1;47529 -1;47584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14990 B17088.80;31084 B17088.141;33794 B17088.89;39074 B17088.117;41428 B17088.149;34284 \
      B17088.131;36562 B17088.91;42023 B17088.118;42727 B17088.92;44196 B17088.138;45274 B1708\
      8.163;45508 B17088.119;45984 B17088.94;45536 B17088.132;45997 B17088.95;46588 B17088.120\
      \x3b46811 B17088.96;40071 B17088.142;42309 B17088.147;46233 B17088.157;46547 B17088.150;\
      42660 B17088.135;43241 B17088.107;46757 B17088.126;47013 B17088.108;46613 B17088.140;473\
      42 B17088.165;47381 B17088.127;47454 B17088.110;47418 B17088.136;47472 B17088.111;47529 \
      B17088.128;47584 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14988 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-624417) 67108864, degreeTerms% "14988 1;14\
    989 -1;36829 -1;37464 -1;39353 -1;41759 -1;39412 -1;41784 -1;45366 -1;46056 -1;40009 -1;42\
    280 -1;42578 -1;43208 -1;46208 -1;46518 -1;46704 -1;46977 -1;40071 -1;42309 -1;46233 -1;46\
    547 -1;42660 -1;43241 -1;46757 -1;47013 -1;46613 -1;47342 -1;47381 -1;47454 -1;47418 -1;47\
    472 -1;47529 -1;47584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14989 B17088.80;36829 B17088.143;37464 B17088.97;39353 B17088.121;41759 B17088.98;39412 B17088\
    .133;41784 B17088.99;45366 B17088.122;46056 B17088.100;40009 B17088.139;42280 B17088.101;4257\
    8 B17088.123;43208 B17088.102;46208 B17088.134;46518 B17088.164;46704 B17088.124;46977 B17088.\
    104;40071 B17088.142;42309 B17088.147;46233 B17088.157;46547 B17088.150;42660 B17088.135;4324\
    1 B17088.107;46757 B17088.126;47013 B17088.108;46613 B17088.140;47342 B17088.165;47381 B17088.\
    127;47454 B17088.110;47418 B17088.136;47472 B17088.111;47529 B17088.128;47584 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14995 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1378875) 67108864, degreeTerms% "14995 1;1\
    5001 -1;26401 -1;30178 -1;30185 -1;36360 -1;33746 -1;36533 -1;41417 -1;42702 -1;33793 -1;4\
    1429 -1;36557 -1;42723 -1;45269 -1;45985 -1;45993 -1;46813 -1;37469 -1;41765 -1;41782 -1;4\
    6058 -1;42278 -1;43211 -1;46514 -1;46979 -1;42312 -1;46546 -1;43238 -1;47009 -1;47341 -1;4\
    7459 -1;47469 -1;47585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15001 B17088.80;26401 B17088.81;30178 B17088.82;30185 B17088.83;36360 B17088.84;33746 B17088.8\
    5;36533 B17088.86;41417 B17088.162;42702 B17088.88;33793 B17088.89;41429 B17088.90;36557 B1708\
    8.91;42723 B17088.92;45269 B17088.163;45985 B17088.94;45993 B17088.95;46813 B17088.96;37469 B1\
    7088.97;41765 B17088.98;41782 B17088.99;46058 B17088.100;42278 B17088.101;43211 B17088.102;465\
    14 B17088.164;46979 B17088.104;42312 B17088.147;46546 B17088.106;43238 B17088.107;47009 B17088\
    .108;47341 B17088.165;47459 B17088.110;47469 B17088.111;47585 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14995 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1452761) 67108864, degreeTerms% "14995 1;1\
    5000 -1;27178 -1;30178 -1;34002 -1;36360 -1;34251 -1;36533 -1;42015 -1;42702 -1;39115 -1;4\
    1429 -1;41997 -1;42723 -1;45528 -1;45985 -1;46589 -1;46813 -1;39424 -1;41765 -1;45387 -1;4\
    6058 -1;42621 -1;43211 -1;46729 -1;46979 -1;46249 -1;46546 -1;46718 -1;47009 -1;47386 -1;4\
    7459 -1;47530 -1;47585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15000 B17088.80;27178 B17088.113;30178 B17088.82;34002 B17088.170;36360 B17088.84;34251 B17088\
    .115;36533 B17088.86;42015 B17088.116;42702 B17088.88;39115 B17088.117;41429 B17088.90;41997 B\
    17088.155;42723 B17088.92;45528 B17088.119;45985 B17088.94;46589 B17088.120;46813 B17088.96;39\
    424 B17088.121;41765 B17088.98;45387 B17088.160;46058 B17088.100;42621 B17088.123;43211 B17088\
    .102;46729 B17088.124;46979 B17088.104;46249 B17088.125;46546 B17088.106;46718 B17088.126;4700\
    9 B17088.108;47386 B17088.127;47459 B17088.110;47530 B17088.128;47585 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17232


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14995 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1208769) 67108864, degreeTerms% "14995 1;14\
    999 -1;27146 -1;30185 -1;34002 -1;36360 -1;39037 -1;41417 -1;42015 -1;42702 -1;34239 -1;36\
    557 -1;41997 -1;42723 -1;45488 -1;45993 -1;46589 -1;46813 -1;39388 -1;41782 -1;45387 -1;46\
    058 -1;46200 -1;46514 -1;46729 -1;46979 -1;42617 -1;43238 -1;46718 -1;47009 -1;47412 -1;47\
    469 -1;47530 -1;47585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14999 B17088.80;27146 B17088.129;30185 B17088.83;34002 B17088.170;36360 B17088.84;39037 B17088\
    .130;41417 B17088.162;42015 B17088.116;42702 B17088.88;34239 B17088.131;36557 B17088.91;41997 \
    B17088.155;42723 B17088.92;45488 B17088.132;45993 B17088.95;46589 B17088.120;46813 B17088.96;3\
    9388 B17088.133;41782 B17088.99;45387 B17088.160;46058 B17088.100;46200 B17088.134;46514 B1708\
    8.164;46729 B17088.124;46979 B17088.104;42617 B17088.135;43238 B17088.107;46718 B17088.126;470\
    09 B17088.108;47412 B17088.136;47469 B17088.111;47530 B17088.128;47585 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14995 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1924857) 67108864, degreeTerms% "14995 1;14\
    998 -1;31018 -1;33746 -1;34251 -1;36533 -1;39037 -1;41417 -1;42015 -1;42702 -1;44187 -1;45\
    269 -1;45528 -1;45985 -1;45488 -1;45993 -1;46589 -1;46813 -1;40005 -1;42278 -1;42621 -1;43\
    211 -1;46200 -1;46514 -1;46729 -1;46979 -1;46636 -1;47341 -1;47386 -1;47459 -1;47412 -1;47\
    469 -1;47530 -1;47585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14998 B17088.80;31018 B17088.137;33746 B17088.85;34251 B17088.115;36533 B17088.86;39037 B\
      17088.130;41417 B17088.162;42015 B17088.116;42702 B17088.88;44187 B17088.138;45269 B1708\
      8.163;45528 B17088.119;45985 B17088.94;45488 B17088.132;45993 B17088.95;46589 B17088.120\
      \x3b46813 B17088.96;40005 B17088.139;42278 B17088.101;42621 B17088.123;43211 B17088.102;\
      46200 B17088.134;46514 B17088.164;46729 B17088.124;46979 B17088.104;46636 B17088.140;473\
      41 B17088.165;47386 B17088.127;47459 B17088.110;47412 B17088.136;47469 B17088.111;47530 \
      B17088.128;47585 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14995 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-85507) 4194304, degreeTerms% "14995 1;1499\
    7 -1;31083 -1;33793 -1;39115 -1;41429 -1;34239 -1;36557 -1;41997 -1;42723 -1;44187 -1;4526\
    9 -1;45528 -1;45985 -1;45488 -1;45993 -1;46589 -1;46813 -1;40091 -1;42312 -1;46249 -1;4654\
    6 -1;42617 -1;43238 -1;46718 -1;47009 -1;46636 -1;47341 -1;47386 -1;47459 -1;47412 -1;4746\
    9 -1;47530 -1;47585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14997 B17088.80;31083 B17088.141;33793 B17088.89;39115 B17088.117;41429 B17088.90;34239 B17088\
    .131;36557 B17088.91;41997 B17088.155;42723 B17088.92;44187 B17088.138;45269 B17088.163;45528 \
    B17088.119;45985 B17088.94;45488 B17088.132;45993 B17088.95;46589 B17088.120;46813 B17088.96;4\
    0091 B17088.142;42312 B17088.147;46249 B17088.125;46546 B17088.106;42617 B17088.135;43238 B170\
    88.107;46718 B17088.126;47009 B17088.108;46636 B17088.140;47341 B17088.165;47386 B17088.127;47\
    459 B17088.110;47412 B17088.136;47469 B17088.111;47530 B17088.128;47585 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14995 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1047073) 67108864, degreeTerms% "14995 1;14\
    996 -1;36854 -1;37469 -1;39424 -1;41765 -1;39388 -1;41782 -1;45387 -1;46058 -1;40005 -1;42\
    278 -1;42621 -1;43211 -1;46200 -1;46514 -1;46729 -1;46979 -1;40091 -1;42312 -1;46249 -1;46\
    546 -1;42617 -1;43238 -1;46718 -1;47009 -1;46636 -1;47341 -1;47386 -1;47459 -1;47412 -1;47\
    469 -1;47530 -1;47585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14996 B17088.80;36854 B17088.143;37469 B17088.97;39424 B17088.121;41765 B17088.98;39388 B17088\
    .133;41782 B17088.99;45387 B17088.160;46058 B17088.100;40005 B17088.139;42278 B17088.101;4262\
    1 B17088.123;43211 B17088.102;46200 B17088.134;46514 B17088.164;46729 B17088.124;46979 B17088.\
    104;40091 B17088.142;42312 B17088.147;46249 B17088.125;46546 B17088.106;42617 B17088.135;4323\
    8 B17088.107;46718 B17088.126;47009 B17088.108;46636 B17088.140;47341 B17088.165;47386 B17088.\
    127;47459 B17088.110;47412 B17088.136;47469 B17088.111;47530 B17088.128;47585 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15002 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-679449) 67108864, degreeTerms% "15002 1;15008 -\
    1;26402 -1;30179 -1;30186 -1;36361 -1;33752 -1;36535 -1;41419 -1;42704 -1;33792 -1;41430 -1;36\
    556 -1;42724 -1;45275 -1;45986 -1;45995 -1;46814 -1;37465 -1;41763 -1;41780 -1;46060 -1;42281 \
    -1;43213 -1;46520 -1;46982 -1;42308 -1;46545 -1;43236 -1;47008 -1;47344 -1;47461 -1;47470 -1;4\
    7586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15008 B17088.80;26402 B17088.81;30179 B17088.82;30186 B17088.83;36361 B17088.84;33752 B17088.8\
    5;36535 B17088.86;41419 B17088.162;42704 B17088.88;33792 B17088.89;41430 B17088.90;36556 B1708\
    8.91;42724 B17088.92;45275 B17088.163;45986 B17088.94;45995 B17088.95;46814 B17088.96;37465 B1\
    7088.97;41763 B17088.98;41780 B17088.99;46060 B17088.100;42281 B17088.166;43213 B17088.102;465\
    20 B17088.164;46982 B17088.104;42308 B17088.147;46545 B17088.106;43236 B17088.107;47008 B17088\
    .108;47344 B17088.165;47461 B17088.110;47470 B17088.111;47586 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15002 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-147275) 8388608, degreeTerms% "15002 1;1500\
    7 -1;27179 -1;30179 -1;34010 -1;36361 -1;34257 -1;36535 -1;42017 -1;42704 -1;39116 -1;4143\
    0 -1;42004 -1;42724 -1;45529 -1;45986 -1;46590 -1;46814 -1;39410 -1;41763 -1;45367 -1;4606\
    0 -1;42627 -1;43213 -1;46733 -1;46982 -1;46248 -1;46545 -1;46707 -1;47008 -1;47388 -1;4746\
    1 -1;47531 -1;47586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15007 B17088.80;27179 B17088.113;30179 B17088.82;34010 B17088.170;36361 B17088.84;34257 B17088\
    .115;36535 B17088.86;42017 B17088.116;42704 B17088.88;39116 B17088.117;41430 B17088.90;42004 B\
    17088.118;42724 B17088.92;45529 B17088.119;45986 B17088.94;46590 B17088.120;46814 B17088.96;39\
    410 B17088.121;41763 B17088.98;45367 B17088.160;46060 B17088.100;42627 B17088.123;43213 B17088\
    .102;46733 B17088.124;46982 B17088.104;46248 B17088.125;46545 B17088.106;46707 B17088.126;4700\
    8 B17088.108;47388 B17088.127;47461 B17088.110;47531 B17088.128;47586 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15002 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1259325) 67108864, degreeTerms% "15002 1;15\
    006 -1;27155 -1;30186 -1;34010 -1;36361 -1;39070 -1;41419 -1;42017 -1;42704 -1;34229 -1;36\
    556 -1;42004 -1;42724 -1;45509 -1;45995 -1;46590 -1;46814 -1;39355 -1;41780 -1;45367 -1;46\
    060 -1;46210 -1;46520 -1;46733 -1;46982 -1;42584 -1;43236 -1;46707 -1;47008 -1;47394 -1;47\
    470 -1;47531 -1;47586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15006 B17088.80;27155 B17088.129;30186 B17088.83;34010 B17088.170;36361 B17088.84;39070 B17088\
    .130;41419 B17088.162;42017 B17088.116;42704 B17088.88;34229 B17088.131;36556 B17088.91;42004 \
    B17088.118;42724 B17088.92;45509 B17088.132;45995 B17088.95;46590 B17088.120;46814 B17088.96;3\
    9355 B17088.133;41780 B17088.99;45367 B17088.160;46060 B17088.100;46210 B17088.134;46520 B1708\
    8.164;46733 B17088.124;46982 B17088.104;42584 B17088.135;43236 B17088.107;46707 B17088.126;470\
    08 B17088.108;47394 B17088.169;47470 B17088.111;47531 B17088.128;47586 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15002 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-536763) 67108864, degreeTerms% "15002 1;15005 -\
    1;31028 -1;33752 -1;34257 -1;36535 -1;39070 -1;41419 -1;42017 -1;42704 -1;44197 -1;45275 -1;45\
    529 -1;45986 -1;45509 -1;45995 -1;46590 -1;46814 -1;40010 -1;42281 -1;42627 -1;43213 -1;46210 \
    -1;46520 -1;46733 -1;46982 -1;46616 -1;47344 -1;47388 -1;47461 -1;47394 -1;47470 -1;47531 -1;4\
    7586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15005 B17088.80;31028 B17088.137;33752 B17088.85;34257 B17088.115;36535 B17088.86;39070 B\
      17088.130;41419 B17088.162;42017 B17088.116;42704 B17088.88;44197 B17088.138;45275 B1708\
      8.163;45529 B17088.119;45986 B17088.94;45509 B17088.132;45995 B17088.95;46590 B17088.120\
      \x3b46814 B17088.96;40010 B17088.139;42281 B17088.166;42627 B17088.123;43213 B17088.102;\
      46210 B17088.134;46520 B17088.164;46733 B17088.124;46982 B17088.104;46616 B17088.153;473\
      44 B17088.165;47388 B17088.127;47461 B17088.110;47394 B17088.169;47470 B17088.111;47531 \
      B17088.128;47586 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15002 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-817145) 67108864, degreeTerms% "15002 1;15004 -\
    1;31082 -1;33792 -1;39116 -1;41430 -1;34229 -1;36556 -1;42004 -1;42724 -1;44197 -1;45275 -1;45\
    529 -1;45986 -1;45509 -1;45995 -1;46590 -1;46814 -1;40064 -1;42308 -1;46248 -1;46545 -1;42584 \
    -1;43236 -1;46707 -1;47008 -1;46616 -1;47344 -1;47388 -1;47461 -1;47394 -1;47470 -1;47531 -1;4\
    7586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15004 B17088.80;31082 B17088.141;33792 B17088.89;39116 B17088.117;41430 B17088.90;34229 B17088\
    .131;36556 B17088.91;42004 B17088.118;42724 B17088.92;44197 B17088.138;45275 B17088.163;45529 \
    B17088.119;45986 B17088.94;45509 B17088.132;45995 B17088.95;46590 B17088.120;46814 B17088.96;4\
    0064 B17088.142;42308 B17088.147;46248 B17088.125;46545 B17088.106;42584 B17088.135;43236 B170\
    88.107;46707 B17088.126;47008 B17088.108;46616 B17088.153;47344 B17088.165;47388 B17088.127;47\
    461 B17088.110;47394 B17088.169;47470 B17088.111;47531 B17088.128;47586 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15002 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-567669) 67108864, degreeTerms% "15002 1;15003 -\
    1;36831 -1;37465 -1;39410 -1;41763 -1;39355 -1;41780 -1;45367 -1;46060 -1;40010 -1;42281 -1;42\
    627 -1;43213 -1;46210 -1;46520 -1;46733 -1;46982 -1;40064 -1;42308 -1;46248 -1;46545 -1;42584 \
    -1;43236 -1;46707 -1;47008 -1;46616 -1;47344 -1;47388 -1;47461 -1;47394 -1;47470 -1;47531 -1;4\
    7586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15003 B17088.80;36831 B17088.161;37465 B17088.97;39410 B17088.121;41763 B17088.98;39355 B17088\
    .133;41780 B17088.99;45367 B17088.160;46060 B17088.100;40010 B17088.139;42281 B17088.166;4262\
    7 B17088.123;43213 B17088.102;46210 B17088.134;46520 B17088.164;46733 B17088.124;46982 B17088.\
    104;40064 B17088.142;42308 B17088.147;46248 B17088.125;46545 B17088.106;42584 B17088.135;4323\
    6 B17088.107;46707 B17088.126;47008 B17088.108;46616 B17088.153;47344 B17088.165;47388 B17088.\
    127;47461 B17088.110;47394 B17088.169;47470 B17088.111;47531 B17088.128;47586 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15009 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-514145) 33554432, degreeTerms% "15009 1;15\
    015 -1;26403 -1;30180 -1;30190 -1;36362 -1;33747 -1;36534 -1;41421 -1;42706 -1;33789 -1;41\
    429 -1;36560 -1;42729 -1;45268 -1;45987 -1;45998 -1;46817 -1;37470 -1;41766 -1;41787 -1;46\
    059 -1;42279 -1;43212 -1;46516 -1;46980 -1;42306 -1;46546 -1;43240 -1;47011 -1;47340 -1;47\
    460 -1;47473 -1;47587 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15015 B17088.80;26403 B17088.81;30180 B17088.82;30190 B17088.83;36362 B17088.84;33747 B17088.8\
    5;36534 B17088.86;41421 B17088.162;42706 B17088.88;33789 B17088.89;41429 B17088.149;36560 B170\
    88.91;42729 B17088.92;45268 B17088.163;45987 B17088.94;45998 B17088.95;46817 B17088.96;37470 B\
    17088.97;41766 B17088.98;41787 B17088.99;46059 B17088.100;42279 B17088.166;43212 B17088.102;46\
    516 B17088.164;46980 B17088.104;42306 B17088.147;46546 B17088.150;43240 B17088.107;47011 B1708\
    8.108;47340 B17088.165;47460 B17088.110;47473 B17088.111;47587 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15009 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-399737) 33554432, degreeTerms% "15009 1;15\
    014 -1;27180 -1;30180 -1;34022 -1;36362 -1;34252 -1;36534 -1;42019 -1;42706 -1;39098 -1;41\
    429 -1;42025 -1;42729 -1;45530 -1;45987 -1;46593 -1;46817 -1;39425 -1;41766 -1;45405 -1;46\
    059 -1;42623 -1;43212 -1;46731 -1;46980 -1;46223 -1;46546 -1;46755 -1;47011 -1;47387 -1;47\
    460 -1;47532 -1;47587 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15014 B17088.80;27180 B17088.113;30180 B17088.82;34022 B17088.114;36362 B17088.84;34252 B17088\
    .115;36534 B17088.86;42019 B17088.116;42706 B17088.88;39098 B17088.117;41429 B17088.149;42025 \
    B17088.118;42729 B17088.92;45530 B17088.119;45987 B17088.94;46593 B17088.120;46817 B17088.96;3\
    9425 B17088.121;41766 B17088.98;45405 B17088.122;46059 B17088.100;42623 B17088.123;43212 B1708\
    8.102;46731 B17088.124;46980 B17088.104;46223 B17088.157;46546 B17088.150;46755 B17088.126;470\
    11 B17088.108;47387 B17088.127;47460 B17088.110;47532 B17088.128;47587 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15009 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-766871) 33554432, degreeTerms% "15009 1;15\
    013 -1;27185 -1;30190 -1;34022 -1;36362 -1;39088 -1;41421 -1;42019 -1;42706 -1;34269 -1;36\
    560 -1;42025 -1;42729 -1;45537 -1;45998 -1;46593 -1;46817 -1;39432 -1;41787 -1;45405 -1;46\
    059 -1;46202 -1;46516 -1;46731 -1;46980 -1;42647 -1;43240 -1;46755 -1;47011 -1;47417 -1;47\
    473 -1;47532 -1;47587 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15013 B17088.80;27185 B17088.129;30190 B17088.83;34022 B17088.114;36362 B17088.84;39088 B17088\
    .130;41421 B17088.162;42019 B17088.116;42706 B17088.88;34269 B17088.131;36560 B17088.91;42025 \
    B17088.118;42729 B17088.92;45537 B17088.132;45998 B17088.95;46593 B17088.120;46817 B17088.96;3\
    9432 B17088.133;41787 B17088.99;45405 B17088.122;46059 B17088.100;46202 B17088.134;46516 B1708\
    8.164;46731 B17088.124;46980 B17088.104;42647 B17088.135;43240 B17088.107;46755 B17088.126;470\
    11 B17088.108;47417 B17088.136;47473 B17088.111;47532 B17088.128;47587 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15009 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-146359) 16777216, degreeTerms% "15009 1;15\
    012 -1;31019 -1;33747 -1;34252 -1;36534 -1;39088 -1;41421 -1;42019 -1;42706 -1;44179 -1;45\
    268 -1;45530 -1;45987 -1;45537 -1;45998 -1;46593 -1;46817 -1;40006 -1;42279 -1;42623 -1;43\
    212 -1;46202 -1;46516 -1;46731 -1;46980 -1;46630 -1;47340 -1;47387 -1;47460 -1;47417 -1;47\
    473 -1;47532 -1;47587 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15012 B17088.80;31019 B17088.137;33747 B17088.85;34252 B17088.115;36534 B17088.86;39088 B\
      17088.130;41421 B17088.162;42019 B17088.116;42706 B17088.88;44179 B17088.138;45268 B1708\
      8.163;45530 B17088.119;45987 B17088.94;45537 B17088.132;45998 B17088.95;46593 B17088.120\
      \x3b46817 B17088.96;40006 B17088.139;42279 B17088.166;42623 B17088.123;43212 B17088.102;\
      46202 B17088.134;46516 B17088.164;46731 B17088.124;46980 B17088.104;46630 B17088.140;473\
      40 B17088.165;47387 B17088.127;47460 B17088.110;47417 B17088.136;47473 B17088.111;47532 \
      B17088.128;47587 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15009 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-842221) 67108864, degreeTerms% "15009 1;15\
    011 -1;31045 -1;33789 -1;39098 -1;41429 -1;34269 -1;36560 -1;42025 -1;42729 -1;44179 -1;45\
    268 -1;45530 -1;45987 -1;45537 -1;45998 -1;46593 -1;46817 -1;40037 -1;42306 -1;46223 -1;46\
    546 -1;42647 -1;43240 -1;46755 -1;47011 -1;46630 -1;47340 -1;47387 -1;47460 -1;47417 -1;47\
    473 -1;47532 -1;47587 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15011 B17088.80;31045 B17088.141;33789 B17088.89;39098 B17088.117;41429 B17088.149;34269 \
      B17088.131;36560 B17088.91;42025 B17088.118;42729 B17088.92;44179 B17088.138;45268 B1708\
      8.163;45530 B17088.119;45987 B17088.94;45537 B17088.132;45998 B17088.95;46593 B17088.120\
      \x3b46817 B17088.96;40037 B17088.142;42306 B17088.147;46223 B17088.157;46546 B17088.150;\
      42647 B17088.135;43240 B17088.107;46755 B17088.126;47011 B17088.108;46630 B17088.140;473\
      40 B17088.165;47387 B17088.127;47460 B17088.110;47417 B17088.136;47473 B17088.111;47532 \
      B17088.128;47587 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15009 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-499973) 33554432, degreeTerms% "15009 1;15\
    010 -1;36855 -1;37470 -1;39425 -1;41766 -1;39432 -1;41787 -1;45405 -1;46059 -1;40006 -1;42\
    279 -1;42623 -1;43212 -1;46202 -1;46516 -1;46731 -1;46980 -1;40037 -1;42306 -1;46223 -1;46\
    546 -1;42647 -1;43240 -1;46755 -1;47011 -1;46630 -1;47340 -1;47387 -1;47460 -1;47417 -1;47\
    473 -1;47532 -1;47587 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15010 B17088.80;36855 B17088.143;37470 B17088.97;39425 B17088.121;41766 B17088.98;39432 B17088\
    .133;41787 B17088.99;45405 B17088.122;46059 B17088.100;40006 B17088.139;42279 B17088.166;4262\
    3 B17088.123;43212 B17088.102;46202 B17088.134;46516 B17088.164;46731 B17088.124;46980 B17088.\
    104;40037 B17088.142;42306 B17088.147;46223 B17088.157;46546 B17088.150;42647 B17088.135;4324\
    0 B17088.107;46755 B17088.126;47011 B17088.108;46630 B17088.140;47340 B17088.165;47387 B17088.\
    127;47460 B17088.110;47417 B17088.136;47473 B17088.111;47532 B17088.128;47587 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17248


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15016 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-918359) 67108864, degreeTerms% "15016 1;15020 -\
    1;26404 -1;30191 -2;36363 -1;33776 -2;36545 -2;41431 -2;42730 -2;45276 -1;46001 -2;46818 -1;37\
    440 -1;41742 -2;46062 -1;42283 -2;43214 -2;46531 -2;46997 -2;47336 -1;47462 -2;47588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15020 B17088.80;26404 B17088.81;30191 B17088.82;30191 B17088.83;36363 B17088.84;33776 B17088.8\
    5;36545 B17088.86;41431 B17088.162;42730 B17088.88;33776 B17088.89;41431 B17088.149;36545 B170\
    88.91;42730 B17088.92;45276 B17088.163;46001 B17088.94;46001 B17088.95;46818 B17088.96;37440 B\
    17088.97;41742 B17088.98;41742 B17088.99;46062 B17088.100;42283 B17088.166;43214 B17088.102;46\
    531 B17088.164;46997 B17088.104;42283 B17088.147;46531 B17088.150;43214 B17088.107;46997 B1708\
    8.108;47336 B17088.154;47462 B17088.110;47462 B17088.145;47588 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15016 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-710259) 67108864, degreeTerms% "15016 1;15019 -\
    1;27186 -1;30191 -1;34023 -1;36363 -1;34280 -1;36545 -1;42026 -2;42730 -2;39117 -1;41431 -1;45\
    540 -1;46001 -1;46594 -1;46818 -1;39400 -1;41742 -1;45396 -1;46062 -1;42650 -1;43214 -1;46744 \
    -2;46997 -2;46240 -1;46531 -1;47401 -1;47462 -1;47533 -1;47588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15019 B17088.146;27186 B17088.113;30191 B17088.82;34023 B17088.114;36363 B17088.84;34280 \
      B17088.115;36545 B17088.86;42026 B17088.116;42730 B17088.88;39117 B17088.117;41431 B1708\
      8.149;42026 B17088.118;42730 B17088.92;45540 B17088.119;46001 B17088.94;46594 B17088.120\
      \x3b46818 B17088.96;39400 B17088.121;41742 B17088.98;45396 B17088.122;46062 B17088.100;4\
      2650 B17088.123;43214 B17088.102;46744 B17088.124;46997 B17088.104;46240 B17088.125;4653\
      1 B17088.150;46744 B17088.126;46997 B17088.108;47401 B17088.127;47462 B17088.110;47533 B\
      17088.128;47588 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15016 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-710259) 67108864, degreeTerms% "15016 1;15019 -\
    1;27186 -1;30191 -1;34023 -1;36363 -1;39117 -1;41431 -1;42026 -2;42730 -2;34280 -1;36545 -1;45\
    540 -1;46001 -1;46594 -1;46818 -1;39400 -1;41742 -1;45396 -1;46062 -1;46240 -1;46531 -1;46744 \
    -2;46997 -2;42650 -1;43214 -1;47401 -1;47462 -1;47533 -1;47588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15019 B17088.146;27186 B17088.113;30191 B17088.82;34023 B17088.114;36363 B17088.84;34280 \
      B17088.115;36545 B17088.86;42026 B17088.116;42730 B17088.88;39117 B17088.117;41431 B1708\
      8.149;42026 B17088.118;42730 B17088.92;45540 B17088.119;46001 B17088.94;46594 B17088.120\
      \x3b46818 B17088.96;39400 B17088.121;41742 B17088.98;45396 B17088.122;46062 B17088.100;4\
      2650 B17088.123;43214 B17088.102;46744 B17088.124;46997 B17088.104;46240 B17088.125;4653\
      1 B17088.150;46744 B17088.126;46997 B17088.108;47401 B17088.127;47462 B17088.110;47533 B\
      17088.128;47588 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15016 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-50837) 4194304, degreeTerms% "15016 1;1501\
    8 -1;31074 -1;33776 -1;34280 -1;36545 -1;39117 -1;41431 -1;42026 -1;42730 -1;44222 -1;4527\
    6 -1;45540 -2;46001 -2;46594 -1;46818 -1;40050 -1;42283 -1;42650 -1;43214 -1;46240 -1;4653\
    1 -1;46744 -1;46997 -1;46600 -1;47336 -1;47401 -2;47462 -2;47533 -1;47588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15018 B17088.146;31074 B17088.137;33776 B17088.85;34280 B17088.115;36545 B17088.86;39117 \
      B17088.130;41431 B17088.162;42026 B17088.116;42730 B17088.88;44222 B17088.138;45276 B170\
      88.163;45540 B17088.119;46001 B17088.94;45540 B17088.132;46001 B17088.95;46594 B17088.12\
      0;46818 B17088.96;40050 B17088.139;42283 B17088.166;42650 B17088.123;43214 B17088.102;46\
      240 B17088.134;46531 B17088.164;46744 B17088.124;46997 B17088.104;46600 B17088.140;4733\
      6 B17088.154;47401 B17088.127;47462 B17088.110;47401 B17088.136;47462 B17088.145;47533 B\
      17088.128;47588 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15016 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-50837) 4194304, degreeTerms% "15016 1;1501\
    8 -1;31074 -1;33776 -1;39117 -1;41431 -1;34280 -1;36545 -1;42026 -1;42730 -1;44222 -1;4527\
    6 -1;45540 -2;46001 -2;46594 -1;46818 -1;40050 -1;42283 -1;46240 -1;46531 -1;42650 -1;4321\
    4 -1;46744 -1;46997 -1;46600 -1;47336 -1;47401 -2;47462 -2;47533 -1;47588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15018 B17088.146;31074 B17088.137;33776 B17088.85;34280 B17088.115;36545 B17088.86;39117 \
      B17088.130;41431 B17088.162;42026 B17088.116;42730 B17088.88;44222 B17088.138;45276 B170\
      88.163;45540 B17088.119;46001 B17088.94;45540 B17088.132;46001 B17088.95;46594 B17088.12\
      0;46818 B17088.96;40050 B17088.139;42283 B17088.166;42650 B17088.123;43214 B17088.102;46\
      240 B17088.134;46531 B17088.164;46744 B17088.124;46997 B17088.104;46600 B17088.140;4733\
      6 B17088.154;47401 B17088.127;47462 B17088.110;47401 B17088.136;47462 B17088.145;47533 B\
      17088.128;47588 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15016 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-651085) 67108864, degreeTerms% "15016 1;15017 -\
    1;36817 -1;37440 -1;39400 -2;41742 -2;45396 -1;46062 -1;40050 -2;42283 -2;42650 -2;43214 -2;46\
    240 -2;46531 -2;46744 -2;46997 -2;46600 -1;47336 -1;47401 -2;47462 -2;47533 -1;47588 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15017 B17088.80;36817 B17088.143;37440 B17088.97;39400 B17088.121;41742 B17088.98;39400 B17088\
    .133;41742 B17088.99;45396 B17088.122;46062 B17088.100;40050 B17088.139;42283 B17088.166;4265\
    0 B17088.123;43214 B17088.102;46240 B17088.134;46531 B17088.164;46744 B17088.124;46997 B17088.\
    104;40050 B17088.142;42283 B17088.147;46240 B17088.125;46531 B17088.150;42650 B17088.135;4321\
    4 B17088.107;46744 B17088.126;46997 B17088.108;46600 B17088.140;47336 B17088.154;47401 B17088.\
    127;47462 B17088.110;47401 B17088.136;47462 B17088.145;47533 B17088.128;47588 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15021 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-251101) 33554432, degreeTerms% "15021 1;15025 -\
    1;26406 -1;30193 -2;36365 -1;33782 -2;36547 -2;41434 -2;42731 -2;45281 -1;46002 -2;46819 -1;37\
    446 -1;41748 -2;46064 -1;42294 -2;43218 -2;46537 -2;46999 -2;47345 -1;47465 -2;47590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15025 B17088.80;26406 B17088.81;30193 B17088.82;30193 B17088.83;36365 B17088.84;33782 B17088.8\
    5;36547 B17088.86;41434 B17088.162;42731 B17088.88;33782 B17088.89;41434 B17088.149;36547 B170\
    88.91;42731 B17088.92;45281 B17088.163;46002 B17088.94;46002 B17088.95;46819 B17088.96;37446 B\
    17088.97;41748 B17088.98;41748 B17088.99;46064 B17088.100;42294 B17088.166;43218 B17088.102;46\
    537 B17088.164;46999 B17088.104;42294 B17088.147;46537 B17088.150;43218 B17088.107;46999 B1708\
    8.108;47345 B17088.154;47465 B17088.110;47465 B17088.145;47590 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15021 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-43643) 8388608, degreeTerms% "15021 1;1502\
    4 -1;27137 -1;30193 -1;33981 -1;36365 -1;34217 -1;36547 -1;41986 -2;42731 -2;39065 -1;4143\
    4 -1;45477 -1;46002 -1;46580 -1;46819 -1;39373 -1;41748 -1;45352 -1;46064 -1;42594 -1;4321\
    8 -1;46681 -2;46999 -2;46242 -1;46537 -1;47403 -1;47465 -1;47535 -1;47590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15024 B17088.146;27137 B17088.113;30193 B17088.82;33981 B17088.114;36365 B17088.84;34217 \
      B17088.115;36547 B17088.86;41986 B17088.167;42731 B17088.88;39065 B17088.117;41434 B1708\
      8.149;41986 B17088.155;42731 B17088.92;45477 B17088.119;46002 B17088.94;46580 B17088.171\
      \x3b46819 B17088.96;39373 B17088.121;41748 B17088.98;45352 B17088.122;46064 B17088.100;4\
      2594 B17088.123;43218 B17088.102;46681 B17088.124;46999 B17088.104;46242 B17088.125;4653\
      7 B17088.150;46681 B17088.126;46999 B17088.108;47403 B17088.127;47465 B17088.110;47535 B\
      17088.128;47590 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15021 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-43643) 8388608, degreeTerms% "15021 1;1502\
    4 -1;27137 -1;30193 -1;33981 -1;36365 -1;39065 -1;41434 -1;41986 -2;42731 -2;34217 -1;3654\
    7 -1;45477 -1;46002 -1;46580 -1;46819 -1;39373 -1;41748 -1;45352 -1;46064 -1;46242 -1;4653\
    7 -1;46681 -2;46999 -2;42594 -1;43218 -1;47403 -1;47465 -1;47535 -1;47590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15024 B17088.146;27137 B17088.113;30193 B17088.82;33981 B17088.114;36365 B17088.84;34217 \
      B17088.115;36547 B17088.86;41986 B17088.167;42731 B17088.88;39065 B17088.117;41434 B1708\
      8.149;41986 B17088.155;42731 B17088.92;45477 B17088.119;46002 B17088.94;46580 B17088.171\
      \x3b46819 B17088.96;39373 B17088.121;41748 B17088.98;45352 B17088.122;46064 B17088.100;4\
      2594 B17088.123;43218 B17088.102;46681 B17088.124;46999 B17088.104;46242 B17088.125;4653\
      7 B17088.150;46681 B17088.126;46999 B17088.108;47403 B17088.127;47465 B17088.110;47535 B\
      17088.128;47590 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15021 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-451005) 33554432, degreeTerms% "15021 1;15023 -\
    1;31076 -1;33782 -1;34217 -1;36547 -1;39065 -1;41434 -1;41986 -1;42731 -1;44223 -1;45281 -1;45\
    477 -2;46002 -2;46580 -1;46819 -1;40057 -1;42294 -1;42594 -1;43218 -1;46242 -1;46537 -1;46681 \
    -1;46999 -1;46608 -1;47345 -1;47403 -2;47465 -2;47535 -1;47590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15023 B17088.146;31076 B17088.137;33782 B17088.85;34217 B17088.115;36547 B17088.86;39065 \
      B17088.130;41434 B17088.162;41986 B17088.167;42731 B17088.88;44223 B17088.138;45281 B170\
      88.163;45477 B17088.119;46002 B17088.94;45477 B17088.132;46002 B17088.95;46580 B17088.17\
      1;46819 B17088.96;40057 B17088.139;42294 B17088.166;42594 B17088.123;43218 B17088.102;46\
      242 B17088.134;46537 B17088.164;46681 B17088.124;46999 B17088.104;46608 B17088.140;4734\
      5 B17088.154;47403 B17088.127;47465 B17088.110;47403 B17088.136;47465 B17088.145;47535 B\
      17088.128;47590 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15021 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-451005) 33554432, degreeTerms% "15021 1;15023 \
    -1;31076 -1;33782 -1;39065 -1;41434 -1;34217 -1;36547 -1;41986 -1;42731 -1;44223 -1;45281 -1;4\
    5477 -2;46002 -2;46580 -1;46819 -1;40057 -1;42294 -1;46242 -1;46537 -1;42594 -1;43218 -1;4668\
    1 -1;46999 -1;46608 -1;47345 -1;47403 -2;47465 -2;47535 -1;47590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15023 B17088.146;31076 B17088.137;33782 B17088.85;34217 B17088.115;36547 B17088.86;39065 \
      B17088.130;41434 B17088.162;41986 B17088.167;42731 B17088.88;44223 B17088.138;45281 B170\
      88.163;45477 B17088.119;46002 B17088.94;45477 B17088.132;46002 B17088.95;46580 B17088.17\
      1;46819 B17088.96;40057 B17088.139;42294 B17088.166;42594 B17088.123;43218 B17088.102;46\
      242 B17088.134;46537 B17088.164;46681 B17088.124;46999 B17088.104;46608 B17088.140;4734\
      5 B17088.154;47403 B17088.127;47465 B17088.110;47403 B17088.136;47465 B17088.145;47535 B\
      17088.128;47590 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15021 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-287017) 33554432, degreeTerms% "15021 1;15022 \
    -1;36822 -1;37446 -1;39373 -2;41748 -2;45352 -1;46064 -1;40057 -2;42294 -2;42594 -2;43218 -2;4\
    6242 -2;46537 -2;46681 -2;46999 -2;46608 -1;47345 -1;47403 -2;47465 -2;47535 -1;47590 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15022 B17088.80;36822 B17088.143;37446 B17088.97;39373 B17088.121;41748 B17088.98;39373 B17088\
    .133;41748 B17088.99;45352 B17088.122;46064 B17088.100;40057 B17088.139;42294 B17088.166;4259\
    4 B17088.123;43218 B17088.102;46242 B17088.134;46537 B17088.164;46681 B17088.124;46999 B17088.\
    104;40057 B17088.142;42294 B17088.147;46242 B17088.125;46537 B17088.150;42594 B17088.135;4321\
    8 B17088.107;46681 B17088.126;46999 B17088.108;46608 B17088.140;47345 B17088.154;47403 B17088.\
    127;47465 B17088.110;47403 B17088.136;47465 B17088.145;47535 B17088.128;47590 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15026 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-512055) 33554432, degreeTerms% "15026 1;15\
    032 -1;26407 -1;30194 -1;30197 -1;36366 -1;33784 -1;36549 -1;41439 -1;42733 -1;33779 -1;41\
    433 -1;36550 -1;42735 -1;45279 -1;46003 -1;46005 -1;46821 -1;37447 -1;41749 -1;41753 -1;46\
    067 -1;42295 -1;43219 -1;46539 -1;47001 -1;42288 -1;46534 -1;43220 -1;47002 -1;47343 -1;47\
    467 -1;47471 -1;47591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15032 B17088.80;26407 B17088.81;30194 B17088.82;30197 B17088.83;36366 B17088.84;33784 B17088.8\
    5;36549 B17088.86;41439 B17088.162;42733 B17088.88;33779 B17088.89;41433 B17088.149;36550 B170\
    88.91;42735 B17088.92;45279 B17088.172;46003 B17088.94;46005 B17088.95;46821 B17088.96;37447 B\
    17088.97;41749 B17088.98;41753 B17088.99;46067 B17088.100;42295 B17088.166;43219 B17088.102;46\
    539 B17088.164;47001 B17088.104;42288 B17088.147;46534 B17088.150;43220 B17088.107;47002 B1708\
    8.108;47343 B17088.173;47467 B17088.110;47471 B17088.145;47591 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15026 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1514753) 67108864, degreeTerms% "15026 1;1\
    5031 -1;27147 -1;30194 -1;34003 -1;36366 -1;34238 -1;36549 -1;41998 -1;42733 -1;39042 -1;4\
    1433 -1;42017 -1;42735 -1;45489 -1;46003 -1;46590 -1;46821 -1;39383 -1;41749 -1;45384 -1;4\
    6067 -1;42615 -1;43219 -1;46717 -1;47001 -1;46207 -1;46534 -1;46746 -1;47002 -1;47404 -1;4\
    7467 -1;47536 -1;47591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15031 B17088.80;27147 B17088.113;30194 B17088.82;34003 B17088.114;36366 B17088.84;34238 B17088\
    .115;36549 B17088.86;41998 B17088.167;42733 B17088.88;39042 B17088.117;41433 B17088.149;42017 \
    B17088.155;42735 B17088.92;45489 B17088.119;46003 B17088.94;46590 B17088.168;46821 B17088.96;3\
    9383 B17088.121;41749 B17088.98;45384 B17088.122;46067 B17088.100;42615 B17088.123;43219 B1708\
    8.102;46717 B17088.124;47001 B17088.104;46207 B17088.157;46534 B17088.150;46746 B17088.126;470\
    02 B17088.108;47404 B17088.127;47467 B17088.110;47536 B17088.128;47591 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15026 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1334407) 67108864, degreeTerms% "15026 1;1\
    5030 -1;27187 -1;30197 -1;34003 -1;36366 -1;39118 -1;41439 -1;41998 -1;42733 -1;34262 -1;3\
    6550 -1;42017 -1;42735 -1;45541 -1;46005 -1;46590 -1;46821 -1;39406 -1;41753 -1;45384 -1;4\
    6067 -1;46244 -1;46539 -1;46717 -1;47001 -1;42632 -1;43220 -1;46746 -1;47002 -1;47408 -1;4\
    7471 -1;47536 -1;47591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15030 B17088.80;27187 B17088.129;30197 B17088.83;34003 B17088.114;36366 B17088.84;39118 B17088\
    .130;41439 B17088.162;41998 B17088.167;42733 B17088.88;34262 B17088.131;36550 B17088.91;42017 \
    B17088.155;42735 B17088.92;45541 B17088.132;46005 B17088.95;46590 B17088.168;46821 B17088.96;3\
    9406 B17088.133;41753 B17088.99;45384 B17088.122;46067 B17088.100;46244 B17088.134;46539 B1708\
    8.164;46717 B17088.124;47001 B17088.104;42632 B17088.135;43220 B17088.107;46746 B17088.126;470\
    02 B17088.108;47408 B17088.136;47471 B17088.145;47536 B17088.128;47591 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15026 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-976163) 67108864, degreeTerms% "15026 1;15\
    029 -1;31078 -1;33784 -1;34238 -1;36549 -1;39118 -1;41439 -1;41998 -1;42733 -1;44204 -1;45\
    279 -1;45489 -1;46003 -1;45541 -1;46005 -1;46590 -1;46821 -1;40058 -1;42295 -1;42615 -1;43\
    219 -1;46244 -1;46539 -1;46717 -1;47001 -1;46605 -1;47343 -1;47404 -1;47467 -1;47408 -1;47\
    471 -1;47536 -1;47591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15029 B17088.80;31078 B17088.137;33784 B17088.85;34238 B17088.115;36549 B17088.86;39118 B\
      17088.130;41439 B17088.162;41998 B17088.167;42733 B17088.88;44204 B17088.152;45279 B1708\
      8.172;45489 B17088.119;46003 B17088.94;45541 B17088.132;46005 B17088.95;46590 B17088.168\
      \x3b46821 B17088.96;40058 B17088.139;42295 B17088.166;42615 B17088.123;43219 B17088.102;\
      46244 B17088.134;46539 B17088.164;46717 B17088.124;47001 B17088.104;46605 B17088.153;473\
      43 B17088.173;47404 B17088.127;47467 B17088.110;47408 B17088.136;47471 B17088.145;47536 \
      B17088.128;47591 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17264


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15026 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-849531) 33554432, degreeTerms% "15026 1;15028 -\
    1;31034 -1;33779 -1;39042 -1;41433 -1;34262 -1;36550 -1;42017 -1;42735 -1;44204 -1;45279 -1;45\
    489 -1;46003 -1;45541 -1;46005 -1;46590 -1;46821 -1;40020 -1;42288 -1;46207 -1;46534 -1;42632 \
    -1;43220 -1;46746 -1;47002 -1;46605 -1;47343 -1;47404 -1;47467 -1;47408 -1;47471 -1;47536 -1;4\
    7591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15028 B17088.80;31034 B17088.141;33779 B17088.89;39042 B17088.117;41433 B17088.149;34262 \
      B17088.131;36550 B17088.91;42017 B17088.155;42735 B17088.92;44204 B17088.152;45279 B1708\
      8.172;45489 B17088.119;46003 B17088.94;45541 B17088.132;46005 B17088.95;46590 B17088.168\
      \x3b46821 B17088.96;40020 B17088.142;42288 B17088.147;46207 B17088.157;46534 B17088.150;\
      42632 B17088.135;43220 B17088.107;46746 B17088.126;47002 B17088.108;46605 B17088.153;473\
      43 B17088.173;47404 B17088.127;47467 B17088.110;47408 B17088.136;47471 B17088.145;47536 \
      B17088.128;47591 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15026 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1169981) 67108864, degreeTerms% "15026 1;15\
    027 -1;36823 -1;37447 -1;39383 -1;41749 -1;39406 -1;41753 -1;45384 -1;46067 -1;40058 -1;42\
    295 -1;42615 -1;43219 -1;46244 -1;46539 -1;46717 -1;47001 -1;40020 -1;42288 -1;46207 -1;46\
    534 -1;42632 -1;43220 -1;46746 -1;47002 -1;46605 -1;47343 -1;47404 -1;47467 -1;47408 -1;47\
    471 -1;47536 -1;47591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15027 B17088.80;36823 B17088.143;37447 B17088.97;39383 B17088.121;41749 B17088.98;39406 B17088\
    .133;41753 B17088.99;45384 B17088.122;46067 B17088.100;40058 B17088.139;42295 B17088.166;4261\
    5 B17088.123;43219 B17088.102;46244 B17088.134;46539 B17088.164;46717 B17088.124;47001 B17088.\
    104;40020 B17088.142;42288 B17088.147;46207 B17088.157;46534 B17088.150;42632 B17088.135;4322\
    0 B17088.107;46746 B17088.126;47002 B17088.108;46605 B17088.153;47343 B17088.173;47404 B17088.\
    127;47467 B17088.110;47408 B17088.136;47471 B17088.145;47536 B17088.128;47591 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15033 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-750537) 33554432, degreeTerms% "15033 1;15039 -\
    1;26408 -1;30195 -1;30198 -1;36367 -1;33783 -1;36548 -1;41440 -1;42734 -1;33785 -1;41435 -1;36\
    552 -1;42737 -1;45282 -1;46004 -1;46006 -1;46822 -1;37444 -1;41747 -1;41751 -1;46065 -1;42291 \
    -1;43217 -1;46538 -1;47000 -1;42292 -1;46540 -1;43222 -1;47005 -1;47340 -1;47466 -1;47473 -1;4\
    7592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15039 B17088.80;26408 B17088.81;30195 B17088.82;30198 B17088.83;36367 B17088.84;33783 B17088.8\
    5;36548 B17088.86;41440 B17088.162;42734 B17088.88;33785 B17088.89;41435 B17088.149;36552 B170\
    88.91;42737 B17088.92;45282 B17088.163;46004 B17088.94;46006 B17088.95;46822 B17088.96;37444 B\
    17088.97;41747 B17088.98;41751 B17088.99;46065 B17088.100;42291 B17088.166;43217 B17088.102;46\
    538 B17088.164;47000 B17088.104;42292 B17088.147;46540 B17088.150;43222 B17088.107;47005 B1708\
    8.108;47340 B17088.154;47466 B17088.110;47473 B17088.145;47592 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15033 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-956901) 33554432, degreeTerms% "15033 1;15038 -\
    1;27156 -1;30195 -1;34011 -1;36367 -1;34228 -1;36548 -1;42005 -1;42734 -1;39075 -1;41435 -1;42\
    027 -1;42737 -1;45510 -1;46004 -1;46595 -1;46822 -1;39350 -1;41747 -1;45364 -1;46065 -1;42582 \
    -1;43217 -1;46706 -1;47000 -1;46229 -1;46540 -1;46750 -1;47005 -1;47392 -1;47466 -1;47537 -1;4\
    7592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15038 B17088.80;27156 B17088.113;30195 B17088.82;34011 B17088.114;36367 B17088.84;34228 B17088\
    .115;36548 B17088.86;42005 B17088.116;42734 B17088.88;39075 B17088.117;41435 B17088.149;42027 \
    B17088.118;42737 B17088.92;45510 B17088.119;46004 B17088.94;46595 B17088.120;46822 B17088.96;3\
    9350 B17088.121;41747 B17088.98;45364 B17088.122;46065 B17088.100;42582 B17088.123;43217 B1708\
    8.102;46706 B17088.124;47000 B17088.104;46229 B17088.157;46540 B17088.150;46750 B17088.126;470\
    05 B17088.108;47392 B17088.158;47466 B17088.110;47537 B17088.128;47592 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15033 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2647589) 67108864, degreeTerms% "15033 1;15\
    037 -1;27188 -1;30198 -1;34011 -1;36367 -1;39119 -1;41440 -1;42005 -1;42734 -1;34282 -1;36\
    552 -1;42027 -1;42737 -1;45542 -1;46006 -1;46595 -1;46822 -1;39401 -1;41751 -1;45364 -1;46\
    065 -1;46243 -1;46538 -1;46706 -1;47000 -1;42653 -1;43222 -1;46750 -1;47005 -1;47410 -1;47\
    473 -1;47537 -1;47592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15037 B17088.80;27188 B17088.129;30198 B17088.83;34011 B17088.114;36367 B17088.84;39119 B17088\
    .130;41440 B17088.162;42005 B17088.116;42734 B17088.88;34282 B17088.131;36552 B17088.91;42027 \
    B17088.118;42737 B17088.92;45542 B17088.132;46006 B17088.95;46595 B17088.120;46822 B17088.96;3\
    9401 B17088.133;41751 B17088.99;45364 B17088.122;46065 B17088.100;46243 B17088.134;46538 B1708\
    8.164;46706 B17088.124;47000 B17088.104;42653 B17088.135;43222 B17088.107;46750 B17088.126;470\
    05 B17088.108;47410 B17088.136;47473 B17088.145;47537 B17088.128;47592 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15033 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2031967) 67108864, degreeTerms% "15033 1;15\
    036 -1;31077 -1;33783 -1;34228 -1;36548 -1;39119 -1;41440 -1;42005 -1;42734 -1;44224 -1;45\
    282 -1;45510 -1;46004 -1;45542 -1;46006 -1;46595 -1;46822 -1;40051 -1;42291 -1;42582 -1;43\
    217 -1;46243 -1;46538 -1;46706 -1;47000 -1;46601 -1;47340 -1;47392 -1;47466 -1;47410 -1;47\
    473 -1;47537 -1;47592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15036 B17088.80;31077 B17088.137;33783 B17088.85;34228 B17088.115;36548 B17088.86;39119 B\
      17088.130;41440 B17088.162;42005 B17088.116;42734 B17088.88;44224 B17088.138;45282 B1708\
      8.163;45510 B17088.119;46004 B17088.94;45542 B17088.132;46006 B17088.95;46595 B17088.120\
      \x3b46822 B17088.96;40051 B17088.139;42291 B17088.166;42582 B17088.123;43217 B17088.102;\
      46243 B17088.134;46538 B17088.164;46706 B17088.124;47000 B17088.104;46601 B17088.140;473\
      40 B17088.154;47392 B17088.158;47466 B17088.110;47410 B17088.136;47473 B17088.145;47537 \
      B17088.128;47592 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15033 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2163015) 67108864, degreeTerms% "15033 1;15\
    035 -1;31079 -1;33785 -1;39075 -1;41435 -1;34282 -1;36552 -1;42027 -1;42737 -1;44224 -1;45\
    282 -1;45510 -1;46004 -1;45542 -1;46006 -1;46595 -1;46822 -1;40052 -1;42292 -1;46229 -1;46\
    540 -1;42653 -1;43222 -1;46750 -1;47005 -1;46601 -1;47340 -1;47392 -1;47466 -1;47410 -1;47\
    473 -1;47537 -1;47592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15035 B17088.80;31079 B17088.141;33785 B17088.89;39075 B17088.117;41435 B17088.149;34282 \
      B17088.131;36552 B17088.91;42027 B17088.118;42737 B17088.92;44224 B17088.138;45282 B1708\
      8.163;45510 B17088.119;46004 B17088.94;45542 B17088.132;46006 B17088.95;46595 B17088.120\
      \x3b46822 B17088.96;40052 B17088.142;42292 B17088.147;46229 B17088.157;46540 B17088.150;\
      42653 B17088.135;43222 B17088.107;46750 B17088.126;47005 B17088.108;46601 B17088.140;473\
      40 B17088.154;47392 B17088.158;47466 B17088.110;47410 B17088.136;47473 B17088.145;47537 \
      B17088.128;47592 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15033 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-815789) 33554432, degreeTerms% "15033 1;15034 -\
    1;36818 -1;37444 -1;39350 -1;41747 -1;39401 -1;41751 -1;45364 -1;46065 -1;40051 -1;42291 -1;42\
    582 -1;43217 -1;46243 -1;46538 -1;46706 -1;47000 -1;40052 -1;42292 -1;46229 -1;46540 -1;42653 \
    -1;43222 -1;46750 -1;47005 -1;46601 -1;47340 -1;47392 -1;47466 -1;47410 -1;47473 -1;47537 -1;4\
    7592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15034 B17088.80;36818 B17088.143;37444 B17088.97;39350 B17088.121;41747 B17088.98;39401 B17088\
    .133;41751 B17088.99;45364 B17088.122;46065 B17088.100;40051 B17088.139;42291 B17088.166;4258\
    2 B17088.123;43217 B17088.102;46243 B17088.134;46538 B17088.164;46706 B17088.124;47000 B17088.\
    104;40052 B17088.142;42292 B17088.147;46229 B17088.157;46540 B17088.150;42653 B17088.135;4322\
    2 B17088.107;46750 B17088.126;47005 B17088.108;46601 B17088.140;47340 B17088.154;47392 B17088.\
    158;47466 B17088.110;47410 B17088.136;47473 B17088.145;47537 B17088.128;47592 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15040 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-216341) 33554432, degreeTerms% "15040 1;15044 -\
    1;26409 -1;30199 -2;36369 -1;33780 -2;36551 -2;41437 -2;42739 -2;45278 -1;46007 -2;46824 -1;37\
    448 -1;41754 -2;46068 -1;42289 -2;43221 -2;46536 -2;47003 -2;47342 -1;47472 -2;47593 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15044 B17088.80;26409 B17088.81;30199 B17088.82;30199 B17088.83;36369 B17088.84;33780 B17088.8\
    5;36551 B17088.86;41437 B17088.162;42739 B17088.88;33780 B17088.89;41437 B17088.149;36551 B170\
    88.91;42739 B17088.92;45278 B17088.163;46007 B17088.94;46007 B17088.95;46824 B17088.96;37448 B\
    17088.97;41754 B17088.98;41754 B17088.99;46068 B17088.100;42289 B17088.166;43221 B17088.102;46\
    536 B17088.164;47003 B17088.104;42289 B17088.147;46536 B17088.150;43221 B17088.107;47003 B1708\
    8.108;47342 B17088.154;47472 B17088.110;47472 B17088.145;47593 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15040 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-42429) 8388608, degreeTerms% "15040 1;1504\
    3 -1;27189 -1;30199 -1;34024 -1;36369 -1;34268 -1;36551 -1;42029 -2;42739 -2;39099 -1;4143\
    7 -1;45543 -1;46007 -1;46597 -1;46824 -1;39407 -1;41754 -1;45399 -1;46068 -1;42645 -1;4322\
    1 -1;46748 -2;47003 -2;46219 -1;46536 -1;47409 -1;47472 -1;47538 -1;47593 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15043 B17088.146;27189 B17088.113;30199 B17088.82;34024 B17088.114;36369 B17088.84;34268 \
      B17088.115;36551 B17088.86;42029 B17088.116;42739 B17088.88;39099 B17088.117;41437 B1708\
      8.149;42029 B17088.118;42739 B17088.92;45543 B17088.119;46007 B17088.94;46597 B17088.120\
      \x3b46824 B17088.96;39407 B17088.121;41754 B17088.98;45399 B17088.122;46068 B17088.100;4\
      2645 B17088.123;43221 B17088.102;46748 B17088.124;47003 B17088.104;46219 B17088.157;4653\
      6 B17088.150;46748 B17088.126;47003 B17088.108;47409 B17088.127;47472 B17088.110;47538 B\
      17088.128;47593 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15040 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-42429) 8388608, degreeTerms% "15040 1;1504\
    3 -1;27189 -1;30199 -1;34024 -1;36369 -1;39099 -1;41437 -1;42029 -2;42739 -2;34268 -1;3655\
    1 -1;45543 -1;46007 -1;46597 -1;46824 -1;39407 -1;41754 -1;45399 -1;46068 -1;46219 -1;4653\
    6 -1;46748 -2;47003 -2;42645 -1;43221 -1;47409 -1;47472 -1;47538 -1;47593 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15043 B17088.146;27189 B17088.113;30199 B17088.82;34024 B17088.114;36369 B17088.84;34268 \
      B17088.115;36551 B17088.86;42029 B17088.116;42739 B17088.88;39099 B17088.117;41437 B1708\
      8.149;42029 B17088.118;42739 B17088.92;45543 B17088.119;46007 B17088.94;46597 B17088.120\
      \x3b46824 B17088.96;39407 B17088.121;41754 B17088.98;45399 B17088.122;46068 B17088.100;4\
      2645 B17088.123;43221 B17088.102;46748 B17088.124;47003 B17088.104;46219 B17088.157;4653\
      6 B17088.150;46748 B17088.126;47003 B17088.108;47409 B17088.127;47472 B17088.110;47538 B\
      17088.128;47593 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15040 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-357547) 33554432, degreeTerms% "15040 1;15042 \
    -1;31044 -1;33780 -1;34268 -1;36551 -1;39099 -1;41437 -1;42029 -1;42739 -1;44183 -1;45278 -1;4\
    5543 -2;46007 -2;46597 -1;46824 -1;40031 -1;42289 -1;42645 -1;43221 -1;46219 -1;46536 -1;4674\
    8 -1;47003 -1;46603 -1;47342 -1;47409 -2;47472 -2;47538 -1;47593 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15042 B17088.146;31044 B17088.137;33780 B17088.85;34268 B17088.115;36551 B17088.86;39099 \
      B17088.130;41437 B17088.162;42029 B17088.116;42739 B17088.88;44183 B17088.138;45278 B170\
      88.163;45543 B17088.119;46007 B17088.94;45543 B17088.132;46007 B17088.95;46597 B17088.12\
      0;46824 B17088.96;40031 B17088.139;42289 B17088.166;42645 B17088.123;43221 B17088.102;46\
      219 B17088.159;46536 B17088.164;46748 B17088.124;47003 B17088.104;46603 B17088.140;4734\
      2 B17088.154;47409 B17088.127;47472 B17088.110;47409 B17088.136;47472 B17088.145;47538 B\
      17088.128;47593 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15040 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-357547) 33554432, degreeTerms% "15040 1;15042 \
    -1;31044 -1;33780 -1;39099 -1;41437 -1;34268 -1;36551 -1;42029 -1;42739 -1;44183 -1;45278 -1;4\
    5543 -2;46007 -2;46597 -1;46824 -1;40031 -1;42289 -1;46219 -1;46536 -1;42645 -1;43221 -1;4674\
    8 -1;47003 -1;46603 -1;47342 -1;47409 -2;47472 -2;47538 -1;47593 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15042 B17088.146;31044 B17088.137;33780 B17088.85;34268 B17088.115;36551 B17088.86;39099 \
      B17088.130;41437 B17088.162;42029 B17088.116;42739 B17088.88;44183 B17088.138;45278 B170\
      88.163;45543 B17088.119;46007 B17088.94;45543 B17088.132;46007 B17088.95;46597 B17088.12\
      0;46824 B17088.96;40031 B17088.139;42289 B17088.166;42645 B17088.123;43221 B17088.102;46\
      219 B17088.159;46536 B17088.164;46748 B17088.124;47003 B17088.104;46603 B17088.140;4734\
      2 B17088.154;47409 B17088.127;47472 B17088.110;47409 B17088.136;47472 B17088.145;47538 B\
      17088.128;47593 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15040 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-11747) 1048576, degreeTerms% "15040 1;1504\
    1 -1;36824 -1;37448 -1;39407 -2;41754 -2;45399 -1;46068 -1;40031 -2;42289 -2;42645 -2;4322\
    1 -2;46219 -2;46536 -2;46748 -2;47003 -2;46603 -1;47342 -1;47409 -2;47472 -2;47538 -1;4759\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15041 B17088.80;36824 B17088.143;37448 B17088.97;39407 B17088.121;41754 B17088.98;39407 B17088\
    .133;41754 B17088.99;45399 B17088.122;46068 B17088.100;40031 B17088.139;42289 B17088.166;4264\
    5 B17088.123;43221 B17088.102;46219 B17088.159;46536 B17088.164;46748 B17088.124;47003 B17088.\
    104;40031 B17088.142;42289 B17088.147;46219 B17088.157;46536 B17088.150;42645 B17088.135;4322\
    1 B17088.107;46748 B17088.126;47003 B17088.108;46603 B17088.140;47342 B17088.154;47409 B17088.\
    127;47472 B17088.110;47409 B17088.136;47472 B17088.145;47538 B17088.128;47593 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15045 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1368619) 67108864, degreeTerms% "15045 1;1\
    5049 -1;26415 -1;30208 -2;36370 -1;33821 -2;36563 -2;41441 -2;42740 -2;45283 -1;46009 -2;4\
    6825 -1;37488 -1;41805 -2;46070 -1;42328 -2;43248 -2;46549 -2;47014 -2;47346 -1;47480 -2;4\
    7594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15049 B17088.80;26415 B17088.81;30208 B17088.82;30208 B17088.83;36370 B17088.84;33821 B17088.8\
    5;36563 B17088.86;41441 B17088.87;42740 B17088.88;33821 B17088.89;41441 B17088.90;36563 B17088\
    .91;42740 B17088.92;45283 B17088.93;46009 B17088.94;46009 B17088.95;46825 B17088.96;37488 B170\
    88.97;41805 B17088.98;41805 B17088.99;46070 B17088.100;42328 B17088.101;43248 B17088.102;4654\
    9 B17088.103;47014 B17088.104;42328 B17088.105;46549 B17088.106;43248 B17088.107;47014 B17088.\
    108;47346 B17088.144;47480 B17088.110;47480 B17088.145;47594 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15045 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1462313) 67108864, degreeTerms% "15045 1;1\
    5048 -1;27130 -1;30208 -1;33975 -1;36370 -1;34208 -1;36563 -1;41975 -2;42740 -2;39057 -1;4\
    1441 -1;45470 -1;46009 -1;46574 -1;46825 -1;39370 -1;41805 -1;45347 -1;46070 -1;42587 -1;4\
    3248 -1;46675 -2;47014 -2;46240 -1;46549 -1;47401 -1;47480 -1;47539 -1;47594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15048 B17088.146;27130 B17088.113;30208 B17088.82;33975 B17088.114;36370 B17088.84;34208 B1708\
    8.115;36563 B17088.86;41975 B17088.167;42740 B17088.88;39057 B17088.117;41441 B17088.90;41975 \
    B17088.155;42740 B17088.92;45470 B17088.119;46009 B17088.94;46574 B17088.171;46825 B17088.96;3\
    9370 B17088.121;41805 B17088.98;45347 B17088.122;46070 B17088.100;42587 B17088.123;43248 B1708\
    8.102;46675 B17088.124;47014 B17088.104;46240 B17088.157;46549 B17088.106;46675 B17088.126;470\
    14 B17088.108;47401 B17088.158;47480 B17088.110;47539 B17088.128;47594 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17264
end
end
end

/- ENReplay.Batches.Degree.B0270 -/
section
/- ENReplay.Batches.Degree.B0270 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17280


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15045 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1462313) 67108864, degreeTerms% "15045 1;15048 \
    -1;27130 -1;30208 -1;33975 -1;36370 -1;39057 -1;41441 -1;41975 -2;42740 -2;34208 -1;36563 -1;4\
    5470 -1;46009 -1;46574 -1;46825 -1;39370 -1;41805 -1;45347 -1;46070 -1;46240 -1;46549 -1;4667\
    5 -2;47014 -2;42587 -1;43248 -1;47401 -1;47480 -1;47539 -1;47594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15048 B17280.0;27130 B17280.1;30208 B17280.2;33975 B17280.3;36370 B17280.4;34208 B17280.5;3656\
    3 B17280.6;41975 B17280.7;42740 B17280.8;39057 B17280.9;41441 B17280.10;41975 B17280.11;42740 \
    B17280.12;45470 B17280.13;46009 B17280.14;46574 B17280.15;46825 B17280.16;39370 B17280.17;4180\
    5 B17280.18;45347 B17280.19;46070 B17280.20;42587 B17280.21;43248 B17280.22;46675 B17280.23;47\
    014 B17280.24;46240 B17280.25;46549 B17280.26;46675 B17280.27;47014 B17280.28;47401 B17280.29;\
    47480 B17280.30;47539 B17280.31;47594 B17280.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15045 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-259055) 16777216, degreeTerms% "15045 1;15047 -\
    1;31085 -1;33821 -1;34208 -1;36563 -1;39057 -1;41441 -1;41975 -1;42740 -1;44225 -1;45283 -1;45\
    470 -2;46009 -2;46574 -1;46825 -1;40092 -1;42328 -1;42587 -1;43248 -1;46240 -1;46549 -1;46675 \
    -1;47014 -1;46659 -1;47346 -1;47401 -2;47480 -2;47539 -1;47594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15047 B17280.0;31085 B17280.33;33821 B17280.34;34208 B17280.5;36563 B17280.6;39057 B17280\
      .35;41441 B17280.36;41975 B17280.7;42740 B17280.8;44225 B17280.37;45283 B17280.38;45470 \
      B17280.13;46009 B17280.14;45470 B17280.39;46009 B17280.40;46574 B17280.15;46825 B17280.1\
      6;40092 B17280.41;42328 B17280.42;42587 B17280.21;43248 B17280.22;46240 B17280.43;46549 \
      B17280.44;46675 B17280.23;47014 B17280.24;46659 B17280.45;47346 B17280.46;47401 B17280.2\
      9;47480 B17280.30;47401 B17280.47;47480 B17280.48;47539 B17280.31;47594 B17280.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15045 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-259055) 16777216, degreeTerms% "15045 1;15047 -\
    1;31085 -1;33821 -1;39057 -1;41441 -1;34208 -1;36563 -1;41975 -1;42740 -1;44225 -1;45283 -1;45\
    470 -2;46009 -2;46574 -1;46825 -1;40092 -1;42328 -1;46240 -1;46549 -1;42587 -1;43248 -1;46675 \
    -1;47014 -1;46659 -1;47346 -1;47401 -2;47480 -2;47539 -1;47594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15047 B17280.0;31085 B17280.33;33821 B17280.34;34208 B17280.5;36563 B17280.6;39057 B17280\
      .35;41441 B17280.36;41975 B17280.7;42740 B17280.8;44225 B17280.37;45283 B17280.38;45470 \
      B17280.13;46009 B17280.14;45470 B17280.39;46009 B17280.40;46574 B17280.15;46825 B17280.1\
      6;40092 B17280.41;42328 B17280.42;42587 B17280.21;43248 B17280.22;46240 B17280.43;46549 \
      B17280.44;46675 B17280.23;47014 B17280.24;46659 B17280.45;47346 B17280.46;47401 B17280.2\
      9;47480 B17280.30;47401 B17280.47;47480 B17280.48;47539 B17280.31;47594 B17280.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15045 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-162333) 8388608, degreeTerms% "15045 1;1504\
    6 -1;36856 -1;37488 -1;39370 -2;41805 -2;45347 -1;46070 -1;40092 -2;42328 -2;42587 -2;4324\
    8 -2;46240 -2;46549 -2;46675 -2;47014 -2;46659 -1;47346 -1;47401 -2;47480 -2;47539 -1;4759\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15046 B17280.49;36856 B17280.50;37488 B17280.51;39370 B17280.17;41805 B17280.18;39370 B17280.5\
    2;41805 B17280.53;45347 B17280.19;46070 B17280.20;40092 B17280.41;42328 B17280.42;42587 B17280\
    .21;43248 B17280.22;46240 B17280.43;46549 B17280.44;46675 B17280.23;47014 B17280.24;40092 B172\
    80.54;42328 B17280.55;46240 B17280.25;46549 B17280.26;42587 B17280.56;43248 B17280.57;46675 B1\
    7280.27;47014 B17280.28;46659 B17280.45;47346 B17280.46;47401 B17280.29;47480 B17280.30;47401 \
    B17280.47;47480 B17280.48;47539 B17280.31;47594 B17280.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15050 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-671993) 67108864, degreeTerms% "15050 1;15056 -\
    1;26416 -1;30209 -1;30212 -1;36371 -1;33823 -1;36565 -1;41445 -1;42742 -1;33806 -1;41442 -1;36\
    566 -1;42744 -1;45284 -1;46010 -1;46012 -1;46827 -1;37489 -1;41806 -1;41810 -1;46072 -1;42329 \
    -1;43250 -1;46551 -1;47017 -1;42316 -1;46552 -1;43251 -1;47018 -1;47348 -1;47482 -1;47486 -1;4\
    7595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15056 B17280.49;26416 B17280.58;30209 B17280.2;30212 B17280.59;36371 B17280.4;33823 B17280.34;\
    36565 B17280.6;41445 B17280.36;42742 B17280.8;33806 B17280.60;41442 B17280.10;36566 B17280.61;\
    42744 B17280.12;45284 B17280.38;46010 B17280.14;46012 B17280.40;46827 B17280.16;37489 B17280.5\
    1;41806 B17280.18;41810 B17280.53;46072 B17280.20;42329 B17280.42;43250 B17280.22;46551 B17280\
    .44;47017 B17280.24;42316 B17280.55;46552 B17280.26;43251 B17280.57;47018 B17280.28;47348 B172\
    80.46;47482 B17280.30;47486 B17280.48;47595 B17280.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15050 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-196689) 16777216, degreeTerms% "15050 1;15055 -\
    1;27131 -1;30209 -1;33977 -1;36371 -1;34210 -1;36565 -1;41977 -1;42742 -1;39034 -1;41442 -1;41\
    981 -1;42744 -1;45471 -1;46010 -1;46576 -1;46827 -1;39371 -1;41806 -1;45350 -1;46072 -1;42589 \
    -1;43250 -1;46678 -1;47017 -1;46205 -1;46552 -1;46683 -1;47018 -1;47402 -1;47482 -1;47540 -1;4\
    7595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15055 B17280.49;27131 B17280.1;30209 B17280.2;33977 B17280.3;36371 B17280.4;34210 B17280.5;365\
    65 B17280.6;41977 B17280.7;42742 B17280.8;39034 B17280.9;41442 B17280.10;41981 B17280.11;4274\
    4 B17280.12;45471 B17280.13;46010 B17280.14;46576 B17280.62;46827 B17280.16;39371 B17280.17;41\
    806 B17280.18;45350 B17280.19;46072 B17280.20;42589 B17280.21;43250 B17280.22;46678 B17280.23;\
    47017 B17280.24;46205 B17280.25;46552 B17280.26;46683 B17280.27;47018 B17280.28;47402 B17280.2\
    9;47482 B17280.30;47540 B17280.31;47595 B17280.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15050 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-246905) 16777216, degreeTerms% "15050 1;15054 -\
    1;27138 -1;30212 -1;33977 -1;36371 -1;39066 -1;41445 -1;41977 -1;42742 -1;34213 -1;36566 -1;41\
    981 -1;42744 -1;45478 -1;46012 -1;46576 -1;46827 -1;39379 -1;41810 -1;45350 -1;46072 -1;46246 \
    -1;46551 -1;46678 -1;47017 -1;42591 -1;43251 -1;46683 -1;47018 -1;47406 -1;47486 -1;47540 -1;4\
    7595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15054 B17280.49;27138 B17280.63;30212 B17280.59;33977 B17280.3;36371 B17280.4;39066 B17280.35;\
    41445 B17280.36;41977 B17280.7;42742 B17280.8;34213 B17280.64;36566 B17280.61;41981 B17280.11;\
    42744 B17280.12;45478 B17280.39;46012 B17280.40;46576 B17280.62;46827 B17280.16;39379 B17280.5\
    2;41810 B17280.53;45350 B17280.19;46072 B17280.20;46246 B17280.43;46551 B17280.44;46678 B17280\
    .23;47017 B17280.24;42591 B17280.56;43251 B17280.57;46683 B17280.27;47018 B17280.28;47406 B172\
    80.47;47486 B17280.48;47540 B17280.31;47595 B17280.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15050 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-214173) 33554432, degreeTerms% "15050 1;15053 -\
    1;31087 -1;33823 -1;34210 -1;36565 -1;39066 -1;41445 -1;41977 -1;42742 -1;44205 -1;45284 -1;45\
    471 -1;46010 -1;45478 -1;46012 -1;46576 -1;46827 -1;40093 -1;42329 -1;42589 -1;43250 -1;46246 \
    -1;46551 -1;46678 -1;47017 -1;46650 -1;47348 -1;47402 -1;47482 -1;47406 -1;47486 -1;47540 -1;4\
    7595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15053 B17280.49;31087 B17280.33;33823 B17280.34;34210 B17280.5;36565 B17280.6;39066 B17280.35;\
    41445 B17280.36;41977 B17280.7;42742 B17280.8;44205 B17280.65;45284 B17280.38;45471 B17280.13;\
    46010 B17280.14;45478 B17280.39;46012 B17280.40;46576 B17280.62;46827 B17280.16;40093 B17280.4\
    1;42329 B17280.42;42589 B17280.21;43250 B17280.22;46246 B17280.43;46551 B17280.44;46678 B17280\
    .23;47017 B17280.24;46650 B17280.66;47348 B17280.46;47402 B17280.29;47482 B17280.30;47406 B172\
    80.47;47486 B17280.48;47540 B17280.31;47595 B17280.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15050 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-442797) 33554432, degreeTerms% "15050 1;15052 -\
    1;31036 -1;33806 -1;39034 -1;41442 -1;34213 -1;36566 -1;41981 -1;42744 -1;44205 -1;45284 -1;45\
    471 -1;46010 -1;45478 -1;46012 -1;46576 -1;46827 -1;40027 -1;42316 -1;46205 -1;46552 -1;42591 \
    -1;43251 -1;46683 -1;47018 -1;46650 -1;47348 -1;47402 -1;47482 -1;47406 -1;47486 -1;47540 -1;4\
    7595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15052 B17280.49;31036 B17280.67;33806 B17280.60;39034 B17280.9;41442 B17280.10;34213 B172\
      80.64;36566 B17280.61;41981 B17280.11;42744 B17280.12;44205 B17280.65;45284 B17280.38;45\
      471 B17280.13;46010 B17280.14;45478 B17280.39;46012 B17280.40;46576 B17280.62;46827 B172\
      80.16;40027 B17280.54;42316 B17280.55;46205 B17280.25;46552 B17280.26;42591 B17280.56;43\
      251 B17280.57;46683 B17280.27;47018 B17280.28;46650 B17280.66;47348 B17280.46;47402 B172\
      80.29;47482 B17280.30;47406 B17280.47;47486 B17280.48;47540 B17280.31;47595 B17280.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15050 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-556263) 33554432, degreeTerms% "15050 1;15051 -\
    1;36857 -1;37489 -1;39371 -1;41806 -1;39379 -1;41810 -1;45350 -1;46072 -1;40093 -1;42329 -1;42\
    589 -1;43250 -1;46246 -1;46551 -1;46678 -1;47017 -1;40027 -1;42316 -1;46205 -1;46552 -1;42591 \
    -1;43251 -1;46683 -1;47018 -1;46650 -1;47348 -1;47402 -1;47482 -1;47406 -1;47486 -1;47540 -1;4\
    7595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15051 B17280.49;36857 B17280.50;37489 B17280.51;39371 B17280.17;41806 B17280.18;39379 B17280.5\
    2;41810 B17280.53;45350 B17280.19;46072 B17280.20;40093 B17280.41;42329 B17280.42;42589 B17280\
    .21;43250 B17280.22;46246 B17280.43;46551 B17280.44;46678 B17280.23;47017 B17280.24;40027 B172\
    80.54;42316 B17280.55;46205 B17280.25;46552 B17280.26;42591 B17280.56;43251 B17280.57;46683 B1\
    7280.27;47018 B17280.28;46650 B17280.66;47348 B17280.46;47402 B17280.29;47482 B17280.30;47406 \
    B17280.47;47486 B17280.48;47540 B17280.31;47595 B17280.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15057 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1186359) 67108864, degreeTerms% "15057 1;1\
    5063 -1;26417 -1;30210 -1;30213 -1;36372 -1;33822 -1;36564 -1;41446 -1;42743 -1;33824 -1;4\
    1444 -1;36568 -1;42746 -1;45285 -1;46011 -1;46013 -1;46828 -1;37480 -1;41798 -1;41808 -1;4\
    6071 -1;42326 -1;43243 -1;46550 -1;47016 -1;42330 -1;46556 -1;43254 -1;47022 -1;47347 -1;4\
    7481 -1;47488 -1;47596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15063 B17280.49;26417 B17280.58;30210 B17280.2;30213 B17280.59;36372 B17280.4;33822 B17280.34;\
    36564 B17280.6;41446 B17280.36;42743 B17280.8;33824 B17280.60;41444 B17280.10;36568 B17280.61;\
    42746 B17280.12;45285 B17280.38;46011 B17280.14;46013 B17280.40;46828 B17280.16;37480 B17280.5\
    1;41798 B17280.18;41808 B17280.53;46071 B17280.20;42326 B17280.42;43243 B17280.22;46550 B17280\
    .44;47016 B17280.24;42330 B17280.55;46556 B17280.26;43254 B17280.57;47022 B17280.28;47347 B172\
    80.68;47481 B17280.30;47488 B17280.48;47596 B17280.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15057 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-673879) 33554432, degreeTerms% "15057 1;15\
    062 -1;27132 -1;30210 -1;33978 -1;36372 -1;34209 -1;36564 -1;41979 -1;42743 -1;39058 -1;41\
    444 -1;41983 -1;42746 -1;45473 -1;46011 -1;46578 -1;46828 -1;39347 -1;41798 -1;45348 -1;46\
    071 -1;42575 -1;43243 -1;46677 -1;47016 -1;46227 -1;46556 -1;46687 -1;47022 -1;47390 -1;47\
    481 -1;47541 -1;47596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15062 B17280.49;27132 B17280.1;30210 B17280.2;33978 B17280.3;36372 B17280.4;34209 B17280.5;365\
    64 B17280.6;41979 B17280.7;42743 B17280.8;39058 B17280.9;41444 B17280.10;41983 B17280.11;4274\
    6 B17280.12;45473 B17280.13;46011 B17280.14;46578 B17280.62;46828 B17280.16;39347 B17280.17;41\
    798 B17280.18;45348 B17280.19;46071 B17280.20;42575 B17280.21;43243 B17280.22;46677 B17280.23;\
    47016 B17280.24;46227 B17280.25;46556 B17280.26;46687 B17280.27;47022 B17280.28;47390 B17280.2\
    9;47481 B17280.30;47541 B17280.31;47596 B17280.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15057 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-281289) 16777216, degreeTerms% "15057 1;15\
    061 -1;27139 -1;30213 -1;33978 -1;36372 -1;39067 -1;41446 -1;41979 -1;42743 -1;34219 -1;36\
    568 -1;41983 -1;42746 -1;45479 -1;46013 -1;46578 -1;46828 -1;39374 -1;41808 -1;45348 -1;46\
    071 -1;46243 -1;46550 -1;46677 -1;47016 -1;42597 -1;43254 -1;46687 -1;47022 -1;47410 -1;47\
    488 -1;47541 -1;47596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15061 B17280.49;27139 B17280.63;30213 B17280.59;33978 B17280.3;36372 B17280.4;39067 B17280.35;\
    41446 B17280.36;41979 B17280.7;42743 B17280.8;34219 B17280.64;36568 B17280.61;41983 B17280.11;\
    42746 B17280.12;45479 B17280.39;46013 B17280.40;46578 B17280.62;46828 B17280.16;39374 B17280.5\
    2;41808 B17280.53;45348 B17280.19;46071 B17280.20;46243 B17280.43;46550 B17280.44;46677 B17280\
    .23;47016 B17280.24;42597 B17280.56;43254 B17280.57;46687 B17280.27;47022 B17280.28;47410 B172\
    80.47;47488 B17280.48;47541 B17280.31;47596 B17280.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15057 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-480969) 33554432, degreeTerms% "15057 1;15\
    060 -1;31086 -1;33822 -1;34209 -1;36564 -1;39067 -1;41446 -1;41979 -1;42743 -1;44226 -1;45\
    285 -1;45473 -1;46011 -1;45479 -1;46013 -1;46578 -1;46828 -1;40065 -1;42326 -1;42575 -1;43\
    243 -1;46243 -1;46550 -1;46677 -1;47016 -1;46621 -1;47347 -1;47390 -1;47481 -1;47410 -1;47\
    488 -1;47541 -1;47596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15060 B17280.49;31086 B17280.33;33822 B17280.34;34209 B17280.5;36564 B17280.6;39067 B17280.35;\
    41446 B17280.36;41979 B17280.7;42743 B17280.8;44226 B17280.37;45285 B17280.38;45473 B17280.13;\
    46011 B17280.14;45479 B17280.39;46013 B17280.40;46578 B17280.62;46828 B17280.16;40065 B17280.4\
    1;42326 B17280.42;42575 B17280.21;43243 B17280.22;46243 B17280.43;46550 B17280.44;46677 B17280\
    .23;47016 B17280.24;46621 B17280.45;47347 B17280.68;47390 B17280.29;47481 B17280.30;47410 B172\
    80.47;47488 B17280.48;47541 B17280.31;47596 B17280.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15057 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1463853) 67108864, degreeTerms% "15057 1;1\
    5059 -1;31088 -1;33824 -1;39058 -1;41444 -1;34219 -1;36568 -1;41983 -1;42746 -1;44226 -1;4\
    5285 -1;45473 -1;46011 -1;45479 -1;46013 -1;46578 -1;46828 -1;40072 -1;42330 -1;46227 -1;4\
    6556 -1;42597 -1;43254 -1;46687 -1;47022 -1;46621 -1;47347 -1;47390 -1;47481 -1;47410 -1;4\
    7488 -1;47541 -1;47596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15059 B17280.49;31088 B17280.67;33824 B17280.60;39058 B17280.9;41444 B17280.10;34219 B172\
      80.64;36568 B17280.61;41983 B17280.11;42746 B17280.12;44226 B17280.37;45285 B17280.38;45\
      473 B17280.13;46011 B17280.14;45479 B17280.39;46013 B17280.40;46578 B17280.62;46828 B172\
      80.16;40072 B17280.54;42330 B17280.55;46227 B17280.25;46556 B17280.26;42597 B17280.56;43\
      254 B17280.57;46687 B17280.27;47022 B17280.28;46621 B17280.45;47347 B17280.68;47390 B172\
      80.29;47481 B17280.30;47410 B17280.47;47488 B17280.48;47541 B17280.31;47596 B17280.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15057 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1172867) 67108864, degreeTerms% "15057 1;1\
    5058 -1;36832 -1;37480 -1;39347 -1;41798 -1;39374 -1;41808 -1;45348 -1;46071 -1;40065 -1;4\
    2326 -1;42575 -1;43243 -1;46243 -1;46550 -1;46677 -1;47016 -1;40072 -1;42330 -1;46227 -1;4\
    6556 -1;42597 -1;43254 -1;46687 -1;47022 -1;46621 -1;47347 -1;47390 -1;47481 -1;47410 -1;4\
    7488 -1;47541 -1;47596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15058 B17280.49;36832 B17280.50;37480 B17280.51;39347 B17280.17;41798 B17280.18;39374 B17280.5\
    2;41808 B17280.53;45348 B17280.19;46071 B17280.20;40065 B17280.41;42326 B17280.42;42575 B17280\
    .21;43243 B17280.22;46243 B17280.43;46550 B17280.44;46677 B17280.23;47016 B17280.24;40072 B172\
    80.54;42330 B17280.55;46227 B17280.25;46556 B17280.26;42597 B17280.56;43254 B17280.57;46687 B1\
    7280.27;47022 B17280.28;46621 B17280.45;47347 B17280.68;47390 B17280.29;47481 B17280.30;47410 \
    B17280.47;47488 B17280.48;47541 B17280.31;47596 B17280.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17296


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15064 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-771375) 67108864, degreeTerms% "15064 1;15068 -\
    1;26418 -1;30214 -2;36373 -1;33812 -2;36567 -2;41447 -2;42748 -2;45286 -1;46014 -2;46830 -1;37\
    490 -1;41811 -2;46073 -1;42323 -2;43253 -2;46554 -2;47020 -2;47351 -1;47487 -2;47597 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15068 B17280.49;26418 B17280.58;30214 B17280.2;30214 B17280.59;36373 B17280.4;33812 B17280.34;\
    36567 B17280.6;41447 B17280.36;42748 B17280.8;33812 B17280.60;41447 B17280.10;36567 B17280.61;\
    42748 B17280.12;45286 B17280.38;46014 B17280.14;46014 B17280.40;46830 B17280.16;37490 B17280.5\
    1;41811 B17280.18;41811 B17280.53;46073 B17280.20;42323 B17280.69;43253 B17280.22;46554 B17280\
    .44;47020 B17280.24;42323 B17280.70;46554 B17280.26;43253 B17280.57;47020 B17280.28;47351 B172\
    80.71;47487 B17280.30;47487 B17280.48;47597 B17280.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15064 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-96859) 8388608, degreeTerms% "15064 1;1506\
    7 -1;27140 -1;30214 -1;33982 -1;36373 -1;34214 -1;36567 -1;41987 -2;42748 -2;39061 -1;4144\
    7 -1;45480 -1;46014 -1;46581 -1;46830 -1;39380 -1;41811 -1;45355 -1;46073 -1;42593 -1;4325\
    3 -1;46685 -2;47020 -2;46217 -1;46554 -1;47407 -1;47487 -1;47542 -1;47597 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15067 B17280.0;27140 B17280.1;30214 B17280.2;33982 B17280.3;36373 B17280.4;34214 B17280.5;3656\
    7 B17280.6;41987 B17280.7;42748 B17280.8;39061 B17280.9;41447 B17280.10;41987 B17280.11;42748 \
    B17280.12;45480 B17280.13;46014 B17280.14;46581 B17280.15;46830 B17280.16;39380 B17280.17;4181\
    1 B17280.18;45355 B17280.19;46073 B17280.20;42593 B17280.21;43253 B17280.22;46685 B17280.23;47\
    020 B17280.24;46217 B17280.25;46554 B17280.26;46685 B17280.27;47020 B17280.28;47407 B17280.29;\
    47487 B17280.30;47542 B17280.31;47597 B17280.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15064 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-96859) 8388608, degreeTerms% "15064 1;1506\
    7 -1;27140 -1;30214 -1;33982 -1;36373 -1;39061 -1;41447 -1;41987 -2;42748 -2;34214 -1;3656\
    7 -1;45480 -1;46014 -1;46581 -1;46830 -1;39380 -1;41811 -1;45355 -1;46073 -1;46217 -1;4655\
    4 -1;46685 -2;47020 -2;42593 -1;43253 -1;47407 -1;47487 -1;47542 -1;47597 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15067 B17280.0;27140 B17280.1;30214 B17280.2;33982 B17280.3;36373 B17280.4;34214 B17280.5;3656\
    7 B17280.6;41987 B17280.7;42748 B17280.8;39061 B17280.9;41447 B17280.10;41987 B17280.11;42748 \
    B17280.12;45480 B17280.13;46014 B17280.14;46581 B17280.15;46830 B17280.16;39380 B17280.17;4181\
    1 B17280.18;45355 B17280.19;46073 B17280.20;42593 B17280.21;43253 B17280.22;46685 B17280.23;47\
    020 B17280.24;46217 B17280.25;46554 B17280.26;46685 B17280.27;47020 B17280.28;47407 B17280.29;\
    47487 B17280.30;47542 B17280.31;47597 B17280.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15064 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-902985) 67108864, degreeTerms% "15064 1;15066 -\
    1;31046 -1;33812 -1;34214 -1;36567 -1;39061 -1;41447 -1;41987 -1;42748 -1;44184 -1;45286 -1;45\
    480 -2;46014 -2;46581 -1;46830 -1;40038 -1;42323 -1;42593 -1;43253 -1;46217 -1;46554 -1;46685 \
    -1;47020 -1;46634 -1;47351 -1;47407 -2;47487 -2;47542 -1;47597 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15066 B17280.0;31046 B17280.33;33812 B17280.34;34214 B17280.5;36567 B17280.6;39061 B17280\
      .35;41447 B17280.36;41987 B17280.7;42748 B17280.8;44184 B17280.37;45286 B17280.38;45480 \
      B17280.13;46014 B17280.14;45480 B17280.39;46014 B17280.40;46581 B17280.15;46830 B17280.1\
      6;40038 B17280.41;42323 B17280.69;42593 B17280.21;43253 B17280.22;46217 B17280.43;46554 \
      B17280.44;46685 B17280.23;47020 B17280.24;46634 B17280.45;47351 B17280.71;47407 B17280.2\
      9;47487 B17280.30;47407 B17280.47;47487 B17280.48;47542 B17280.31;47597 B17280.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15064 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-902985) 67108864, degreeTerms% "15064 1;15066 -\
    1;31046 -1;33812 -1;39061 -1;41447 -1;34214 -1;36567 -1;41987 -1;42748 -1;44184 -1;45286 -1;45\
    480 -2;46014 -2;46581 -1;46830 -1;40038 -1;42323 -1;46217 -1;46554 -1;42593 -1;43253 -1;46685 \
    -1;47020 -1;46634 -1;47351 -1;47407 -2;47487 -2;47542 -1;47597 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15066 B17280.0;31046 B17280.33;33812 B17280.34;34214 B17280.5;36567 B17280.6;39061 B17280\
      .35;41447 B17280.36;41987 B17280.7;42748 B17280.8;44184 B17280.37;45286 B17280.38;45480 \
      B17280.13;46014 B17280.14;45480 B17280.39;46014 B17280.40;46581 B17280.15;46830 B17280.1\
      6;40038 B17280.41;42323 B17280.69;42593 B17280.21;43253 B17280.22;46217 B17280.43;46554 \
      B17280.44;46685 B17280.23;47020 B17280.24;46634 B17280.45;47351 B17280.71;47407 B17280.2\
      9;47487 B17280.30;47407 B17280.47;47487 B17280.48;47542 B17280.31;47597 B17280.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15064 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-217979) 33554432, degreeTerms% "15064 1;15065 -\
    1;36858 -1;37490 -1;39380 -2;41811 -2;45355 -1;46073 -1;40038 -2;42323 -2;42593 -2;43253 -2;46\
    217 -2;46554 -2;46685 -2;47020 -2;46634 -1;47351 -1;47407 -2;47487 -2;47542 -1;47597 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15065 B17280.49;36858 B17280.50;37490 B17280.51;39380 B17280.17;41811 B17280.18;39380 B17280.5\
    2;41811 B17280.53;45355 B17280.19;46073 B17280.20;40038 B17280.41;42323 B17280.69;42593 B17280\
    .21;43253 B17280.22;46217 B17280.43;46554 B17280.44;46685 B17280.23;47020 B17280.24;40038 B172\
    80.54;42323 B17280.70;46217 B17280.25;46554 B17280.26;42593 B17280.56;43253 B17280.57;46685 B1\
    7280.27;47020 B17280.28;46634 B17280.45;47351 B17280.71;47407 B17280.29;47487 B17280.30;47407 \
    B17280.47;47487 B17280.48;47542 B17280.31;47597 B17280.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15069 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1075569) 67108864, degreeTerms% "15069 1;15\
    075 -1;26419 -1;30215 -1;30230 -1;36374 -1;33828 -1;36574 -1;41455 -1;42757 -1;33803 -1;41\
    441 -1;36580 -1;42770 -1;45288 -1;46016 -1;46029 -1;46840 -1;37491 -1;41812 -1;41830 -1;46\
    083 -1;42332 -1;43256 -1;46565 -1;47030 -1;42313 -1;46549 -1;43260 -1;47035 -1;47352 -1;47\
    496 -1;47501 -1;47598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15075 B17280.49;26419 B17280.58;30215 B17280.2;30230 B17280.59;36374 B17280.4;33828 B17280.34;\
    36574 B17280.6;41455 B17280.36;42757 B17280.8;33803 B17280.60;41441 B17280.72;36580 B17280.61;\
    42770 B17280.12;45288 B17280.38;46016 B17280.14;46029 B17280.40;46840 B17280.16;37491 B17280.5\
    1;41812 B17280.18;41830 B17280.53;46083 B17280.20;42332 B17280.42;43256 B17280.22;46565 B17280\
    .44;47030 B17280.24;42313 B17280.55;46549 B17280.73;43260 B17280.57;47035 B17280.28;47352 B172\
    80.74;47496 B17280.30;47501 B17280.48;47598 B17280.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15069 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1258643) 67108864, degreeTerms% "15069 1;15\
    074 -1;27141 -1;30215 -1;33995 -1;36374 -1;34231 -1;36574 -1;41989 -1;42757 -1;39032 -1;41\
    441 -1;42012 -1;42770 -1;45483 -1;46016 -1;46583 -1;46840 -1;39381 -1;41812 -1;45380 -1;46\
    083 -1;42610 -1;43256 -1;46714 -1;47030 -1;46199 -1;46549 -1;46759 -1;47035 -1;47411 -1;47\
    496 -1;47543 -1;47598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15074 B17280.49;27141 B17280.1;30215 B17280.2;33995 B17280.3;36374 B17280.4;34231 B17280.5;365\
    74 B17280.6;41989 B17280.7;42757 B17280.8;39032 B17280.9;41441 B17280.72;42012 B17280.11;4277\
    0 B17280.12;45483 B17280.13;46016 B17280.14;46583 B17280.62;46840 B17280.16;39381 B17280.17;41\
    812 B17280.18;45380 B17280.19;46083 B17280.20;42610 B17280.21;43256 B17280.22;46714 B17280.23;\
    47030 B17280.24;46199 B17280.25;46549 B17280.73;46759 B17280.27;47035 B17280.28;47411 B17280.2\
    9;47496 B17280.30;47543 B17280.31;47598 B17280.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15069 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-979627) 67108864, degreeTerms% "15069 1;15073 -\
    1;27190 -1;30230 -1;33995 -1;36374 -1;39120 -1;41455 -1;41989 -1;42757 -1;34258 -1;36580 -1;42\
    012 -1;42770 -1;45546 -1;46029 -1;46583 -1;46840 -1;39433 -1;41830 -1;45380 -1;46083 -1;46254 \
    -1;46565 -1;46714 -1;47030 -1;42629 -1;43260 -1;46759 -1;47035 -1;47423 -1;47501 -1;47543 -1;4\
    7598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15073 B17280.49;27190 B17280.63;30230 B17280.59;33995 B17280.3;36374 B17280.4;39120 B17280.35;\
    41455 B17280.36;41989 B17280.7;42757 B17280.8;34258 B17280.64;36580 B17280.61;42012 B17280.11;\
    42770 B17280.12;45546 B17280.39;46029 B17280.40;46583 B17280.62;46840 B17280.16;39433 B17280.5\
    2;41830 B17280.53;45380 B17280.19;46083 B17280.20;46254 B17280.75;46565 B17280.44;46714 B17280\
    .23;47030 B17280.24;42629 B17280.56;43260 B17280.57;46759 B17280.27;47035 B17280.28;47423 B172\
    80.47;47501 B17280.48;47543 B17280.31;47598 B17280.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15069 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-588115) 67108864, degreeTerms% "15069 1;15072 -\
    1;31092 -1;33828 -1;34231 -1;36574 -1;39120 -1;41455 -1;41989 -1;42757 -1;44198 -1;45288 -1;45\
    483 -1;46016 -1;45546 -1;46029 -1;46583 -1;46840 -1;40094 -1;42332 -1;42610 -1;43256 -1;46254 \
    -1;46565 -1;46714 -1;47030 -1;46644 -1;47352 -1;47411 -1;47496 -1;47423 -1;47501 -1;47543 -1;4\
    7598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15072 B17280.49;31092 B17280.33;33828 B17280.34;34231 B17280.5;36574 B17280.6;39120 B17280.35;\
    41455 B17280.36;41989 B17280.7;42757 B17280.8;44198 B17280.65;45288 B17280.38;45483 B17280.13;\
    46016 B17280.14;45546 B17280.39;46029 B17280.40;46583 B17280.62;46840 B17280.16;40094 B17280.4\
    1;42332 B17280.42;42610 B17280.21;43256 B17280.22;46254 B17280.75;46565 B17280.44;46714 B17280\
    .23;47030 B17280.24;46644 B17280.66;47352 B17280.74;47411 B17280.29;47496 B17280.30;47423 B172\
    80.47;47501 B17280.48;47543 B17280.31;47598 B17280.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15069 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-396607) 33554432, degreeTerms% "15069 1;15\
    071 -1;31029 -1;33803 -1;39032 -1;41441 -1;34258 -1;36580 -1;42012 -1;42770 -1;44198 -1;45\
    288 -1;45483 -1;46016 -1;45546 -1;46029 -1;46583 -1;46840 -1;40017 -1;42313 -1;46199 -1;46\
    549 -1;42629 -1;43260 -1;46759 -1;47035 -1;46644 -1;47352 -1;47411 -1;47496 -1;47423 -1;47\
    501 -1;47543 -1;47598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15071 B17280.49;31029 B17280.67;33803 B17280.60;39032 B17280.9;41441 B17280.72;34258 B172\
      80.64;36580 B17280.61;42012 B17280.11;42770 B17280.12;44198 B17280.65;45288 B17280.38;45\
      483 B17280.13;46016 B17280.14;45546 B17280.39;46029 B17280.40;46583 B17280.62;46840 B172\
      80.16;40017 B17280.54;42313 B17280.55;46199 B17280.25;46549 B17280.73;42629 B17280.56;43\
      260 B17280.57;46759 B17280.27;47035 B17280.28;46644 B17280.66;47352 B17280.74;47411 B172\
      80.29;47496 B17280.30;47423 B17280.47;47501 B17280.48;47543 B17280.31;47598 B17280.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15069 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1063717) 67108864, degreeTerms% "15069 1;1\
    5070 -1;36859 -1;37491 -1;39381 -1;41812 -1;39433 -1;41830 -1;45380 -1;46083 -1;40094 -1;4\
    2332 -1;42610 -1;43256 -1;46254 -1;46565 -1;46714 -1;47030 -1;40017 -1;42313 -1;46199 -1;4\
    6549 -1;42629 -1;43260 -1;46759 -1;47035 -1;46644 -1;47352 -1;47411 -1;47496 -1;47423 -1;4\
    7501 -1;47543 -1;47598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15070 B17280.49;36859 B17280.50;37491 B17280.51;39381 B17280.17;41812 B17280.18;39433 B17280.5\
    2;41830 B17280.53;45380 B17280.19;46083 B17280.20;40094 B17280.41;42332 B17280.42;42610 B17280\
    .21;43256 B17280.22;46254 B17280.75;46565 B17280.44;46714 B17280.23;47030 B17280.24;40017 B172\
    80.54;42313 B17280.55;46199 B17280.25;46549 B17280.73;42629 B17280.56;43260 B17280.57;46759 B1\
    7280.27;47035 B17280.28;46644 B17280.66;47352 B17280.74;47411 B17280.29;47496 B17280.30;47423 \
    B17280.47;47501 B17280.48;47543 B17280.31;47598 B17280.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15076 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-202373) 67108864, degreeTerms% "15076 1;15\
    082 -1;26420 -1;30216 -1;30231 -1;36375 -1;33826 -1;36570 -1;41456 -1;42758 -1;33809 -1;41\
    443 -1;36582 -1;42772 -1;45289 -1;46018 -1;46030 -1;46841 -1;37481 -1;41799 -1;41825 -1;46\
    077 -1;42327 -1;43244 -1;46559 -1;47025 -1;42316 -1;46555 -1;43263 -1;47039 -1;47348 -1;47\
    490 -1;47502 -1;47599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15082 B17280.49;26420 B17280.58;30216 B17280.2;30231 B17280.59;36375 B17280.4;33826 B17280.34;\
    36570 B17280.6;41456 B17280.36;42758 B17280.8;33809 B17280.60;41443 B17280.72;36582 B17280.61;\
    42772 B17280.12;45289 B17280.38;46018 B17280.14;46030 B17280.40;46841 B17280.16;37481 B17280.5\
    1;41799 B17280.18;41825 B17280.53;46077 B17280.20;42327 B17280.42;43244 B17280.22;46559 B17280\
    .44;47025 B17280.24;42316 B17280.70;46555 B17280.73;43263 B17280.57;47039 B17280.28;47348 B172\
    80.68;47490 B17280.30;47502 B17280.76;47599 B17280.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15076 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (107249) 33554432, degreeTerms% "15076 1;15081 -\
    1;27142 -1;30216 -1;33996 -1;36375 -1;34221 -1;36570 -1;41991 -1;42758 -1;39035 -1;41443 -1;42\
    014 -1;42772 -1;45485 -1;46018 -1;46585 -1;46841 -1;39348 -1;41799 -1;45358 -1;46077 -1;42577 \
    -1;43244 -1;46703 -1;47025 -1;46203 -1;46555 -1;46763 -1;47039 -1;47391 -1;47490 -1;47544 -1;4\
    7599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15081 B17280.49;27142 B17280.1;30216 B17280.2;33996 B17280.3;36375 B17280.4;34221 B17280.5;365\
    70 B17280.6;41991 B17280.7;42758 B17280.8;39035 B17280.9;41443 B17280.72;42014 B17280.11;4277\
    2 B17280.12;45485 B17280.13;46018 B17280.14;46585 B17280.62;46841 B17280.16;39348 B17280.17;41\
    799 B17280.18;45358 B17280.19;46077 B17280.20;42577 B17280.21;43244 B17280.22;46703 B17280.23;\
    47025 B17280.24;46203 B17280.25;46555 B17280.73;46763 B17280.27;47039 B17280.28;47391 B17280.2\
    9;47490 B17280.30;47544 B17280.31;47599 B17280.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15076 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-54465) 4194304, degreeTerms% "15076 1;1508\
    0 -1;27191 -1;30231 -1;33996 -1;36375 -1;39121 -1;41456 -1;41991 -1;42758 -1;34264 -1;3658\
    2 -1;42014 -1;42772 -1;45547 -1;46030 -1;46585 -1;46841 -1;39413 -1;41825 -1;45358 -1;4607\
    7 -1;46253 -1;46559 -1;46703 -1;47025 -1;42635 -1;43263 -1;46763 -1;47039 -1;47427 -1;4750\
    2 -1;47544 -1;47599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15080 B17280.49;27191 B17280.63;30231 B17280.59;33996 B17280.3;36375 B17280.4;39121 B17280.35;\
    41456 B17280.36;41991 B17280.7;42758 B17280.8;34264 B17280.64;36582 B17280.61;42014 B17280.11;\
    42772 B17280.12;45547 B17280.39;46030 B17280.40;46585 B17280.62;46841 B17280.16;39413 B17280.5\
    2;41825 B17280.53;45358 B17280.19;46077 B17280.20;46253 B17280.75;46559 B17280.44;46703 B17280\
    .23;47025 B17280.24;42635 B17280.56;43263 B17280.57;46763 B17280.27;47039 B17280.28;47427 B172\
    80.47;47502 B17280.76;47544 B17280.31;47599 B17280.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15076 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-139539) 67108864, degreeTerms% "15076 1;15\
    079 -1;31090 -1;33826 -1;34221 -1;36570 -1;39121 -1;41456 -1;41991 -1;42758 -1;44207 -1;45\
    289 -1;45485 -1;46018 -1;45547 -1;46030 -1;46585 -1;46841 -1;40066 -1;42327 -1;42577 -1;43\
    244 -1;46253 -1;46559 -1;46703 -1;47025 -1;46617 -1;47348 -1;47391 -1;47490 -1;47427 -1;47\
    502 -1;47544 -1;47599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15079 B17280.49;31090 B17280.33;33826 B17280.34;34221 B17280.5;36570 B17280.6;39121 B17280.35;\
    41456 B17280.36;41991 B17280.7;42758 B17280.8;44207 B17280.65;45289 B17280.38;45485 B17280.13;\
    46018 B17280.14;45547 B17280.39;46030 B17280.40;46585 B17280.62;46841 B17280.16;40066 B17280.4\
    1;42327 B17280.42;42577 B17280.21;43244 B17280.22;46253 B17280.75;46559 B17280.44;46703 B17280\
    .23;47025 B17280.24;46617 B17280.45;47348 B17280.68;47391 B17280.29;47490 B17280.30;47427 B172\
    80.47;47502 B17280.76;47544 B17280.31;47599 B17280.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17312


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15076 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-7393) 1048576, degreeTerms% "15076 1;15078 \
    -1;31039 -1;33809 -1;39035 -1;41443 -1;34264 -1;36582 -1;42014 -1;42772 -1;44207 -1;45289 \
    -1;45485 -1;46018 -1;45547 -1;46030 -1;46585 -1;46841 -1;40022 -1;42316 -1;46203 -1;46555 \
    -1;42635 -1;43263 -1;46763 -1;47039 -1;46617 -1;47348 -1;47391 -1;47490 -1;47427 -1;47502 \
    -1;47544 -1;47599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15078 B17280.49;31039 B17280.67;33809 B17280.60;39035 B17280.9;41443 B17280.72;34264 B172\
      80.64;36582 B17280.61;42014 B17280.11;42772 B17280.12;44207 B17280.65;45289 B17280.38;45\
      485 B17280.13;46018 B17280.14;45547 B17280.39;46030 B17280.40;46585 B17280.62;46841 B172\
      80.16;40022 B17280.54;42316 B17280.70;46203 B17280.25;46555 B17280.73;42635 B17280.56;43\
      263 B17280.57;46763 B17280.27;47039 B17280.28;46617 B17280.45;47348 B17280.68;47391 B172\
      80.29;47490 B17280.30;47427 B17280.47;47502 B17280.76;47544 B17280.31;47599 B17280.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15076 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-283593) 67108864, degreeTerms% "15076 1;15077 -\
    1;36833 -1;37481 -1;39348 -1;41799 -1;39413 -1;41825 -1;45358 -1;46077 -1;40066 -1;42327 -1;42\
    577 -1;43244 -1;46253 -1;46559 -1;46703 -1;47025 -1;40022 -1;42316 -1;46203 -1;46555 -1;42635 \
    -1;43263 -1;46763 -1;47039 -1;46617 -1;47348 -1;47391 -1;47490 -1;47427 -1;47502 -1;47544 -1;4\
    7599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15077 B17280.49;36833 B17280.50;37481 B17280.51;39348 B17280.17;41799 B17280.18;39413 B17280.5\
    2;41825 B17280.53;45358 B17280.19;46077 B17280.20;40066 B17280.41;42327 B17280.42;42577 B17280\
    .21;43244 B17280.22;46253 B17280.75;46559 B17280.44;46703 B17280.23;47025 B17280.24;40022 B172\
    80.54;42316 B17280.70;46203 B17280.25;46555 B17280.73;42635 B17280.56;43263 B17280.57;46763 B1\
    7280.27;47039 B17280.28;46617 B17280.45;47348 B17280.68;47391 B17280.29;47490 B17280.30;47427 \
    B17280.47;47502 B17280.76;47544 B17280.31;47599 B17280.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15083 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-366637) 33554432, degreeTerms% "15083 1;15087 -\
    1;26421 -1;30218 -2;36376 -1;33808 -2;36576 -2;41447 -2;42759 -2;45290 -1;46019 -2;46842 -1;37\
    492 -1;41816 -2;46084 -1;42317 -2;43257 -2;46554 -2;47031 -2;47353 -1;47498 -2;47600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15087 B17280.49;26421 B17280.58;30218 B17280.2;30218 B17280.59;36376 B17280.4;33808 B17280.34;\
    36576 B17280.6;41447 B17280.77;42759 B17280.8;33808 B17280.60;41447 B17280.72;36576 B17280.61;\
    42759 B17280.12;45290 B17280.38;46019 B17280.14;46019 B17280.40;46842 B17280.16;37492 B17280.5\
    1;41816 B17280.18;41816 B17280.53;46084 B17280.20;42317 B17280.42;43257 B17280.22;46554 B17280\
    .78;47031 B17280.24;42317 B17280.55;46554 B17280.73;43257 B17280.57;47031 B17280.28;47353 B172\
    80.79;47498 B17280.30;47498 B17280.48;47600 B17280.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15083 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-749909) 67108864, degreeTerms% "15083 1;15086 -\
    1;27148 -1;30218 -1;33998 -1;36376 -1;34234 -1;36576 -1;41993 -2;42759 -2;39043 -1;41447 -1;45\
    490 -1;46019 -1;46586 -1;46842 -1;39389 -1;41816 -1;45382 -1;46084 -1;42612 -1;43257 -1;46719 \
    -2;47031 -2;46212 -1;46554 -1;47414 -1;47498 -1;47545 -1;47600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15086 B17280.0;27148 B17280.1;30218 B17280.2;33998 B17280.3;36376 B17280.4;34234 B17280.5;3657\
    6 B17280.6;41993 B17280.7;42759 B17280.8;39043 B17280.9;41447 B17280.72;41993 B17280.11;42759 \
    B17280.12;45490 B17280.13;46019 B17280.14;46586 B17280.15;46842 B17280.16;39389 B17280.17;4181\
    6 B17280.18;45382 B17280.19;46084 B17280.20;42612 B17280.21;43257 B17280.22;46719 B17280.23;47\
    031 B17280.24;46212 B17280.25;46554 B17280.73;46719 B17280.27;47031 B17280.28;47414 B17280.29;\
    47498 B17280.30;47545 B17280.31;47600 B17280.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15083 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-749909) 67108864, degreeTerms% "15083 1;15086 -\
    1;27148 -1;30218 -1;33998 -1;36376 -1;39043 -1;41447 -1;41993 -2;42759 -2;34234 -1;36576 -1;45\
    490 -1;46019 -1;46586 -1;46842 -1;39389 -1;41816 -1;45382 -1;46084 -1;46212 -1;46554 -1;46719 \
    -2;47031 -2;42612 -1;43257 -1;47414 -1;47498 -1;47545 -1;47600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15086 B17280.0;27148 B17280.1;30218 B17280.2;33998 B17280.3;36376 B17280.4;34234 B17280.5;3657\
    6 B17280.6;41993 B17280.7;42759 B17280.8;39043 B17280.9;41447 B17280.72;41993 B17280.11;42759 \
    B17280.12;45490 B17280.13;46019 B17280.14;46586 B17280.15;46842 B17280.16;39389 B17280.17;4181\
    6 B17280.18;45382 B17280.19;46084 B17280.20;42612 B17280.21;43257 B17280.22;46719 B17280.23;47\
    031 B17280.24;46212 B17280.25;46554 B17280.73;46719 B17280.27;47031 B17280.28;47414 B17280.29;\
    47498 B17280.30;47545 B17280.31;47600 B17280.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15083 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-57009) 4194304, degreeTerms% "15083 1;1508\
    5 -1;31038 -1;33808 -1;34234 -1;36576 -1;39043 -1;41447 -1;41993 -1;42759 -1;44200 -1;4529\
    0 -1;45490 -2;46019 -2;46586 -1;46842 -1;40028 -1;42317 -1;42612 -1;43257 -1;46212 -1;4655\
    4 -1;46719 -1;47031 -1;46646 -1;47353 -1;47414 -2;47498 -2;47545 -1;47600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15085 B17280.0;31038 B17280.33;33808 B17280.34;34234 B17280.5;36576 B17280.6;39043 B17280\
      .35;41447 B17280.77;41993 B17280.7;42759 B17280.8;44200 B17280.37;45290 B17280.38;45490 \
      B17280.13;46019 B17280.14;45490 B17280.39;46019 B17280.40;46586 B17280.15;46842 B17280.1\
      6;40028 B17280.41;42317 B17280.42;42612 B17280.21;43257 B17280.22;46212 B17280.43;46554 \
      B17280.78;46719 B17280.23;47031 B17280.24;46646 B17280.45;47353 B17280.79;47414 B17280.2\
      9;47498 B17280.30;47414 B17280.47;47498 B17280.48;47545 B17280.31;47600 B17280.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15083 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-57009) 4194304, degreeTerms% "15083 1;1508\
    5 -1;31038 -1;33808 -1;39043 -1;41447 -1;34234 -1;36576 -1;41993 -1;42759 -1;44200 -1;4529\
    0 -1;45490 -2;46019 -2;46586 -1;46842 -1;40028 -1;42317 -1;46212 -1;46554 -1;42612 -1;4325\
    7 -1;46719 -1;47031 -1;46646 -1;47353 -1;47414 -2;47498 -2;47545 -1;47600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15085 B17280.0;31038 B17280.33;33808 B17280.34;34234 B17280.5;36576 B17280.6;39043 B17280\
      .35;41447 B17280.77;41993 B17280.7;42759 B17280.8;44200 B17280.37;45290 B17280.38;45490 \
      B17280.13;46019 B17280.14;45490 B17280.39;46019 B17280.40;46586 B17280.15;46842 B17280.1\
      6;40028 B17280.41;42317 B17280.42;42612 B17280.21;43257 B17280.22;46212 B17280.43;46554 \
      B17280.78;46719 B17280.23;47031 B17280.24;46646 B17280.45;47353 B17280.79;47414 B17280.2\
      9;47498 B17280.30;47414 B17280.47;47498 B17280.48;47545 B17280.31;47600 B17280.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15083 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-149127) 16777216, degreeTerms% "15083 1;15084 -\
    1;36860 -1;37492 -1;39389 -2;41816 -2;45382 -1;46084 -1;40028 -2;42317 -2;42612 -2;43257 -2;46\
    212 -2;46554 -2;46719 -2;47031 -2;46646 -1;47353 -1;47414 -2;47498 -2;47545 -1;47600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15084 B17280.49;36860 B17280.50;37492 B17280.51;39389 B17280.17;41816 B17280.18;39389 B17280.5\
    2;41816 B17280.53;45382 B17280.19;46084 B17280.20;40028 B17280.41;42317 B17280.42;42612 B17280\
    .21;43257 B17280.22;46212 B17280.43;46554 B17280.78;46719 B17280.23;47031 B17280.24;40028 B172\
    80.54;42317 B17280.55;46212 B17280.25;46554 B17280.73;42612 B17280.56;43257 B17280.57;46719 B1\
    7280.27;47031 B17280.28;46646 B17280.45;47353 B17280.79;47414 B17280.29;47498 B17280.30;47414 \
    B17280.47;47498 B17280.48;47545 B17280.31;47600 B17280.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15088 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1173723) 67108864, degreeTerms% "15088 1;15\
    094 -1;26422 -1;30219 -1;30223 -1;36377 -1;33829 -1;36579 -1;41453 -1;42761 -1;33807 -1;41\
    448 -1;36571 -1;42765 -1;45291 -1;46020 -1;46025 -1;46843 -1;37482 -1;41814 -1;41803 -1;46\
    078 -1;42331 -1;43259 -1;46568 -1;47034 -1;42315 -1;46553 -1;43245 -1;47026 -1;47350 -1;47\
    500 -1;47493 -1;47601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15094 B17280.49;26422 B17280.58;30219 B17280.2;30223 B17280.59;36377 B17280.4;33829 B17280.34;\
    36579 B17280.6;41453 B17280.77;42761 B17280.8;33807 B17280.60;41448 B17280.72;36571 B17280.61;\
    42765 B17280.12;45291 B17280.38;46020 B17280.14;46025 B17280.40;46843 B17280.16;37482 B17280.8\
    0;41814 B17280.18;41803 B17280.53;46078 B17280.81;42331 B17280.69;43259 B17280.22;46568 B17280\
    .44;47034 B17280.24;42315 B17280.55;46553 B17280.73;43245 B17280.57;47026 B17280.28;47350 B172\
    80.82;47500 B17280.30;47493 B17280.48;47601 B17280.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15088 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1164151) 67108864, degreeTerms% "15088 1;15\
    093 -1;27149 -1;30219 -1;33999 -1;36377 -1;34240 -1;36579 -1;41995 -1;42761 -1;39044 -1;41\
    448 -1;42003 -1;42765 -1;45491 -1;46020 -1;46588 -1;46843 -1;39384 -1;41814 -1;45362 -1;46\
    078 -1;42618 -1;43259 -1;46723 -1;47034 -1;46208 -1;46553 -1;46708 -1;47026 -1;47418 -1;47\
    500 -1;47546 -1;47601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15093 B17280.49;27149 B17280.1;30219 B17280.2;33999 B17280.3;36377 B17280.4;34240 B17280.5;365\
    79 B17280.6;41995 B17280.7;42761 B17280.8;39044 B17280.9;41448 B17280.72;42003 B17280.11;4276\
    5 B17280.12;45491 B17280.13;46020 B17280.14;46588 B17280.62;46843 B17280.16;39384 B17280.17;41\
    814 B17280.18;45362 B17280.83;46078 B17280.81;42618 B17280.21;43259 B17280.22;46723 B17280.23;\
    47034 B17280.24;46208 B17280.25;46553 B17280.73;46708 B17280.27;47026 B17280.28;47418 B17280.2\
    9;47500 B17280.30;47546 B17280.31;47601 B17280.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15088 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1363815) 67108864, degreeTerms% "15088 1;1\
    5092 -1;27157 -1;30223 -1;33999 -1;36377 -1;39076 -1;41453 -1;41995 -1;42761 -1;34224 -1;3\
    6571 -1;42003 -1;42765 -1;45511 -1;46025 -1;46588 -1;46843 -1;39356 -1;41803 -1;45362 -1;4\
    6078 -1;46234 -1;46568 -1;46723 -1;47034 -1;42579 -1;43245 -1;46708 -1;47026 -1;47396 -1;4\
    7493 -1;47546 -1;47601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15092 B17280.49;27157 B17280.63;30223 B17280.59;33999 B17280.3;36377 B17280.4;39076 B17280.35;\
    41453 B17280.77;41995 B17280.7;42761 B17280.8;34224 B17280.64;36571 B17280.61;42003 B17280.11;\
    42765 B17280.12;45511 B17280.39;46025 B17280.40;46588 B17280.62;46843 B17280.16;39356 B17280.5\
    2;41803 B17280.53;45362 B17280.83;46078 B17280.81;46234 B17280.43;46568 B17280.44;46723 B17280\
    .23;47034 B17280.24;42579 B17280.56;43245 B17280.57;46708 B17280.27;47026 B17280.28;47396 B172\
    80.47;47493 B17280.48;47546 B17280.31;47601 B17280.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15088 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-983999) 67108864, degreeTerms% "15088 1;15\
    091 -1;31093 -1;33829 -1;34240 -1;36579 -1;39076 -1;41453 -1;41995 -1;42761 -1;44206 -1;45\
    291 -1;45491 -1;46020 -1;45511 -1;46025 -1;46588 -1;46843 -1;40073 -1;42331 -1;42618 -1;43\
    259 -1;46234 -1;46568 -1;46723 -1;47034 -1;46614 -1;47350 -1;47418 -1;47500 -1;47396 -1;47\
    493 -1;47546 -1;47601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15091 B17280.49;31093 B17280.33;33829 B17280.34;34240 B17280.5;36579 B17280.6;39076 B17280.35;\
    41453 B17280.77;41995 B17280.7;42761 B17280.8;44206 B17280.65;45291 B17280.38;45491 B17280.13;\
    46020 B17280.14;45511 B17280.39;46025 B17280.40;46588 B17280.62;46843 B17280.16;40073 B17280.4\
    1;42331 B17280.69;42618 B17280.21;43259 B17280.22;46234 B17280.43;46568 B17280.44;46723 B17280\
    .23;47034 B17280.24;46614 B17280.66;47350 B17280.82;47418 B17280.29;47500 B17280.30;47396 B172\
    80.47;47493 B17280.48;47546 B17280.31;47601 B17280.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15088 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-521355) 33554432, degreeTerms% "15088 1;15\
    090 -1;31037 -1;33807 -1;39044 -1;41448 -1;34224 -1;36571 -1;42003 -1;42765 -1;44206 -1;45\
    291 -1;45491 -1;46020 -1;45511 -1;46025 -1;46588 -1;46843 -1;40021 -1;42315 -1;46208 -1;46\
    553 -1;42579 -1;43245 -1;46708 -1;47026 -1;46614 -1;47350 -1;47418 -1;47500 -1;47396 -1;47\
    493 -1;47546 -1;47601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15090 B17280.49;31037 B17280.67;33807 B17280.60;39044 B17280.9;41448 B17280.72;34224 B172\
      80.64;36571 B17280.61;42003 B17280.11;42765 B17280.12;44206 B17280.65;45291 B17280.38;45\
      491 B17280.13;46020 B17280.14;45511 B17280.39;46025 B17280.40;46588 B17280.62;46843 B172\
      80.16;40021 B17280.54;42315 B17280.55;46208 B17280.25;46553 B17280.73;42579 B17280.56;43\
      245 B17280.57;46708 B17280.27;47026 B17280.28;46614 B17280.66;47350 B17280.82;47418 B172\
      80.29;47500 B17280.30;47396 B17280.47;47493 B17280.48;47546 B17280.31;47601 B17280.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15088 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-681491) 33554432, degreeTerms% "15088 1;15\
    089 -1;36834 -1;37482 -1;39384 -1;41814 -1;39356 -1;41803 -1;45362 -1;46078 -1;40073 -1;42\
    331 -1;42618 -1;43259 -1;46234 -1;46568 -1;46723 -1;47034 -1;40021 -1;42315 -1;46208 -1;46\
    553 -1;42579 -1;43245 -1;46708 -1;47026 -1;46614 -1;47350 -1;47418 -1;47500 -1;47396 -1;47\
    493 -1;47546 -1;47601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15089 B17280.49;36834 B17280.84;37482 B17280.80;39384 B17280.17;41814 B17280.18;39356 B17280.5\
    2;41803 B17280.53;45362 B17280.83;46078 B17280.81;40073 B17280.41;42331 B17280.69;42618 B17280\
    .21;43259 B17280.22;46234 B17280.43;46568 B17280.44;46723 B17280.23;47034 B17280.24;40021 B172\
    80.54;42315 B17280.55;46208 B17280.25;46553 B17280.73;42579 B17280.56;43245 B17280.57;46708 B1\
    7280.27;47026 B17280.28;46614 B17280.66;47350 B17280.82;47418 B17280.29;47500 B17280.30;47396 \
    B17280.47;47493 B17280.48;47546 B17280.31;47601 B17280.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15095 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1166959) 67108864, degreeTerms% "15095 1;1\
    5101 -1;26423 -1;30220 -1;30232 -1;36378 -1;33814 -1;36577 -1;41457 -1;42763 -1;33804 -1;4\
    1445 -1;36581 -1;42774 -1;45284 -1;46021 -1;46031 -1;46846 -1;37493 -1;41817 -1;41831 -1;4\
    6085 -1;42324 -1;43258 -1;46566 -1;47032 -1;42314 -1;46551 -1;43262 -1;47037 -1;47348 -1;4\
    7499 -1;47502 -1;47602 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15101 B17280.49;26423 B17280.58;30220 B17280.2;30232 B17280.59;36378 B17280.4;33814 B17280.34;\
    36577 B17280.6;41457 B17280.36;42763 B17280.8;33804 B17280.60;41445 B17280.72;36581 B17280.61;\
    42774 B17280.12;45284 B17280.85;46021 B17280.14;46031 B17280.40;46846 B17280.16;37493 B17280.5\
    1;41817 B17280.18;41831 B17280.53;46085 B17280.20;42324 B17280.69;43258 B17280.22;46566 B17280\
    .44;47032 B17280.24;42314 B17280.70;46551 B17280.73;43262 B17280.57;47037 B17280.28;47348 B172\
    80.74;47499 B17280.30;47502 B17280.48;47602 B17280.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15095 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-999679) 67108864, degreeTerms% "15095 1;15\
    100 -1;27150 -1;30220 -1;34004 -1;36378 -1;34235 -1;36577 -1;41999 -1;42763 -1;39038 -1;41\
    445 -1;42018 -1;42774 -1;45492 -1;46021 -1;46591 -1;46846 -1;39390 -1;41817 -1;45388 -1;46\
    085 -1;42614 -1;43258 -1;46721 -1;47032 -1;46201 -1;46551 -1;46761 -1;47037 -1;47415 -1;47\
    499 -1;47547 -1;47602 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15100 B17280.49;27150 B17280.1;30220 B17280.2;34004 B17280.3;36378 B17280.4;34235 B17280.5;365\
    77 B17280.6;41999 B17280.7;42763 B17280.8;39038 B17280.9;41445 B17280.72;42018 B17280.11;4277\
    4 B17280.12;45492 B17280.13;46021 B17280.14;46591 B17280.62;46846 B17280.16;39390 B17280.17;41\
    817 B17280.18;45388 B17280.19;46085 B17280.20;42614 B17280.21;43258 B17280.22;46721 B17280.23;\
    47032 B17280.24;46201 B17280.25;46551 B17280.73;46761 B17280.27;47037 B17280.28;47415 B17280.2\
    9;47499 B17280.30;47547 B17280.31;47602 B17280.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17328


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15095 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-849173) 67108864, degreeTerms% "15095 1;15099 -\
    1;27192 -1;30232 -1;34004 -1;36378 -1;39100 -1;41457 -1;41999 -1;42763 -1;34259 -1;36581 -1;42\
    018 -1;42774 -1;45548 -1;46031 -1;46591 -1;46846 -1;39434 -1;41831 -1;45388 -1;46085 -1;46224 \
    -1;46566 -1;46721 -1;47032 -1;42631 -1;43262 -1;46761 -1;47037 -1;47424 -1;47502 -1;47547 -1;4\
    7602 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15099 B17280.49;27192 B17280.63;30232 B17280.59;34004 B17280.3;36378 B17280.4;39100 B17280.35;\
    41457 B17280.36;41999 B17280.7;42763 B17280.8;34259 B17280.64;36581 B17280.61;42018 B17280.11;\
    42774 B17280.12;45548 B17280.39;46031 B17280.40;46591 B17280.62;46846 B17280.16;39434 B17280.5\
    2;41831 B17280.53;45388 B17280.19;46085 B17280.20;46224 B17280.43;46566 B17280.44;46721 B17280\
    .23;47032 B17280.24;42631 B17280.56;43262 B17280.57;46761 B17280.27;47037 B17280.28;47424 B172\
    80.47;47502 B17280.48;47547 B17280.31;47602 B17280.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15095 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-332277) 16777216, degreeTerms% "15095 1;15098 -\
    1;31048 -1;33814 -1;34235 -1;36577 -1;39100 -1;41457 -1;41999 -1;42763 -1;44180 -1;45284 -1;45\
    492 -1;46021 -1;45548 -1;46031 -1;46591 -1;46846 -1;40039 -1;42324 -1;42614 -1;43258 -1;46224 \
    -1;46566 -1;46721 -1;47032 -1;46631 -1;47348 -1;47415 -1;47499 -1;47424 -1;47502 -1;47547 -1;4\
    7602 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15098 B17280.49;31048 B17280.33;33814 B17280.34;34235 B17280.5;36577 B17280.6;39100 B17280.35;\
    41457 B17280.36;41999 B17280.7;42763 B17280.8;44180 B17280.65;45284 B17280.85;45492 B17280.13;\
    46021 B17280.14;45548 B17280.39;46031 B17280.40;46591 B17280.62;46846 B17280.16;40039 B17280.4\
    1;42324 B17280.69;42614 B17280.21;43258 B17280.22;46224 B17280.43;46566 B17280.44;46721 B17280\
    .23;47032 B17280.24;46631 B17280.66;47348 B17280.74;47415 B17280.29;47499 B17280.30;47424 B172\
    80.47;47502 B17280.48;47547 B17280.31;47602 B17280.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15095 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-25257) 1048576, degreeTerms% "15095 1;1509\
    7 -1;31030 -1;33804 -1;39038 -1;41445 -1;34259 -1;36581 -1;42018 -1;42774 -1;44180 -1;4528\
    4 -1;45492 -1;46021 -1;45548 -1;46031 -1;46591 -1;46846 -1;40018 -1;42314 -1;46201 -1;4655\
    1 -1;42631 -1;43262 -1;46761 -1;47037 -1;46631 -1;47348 -1;47415 -1;47499 -1;47424 -1;4750\
    2 -1;47547 -1;47602 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15097 B17280.49;31030 B17280.67;33804 B17280.60;39038 B17280.9;41445 B17280.72;34259 B172\
      80.64;36581 B17280.61;42018 B17280.11;42774 B17280.12;44180 B17280.65;45284 B17280.85;45\
      492 B17280.13;46021 B17280.14;45548 B17280.39;46031 B17280.40;46591 B17280.62;46846 B172\
      80.16;40018 B17280.54;42314 B17280.70;46201 B17280.25;46551 B17280.73;42631 B17280.56;43\
      262 B17280.57;46761 B17280.27;47037 B17280.28;46631 B17280.66;47348 B17280.74;47415 B172\
      80.29;47499 B17280.30;47424 B17280.47;47502 B17280.48;47547 B17280.31;47602 B17280.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15095 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1347339) 67108864, degreeTerms% "15095 1;15\
    096 -1;36861 -1;37493 -1;39390 -1;41817 -1;39434 -1;41831 -1;45388 -1;46085 -1;40039 -1;42\
    324 -1;42614 -1;43258 -1;46224 -1;46566 -1;46721 -1;47032 -1;40018 -1;42314 -1;46201 -1;46\
    551 -1;42631 -1;43262 -1;46761 -1;47037 -1;46631 -1;47348 -1;47415 -1;47499 -1;47424 -1;47\
    502 -1;47547 -1;47602 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15096 B17280.49;36861 B17280.50;37493 B17280.51;39390 B17280.17;41817 B17280.18;39434 B17280.5\
    2;41831 B17280.53;45388 B17280.19;46085 B17280.20;40039 B17280.41;42324 B17280.69;42614 B17280\
    .21;43258 B17280.22;46224 B17280.43;46566 B17280.44;46721 B17280.23;47032 B17280.24;40018 B172\
    80.54;42314 B17280.70;46201 B17280.25;46551 B17280.73;42631 B17280.56;43262 B17280.57;46761 B1\
    7280.27;47037 B17280.28;46631 B17280.66;47348 B17280.74;47415 B17280.29;47499 B17280.30;47424 \
    B17280.47;47502 B17280.48;47547 B17280.31;47602 B17280.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15102 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1230493) 67108864, degreeTerms% "15102 1;15\
    108 -1;26424 -1;30221 -1;30233 -1;36379 -1;33825 -1;36569 -1;41459 -1;42764 -1;33830 -1;41\
    449 -1;36586 -1;42779 -1;45292 -1;46024 -1;46033 -1;46847 -1;37477 -1;41797 -1;41823 -1;46\
    075 -1;42325 -1;43242 -1;46558 -1;47024 -1;42328 -1;46570 -1;43267 -1;47046 -1;47346 -1;47\
    489 -1;47503 -1;47603 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15108 B17280.49;26424 B17280.58;30221 B17280.2;30233 B17280.59;36379 B17280.4;33825 B17280.34;\
    36569 B17280.6;41459 B17280.36;42764 B17280.8;33830 B17280.60;41449 B17280.72;36586 B17280.61;\
    42779 B17280.12;45292 B17280.38;46024 B17280.14;46033 B17280.40;46847 B17280.16;37477 B17280.5\
    1;41797 B17280.18;41823 B17280.53;46075 B17280.20;42325 B17280.42;43242 B17280.22;46558 B17280\
    .44;47024 B17280.24;42328 B17280.70;46570 B17280.73;43267 B17280.57;47046 B17280.28;47346 B172\
    80.86;47489 B17280.30;47503 B17280.76;47603 B17280.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15102 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-894197) 33554432, degreeTerms% "15102 1;15107 -\
    1;27151 -1;30221 -1;34005 -1;36379 -1;34220 -1;36569 -1;42001 -1;42764 -1;39068 -1;41449 -1;42\
    026 -1;42779 -1;45506 -1;46024 -1;46594 -1;46847 -1;39345 -1;41797 -1;45356 -1;46075 -1;42574 \
    -1;43242 -1;46702 -1;47024 -1;46225 -1;46570 -1;46777 -1;47046 -1;47389 -1;47489 -1;47548 -1;4\
    7603 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15107 B17280.49;27151 B17280.1;30221 B17280.2;34005 B17280.3;36379 B17280.4;34220 B17280.5;365\
    69 B17280.6;42001 B17280.87;42764 B17280.8;39068 B17280.9;41449 B17280.72;42026 B17280.11;4277\
    9 B17280.12;45506 B17280.13;46024 B17280.14;46594 B17280.88;46847 B17280.16;39345 B17280.17;41\
    797 B17280.18;45356 B17280.19;46075 B17280.20;42574 B17280.21;43242 B17280.22;46702 B17280.23;\
    47024 B17280.24;46225 B17280.25;46570 B17280.73;46777 B17280.27;47046 B17280.28;47389 B17280.2\
    9;47489 B17280.30;47548 B17280.31;47603 B17280.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15102 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-58905) 4194304, degreeTerms% "15102 1;1510\
    6 -1;27193 -1;30233 -1;34005 -1;36379 -1;39122 -1;41459 -1;42001 -1;42764 -1;34285 -1;3658\
    6 -1;42026 -1;42779 -1;45551 -1;46033 -1;46594 -1;46847 -1;39408 -1;41823 -1;45356 -1;4607\
    5 -1;46252 -1;46558 -1;46702 -1;47024 -1;42662 -1;43267 -1;46777 -1;47046 -1;47431 -1;4750\
    3 -1;47548 -1;47603 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15106 B17280.49;27193 B17280.63;30233 B17280.59;34005 B17280.3;36379 B17280.4;39122 B1728\
      0.35;41459 B17280.36;42001 B17280.87;42764 B17280.8;34285 B17280.64;36586 B17280.61;4202\
      6 B17280.11;42779 B17280.12;45551 B17280.39;46033 B17280.40;46594 B17280.88;46847 B17280\
      .16;39408 B17280.52;41823 B17280.53;45356 B17280.19;46075 B17280.20;46252 B17280.75;4655\
      8 B17280.44;46702 B17280.23;47024 B17280.24;42662 B17280.56;43267 B17280.57;46777 B17280\
      .27;47046 B17280.28;47431 B17280.89;47503 B17280.76;47548 B17280.31;47603 B17280.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15102 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-837891) 33554432, degreeTerms% "15102 1;15105 -\
    1;31089 -1;33825 -1;34220 -1;36569 -1;39122 -1;41459 -1;42001 -1;42764 -1;44227 -1;45292 -1;45\
    506 -1;46024 -1;45551 -1;46033 -1;46594 -1;46847 -1;40059 -1;42325 -1;42574 -1;43242 -1;46252 \
    -1;46558 -1;46702 -1;47024 -1;46609 -1;47346 -1;47389 -1;47489 -1;47431 -1;47503 -1;47548 -1;4\
    7603 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15105 B17280.49;31089 B17280.33;33825 B17280.34;34220 B17280.5;36569 B17280.6;39122 B1728\
      0.35;41459 B17280.36;42001 B17280.87;42764 B17280.8;44227 B17280.37;45292 B17280.38;4550\
      6 B17280.13;46024 B17280.14;45551 B17280.39;46033 B17280.40;46594 B17280.88;46847 B17280\
      .16;40059 B17280.41;42325 B17280.42;42574 B17280.21;43242 B17280.22;46252 B17280.75;4655\
      8 B17280.44;46702 B17280.23;47024 B17280.24;46609 B17280.45;47346 B17280.86;47389 B17280\
      .29;47489 B17280.30;47431 B17280.89;47503 B17280.76;47548 B17280.31;47603 B17280.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15102 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-744775) 33554432, degreeTerms% "15102 1;15104 -\
    1;31094 -1;33830 -1;39068 -1;41449 -1;34285 -1;36586 -1;42026 -1;42779 -1;44227 -1;45292 -1;45\
    506 -1;46024 -1;45551 -1;46033 -1;46594 -1;46847 -1;40067 -1;42328 -1;46225 -1;46570 -1;42662 \
    -1;43267 -1;46777 -1;47046 -1;46609 -1;47346 -1;47389 -1;47489 -1;47431 -1;47503 -1;47548 -1;4\
    7603 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15104 B17280.49;31094 B17280.67;33830 B17280.60;39068 B17280.9;41449 B17280.72;34285 B172\
      80.64;36586 B17280.61;42026 B17280.11;42779 B17280.12;44227 B17280.37;45292 B17280.38;45\
      506 B17280.13;46024 B17280.14;45551 B17280.39;46033 B17280.40;46594 B17280.88;46847 B172\
      80.16;40067 B17280.54;42328 B17280.70;46225 B17280.25;46570 B17280.73;42662 B17280.56;43\
      267 B17280.57;46777 B17280.27;47046 B17280.28;46609 B17280.45;47346 B17280.86;47389 B172\
      80.29;47489 B17280.30;47431 B17280.89;47503 B17280.76;47548 B17280.31;47603 B17280.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15102 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-736181) 67108864, degreeTerms% "15102 1;15103 -\
    1;36825 -1;37477 -1;39345 -1;41797 -1;39408 -1;41823 -1;45356 -1;46075 -1;40059 -1;42325 -1;42\
    574 -1;43242 -1;46252 -1;46558 -1;46702 -1;47024 -1;40067 -1;42328 -1;46225 -1;46570 -1;42662 \
    -1;43267 -1;46777 -1;47046 -1;46609 -1;47346 -1;47389 -1;47489 -1;47431 -1;47503 -1;47548 -1;4\
    7603 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15103 B17280.49;36825 B17280.50;37477 B17280.51;39345 B17280.17;41797 B17280.18;39408 B17280.5\
    2;41823 B17280.53;45356 B17280.19;46075 B17280.20;40059 B17280.41;42325 B17280.42;42574 B17280\
    .21;43242 B17280.22;46252 B17280.75;46558 B17280.44;46702 B17280.23;47024 B17280.24;40067 B172\
    80.54;42328 B17280.70;46225 B17280.25;46570 B17280.73;42662 B17280.56;43267 B17280.57;46777 B1\
    7280.27;47046 B17280.28;46609 B17280.45;47346 B17280.86;47389 B17280.29;47489 B17280.30;47431 \
    B17280.89;47503 B17280.76;47548 B17280.31;47603 B17280.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15109 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-156135) 67108864, degreeTerms% "15109 1;15113 \
    -1;26425 -1;30224 -2;36381 -1;33827 -2;36573 -2;41454 -2;42767 -2;45293 -1;46026 -2;46848 -1;3\
    7478 -1;41801 -2;46080 -1;42326 -2;43247 -2;46563 -2;47029 -2;47347 -1;47495 -2;47604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15113 B17280.49;26425 B17280.58;30224 B17280.2;30224 B17280.59;36381 B17280.4;33827 B17280.34;\
    36573 B17280.6;41454 B17280.77;42767 B17280.8;33827 B17280.60;41454 B17280.72;36573 B17280.61;\
    42767 B17280.12;45293 B17280.38;46026 B17280.14;46026 B17280.40;46848 B17280.16;37478 B17280.5\
    1;41801 B17280.18;41801 B17280.53;46080 B17280.20;42326 B17280.69;43247 B17280.22;46563 B17280\
    .44;47029 B17280.24;42326 B17280.70;46563 B17280.26;43247 B17280.57;47029 B17280.28;47347 B172\
    80.86;47495 B17280.30;47495 B17280.48;47604 B17280.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15109 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-136415) 8388608, degreeTerms% "15109 1;15112 -\
    1;27158 -1;30224 -1;34007 -1;36381 -1;34230 -1;36573 -1;42005 -2;42767 -2;39077 -1;41454 -1;45\
    512 -1;46026 -1;46595 -1;46848 -1;39351 -1;41801 -1;45360 -1;46080 -1;42585 -1;43247 -1;46712 \
    -2;47029 -2;46230 -1;46563 -1;47400 -1;47495 -1;47549 -1;47604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15112 B17280.0;27158 B17280.1;30224 B17280.2;34007 B17280.3;36381 B17280.4;34230 B17280.5;3657\
    3 B17280.6;42005 B17280.7;42767 B17280.8;39077 B17280.9;41454 B17280.72;42005 B17280.11;42767 \
    B17280.12;45512 B17280.13;46026 B17280.14;46595 B17280.15;46848 B17280.16;39351 B17280.17;4180\
    1 B17280.18;45360 B17280.19;46080 B17280.20;42585 B17280.21;43247 B17280.22;46712 B17280.23;47\
    029 B17280.24;46230 B17280.25;46563 B17280.26;46712 B17280.27;47029 B17280.28;47400 B17280.29;\
    47495 B17280.30;47549 B17280.31;47604 B17280.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15109 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-136415) 8388608, degreeTerms% "15109 1;15112 -\
    1;27158 -1;30224 -1;34007 -1;36381 -1;39077 -1;41454 -1;42005 -2;42767 -2;34230 -1;36573 -1;45\
    512 -1;46026 -1;46595 -1;46848 -1;39351 -1;41801 -1;45360 -1;46080 -1;46230 -1;46563 -1;46712 \
    -2;47029 -2;42585 -1;43247 -1;47400 -1;47495 -1;47549 -1;47604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15112 B17280.0;27158 B17280.1;30224 B17280.2;34007 B17280.3;36381 B17280.4;34230 B17280.5;3657\
    3 B17280.6;42005 B17280.7;42767 B17280.8;39077 B17280.9;41454 B17280.72;42005 B17280.11;42767 \
    B17280.12;45512 B17280.13;46026 B17280.14;46595 B17280.15;46848 B17280.16;39351 B17280.17;4180\
    1 B17280.18;45360 B17280.19;46080 B17280.20;42585 B17280.21;43247 B17280.22;46712 B17280.23;47\
    029 B17280.24;46230 B17280.25;46563 B17280.26;46712 B17280.27;47029 B17280.28;47400 B17280.29;\
    47495 B17280.30;47549 B17280.31;47604 B17280.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15109 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-676341) 67108864, degreeTerms% "15109 1;15111 \
    -1;31091 -1;33827 -1;34230 -1;36573 -1;39077 -1;41454 -1;42005 -1;42767 -1;44228 -1;45293 -1;4\
    5512 -2;46026 -2;46595 -1;46848 -1;40060 -1;42326 -1;42585 -1;43247 -1;46230 -1;46563 -1;4671\
    2 -1;47029 -1;46610 -1;47347 -1;47400 -2;47495 -2;47549 -1;47604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15111 B17280.0;31091 B17280.33;33827 B17280.34;34230 B17280.5;36573 B17280.6;39077 B17280\
      .35;41454 B17280.77;42005 B17280.7;42767 B17280.8;44228 B17280.37;45293 B17280.38;45512 \
      B17280.13;46026 B17280.14;45512 B17280.39;46026 B17280.40;46595 B17280.15;46848 B17280.1\
      6;40060 B17280.41;42326 B17280.69;42585 B17280.21;43247 B17280.22;46230 B17280.43;46563 \
      B17280.44;46712 B17280.23;47029 B17280.24;46610 B17280.45;47347 B17280.86;47400 B17280.2\
      9;47495 B17280.30;47400 B17280.47;47495 B17280.48;47549 B17280.31;47604 B17280.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15109 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-676341) 67108864, degreeTerms% "15109 1;15111 \
    -1;31091 -1;33827 -1;39077 -1;41454 -1;34230 -1;36573 -1;42005 -1;42767 -1;44228 -1;45293 -1;4\
    5512 -2;46026 -2;46595 -1;46848 -1;40060 -1;42326 -1;46230 -1;46563 -1;42585 -1;43247 -1;4671\
    2 -1;47029 -1;46610 -1;47347 -1;47400 -2;47495 -2;47549 -1;47604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15111 B17280.0;31091 B17280.33;33827 B17280.34;34230 B17280.5;36573 B17280.6;39077 B17280\
      .35;41454 B17280.77;42005 B17280.7;42767 B17280.8;44228 B17280.37;45293 B17280.38;45512 \
      B17280.13;46026 B17280.14;45512 B17280.39;46026 B17280.40;46595 B17280.15;46848 B17280.1\
      6;40060 B17280.41;42326 B17280.69;42585 B17280.21;43247 B17280.22;46230 B17280.43;46563 \
      B17280.44;46712 B17280.23;47029 B17280.24;46610 B17280.45;47347 B17280.86;47400 B17280.2\
      9;47495 B17280.30;47400 B17280.47;47495 B17280.48;47549 B17280.31;47604 B17280.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15109 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-53385) 33554432, degreeTerms% "15109 1;15110 -\
    1;36826 -1;37478 -1;39351 -2;41801 -2;45360 -1;46080 -1;40060 -2;42326 -2;42585 -2;43247 -2;46\
    230 -2;46563 -2;46712 -2;47029 -2;46610 -1;47347 -1;47400 -2;47495 -2;47549 -1;47604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15110 B17280.49;36826 B17280.50;37478 B17280.51;39351 B17280.17;41801 B17280.18;39351 B17280.5\
    2;41801 B17280.53;45360 B17280.19;46080 B17280.20;40060 B17280.41;42326 B17280.69;42585 B17280\
    .21;43247 B17280.22;46230 B17280.43;46563 B17280.44;46712 B17280.23;47029 B17280.24;40060 B172\
    80.54;42326 B17280.70;46230 B17280.25;46563 B17280.26;42585 B17280.56;43247 B17280.57;46712 B1\
    7280.27;47029 B17280.28;46610 B17280.45;47347 B17280.86;47400 B17280.29;47495 B17280.30;47400 \
    B17280.47;47495 B17280.48;47549 B17280.31;47604 B17280.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17328
end
end

/- ENReplay.Batches.Degree.B0271 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17344


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15114 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-558561) 33554432, degreeTerms% "15114 1;15120 -\
    1;26426 -1;30225 -1;30234 -1;36383 -1;33813 -1;36572 -1;41458 -1;42769 -1;33815 -1;41451 -1;36\
    585 -1;42781 -1;45287 -1;46027 -1;46034 -1;46851 -1;37483 -1;41804 -1;41826 -1;46079 -1;42320 \
    -1;43246 -1;46561 -1;47027 -1;42321 -1;46567 -1;43266 -1;47043 -1;47349 -1;47494 -1;47504 -1;4\
    7605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15120 B17280.49;26426 B17280.58;30225 B17280.2;30234 B17280.59;36383 B17280.4;33813 B17280.34;\
    36572 B17280.6;41458 B17280.77;42769 B17280.8;33815 B17280.60;41451 B17280.72;36585 B17280.61;\
    42781 B17280.12;45287 B17280.90;46027 B17280.14;46034 B17280.40;46851 B17280.16;37483 B17280.5\
    1;41804 B17280.18;41826 B17280.53;46079 B17280.20;42320 B17280.69;43246 B17280.22;46561 B17280\
    .44;47027 B17280.24;42321 B17280.70;46567 B17280.73;43266 B17280.57;47043 B17280.28;47349 B172\
    80.86;47494 B17280.30;47504 B17280.48;47605 B17280.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15114 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-881595) 67108864, degreeTerms% "15114 1;15119 -\
    1;27159 -1;30225 -1;34012 -1;36383 -1;34225 -1;36572 -1;42006 -1;42769 -1;39071 -1;41451 -1;42\
    028 -1;42781 -1;45513 -1;46027 -1;46596 -1;46851 -1;39357 -1;41804 -1;45368 -1;46079 -1;42581 \
    -1;43246 -1;46710 -1;47027 -1;46215 -1;46567 -1;46772 -1;47043 -1;47397 -1;47494 -1;47550 -1;4\
    7605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15119 B17280.49;27159 B17280.1;30225 B17280.2;34012 B17280.3;36383 B17280.4;34225 B17280.5;365\
    72 B17280.6;42006 B17280.7;42769 B17280.8;39071 B17280.9;41451 B17280.72;42028 B17280.11;4278\
    1 B17280.12;45513 B17280.13;46027 B17280.14;46596 B17280.62;46851 B17280.16;39357 B17280.17;41\
    804 B17280.18;45368 B17280.19;46079 B17280.20;42581 B17280.21;43246 B17280.22;46710 B17280.23;\
    47027 B17280.24;46215 B17280.25;46567 B17280.73;46772 B17280.27;47043 B17280.28;47397 B17280.2\
    9;47494 B17280.30;47550 B17280.31;47605 B17280.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15114 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-113491) 8388608, degreeTerms% "15114 1;1511\
    8 -1;27194 -1;30234 -1;34012 -1;36383 -1;39101 -1;41458 -1;42006 -1;42769 -1;34270 -1;3658\
    5 -1;42028 -1;42781 -1;45552 -1;46034 -1;46596 -1;46851 -1;39414 -1;41826 -1;45368 -1;4607\
    9 -1;46220 -1;46561 -1;46710 -1;47027 -1;42648 -1;43266 -1;46772 -1;47043 -1;47430 -1;4750\
    4 -1;47550 -1;47605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15118 B17280.49;27194 B17280.63;30234 B17280.59;34012 B17280.3;36383 B17280.4;39101 B17280.35;\
    41458 B17280.77;42006 B17280.7;42769 B17280.8;34270 B17280.64;36585 B17280.61;42028 B17280.11;\
    42781 B17280.12;45552 B17280.39;46034 B17280.40;46596 B17280.62;46851 B17280.16;39414 B17280.5\
    2;41826 B17280.53;45368 B17280.19;46079 B17280.20;46220 B17280.43;46561 B17280.44;46710 B17280\
    .23;47027 B17280.24;42648 B17280.56;43266 B17280.57;46772 B17280.27;47043 B17280.28;47430 B172\
    80.47;47504 B17280.48;47550 B17280.31;47605 B17280.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15114 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-506261) 33554432, degreeTerms% "15114 1;15117 -\
    1;31047 -1;33813 -1;34225 -1;36572 -1;39101 -1;41458 -1;42006 -1;42769 -1;44185 -1;45287 -1;45\
    513 -1;46027 -1;45552 -1;46034 -1;46596 -1;46851 -1;40032 -1;42320 -1;42581 -1;43246 -1;46220 \
    -1;46561 -1;46710 -1;47027 -1;46612 -1;47349 -1;47397 -1;47494 -1;47430 -1;47504 -1;47550 -1;4\
    7605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15117 B17280.49;31047 B17280.33;33813 B17280.34;34225 B17280.5;36572 B17280.6;39101 B17280.35;\
    41458 B17280.77;42006 B17280.7;42769 B17280.8;44185 B17280.37;45287 B17280.90;45513 B17280.13;\
    46027 B17280.14;45552 B17280.39;46034 B17280.40;46596 B17280.62;46851 B17280.16;40032 B17280.4\
    1;42320 B17280.69;42581 B17280.21;43246 B17280.22;46220 B17280.43;46561 B17280.44;46710 B17280\
    .23;47027 B17280.24;46612 B17280.45;47349 B17280.86;47397 B17280.29;47494 B17280.30;47430 B172\
    80.47;47504 B17280.48;47550 B17280.31;47605 B17280.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15114 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-126299) 16777216, degreeTerms% "15114 1;15116 -\
    1;31049 -1;33815 -1;39071 -1;41451 -1;34270 -1;36585 -1;42028 -1;42781 -1;44185 -1;45287 -1;45\
    513 -1;46027 -1;45552 -1;46034 -1;46596 -1;46851 -1;40033 -1;42321 -1;46215 -1;46567 -1;42648 \
    -1;43266 -1;46772 -1;47043 -1;46612 -1;47349 -1;47397 -1;47494 -1;47430 -1;47504 -1;47550 -1;4\
    7605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15116 B17280.49;31049 B17280.67;33815 B17280.60;39071 B17280.9;41451 B17280.72;34270 B172\
      80.64;36585 B17280.61;42028 B17280.11;42781 B17280.12;44185 B17280.37;45287 B17280.90;45\
      513 B17280.13;46027 B17280.14;45552 B17280.39;46034 B17280.40;46596 B17280.62;46851 B172\
      80.16;40033 B17280.54;42321 B17280.70;46215 B17280.25;46567 B17280.73;42648 B17280.56;43\
      266 B17280.57;46772 B17280.27;47043 B17280.28;46612 B17280.45;47349 B17280.86;47397 B172\
      80.29;47494 B17280.30;47430 B17280.47;47504 B17280.48;47550 B17280.31;47605 B17280.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15114 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-506183) 33554432, degreeTerms% "15114 1;15115 -\
    1;36835 -1;37483 -1;39357 -1;41804 -1;39414 -1;41826 -1;45368 -1;46079 -1;40032 -1;42320 -1;42\
    581 -1;43246 -1;46220 -1;46561 -1;46710 -1;47027 -1;40033 -1;42321 -1;46215 -1;46567 -1;42648 \
    -1;43266 -1;46772 -1;47043 -1;46612 -1;47349 -1;47397 -1;47494 -1;47430 -1;47504 -1;47550 -1;4\
    7605 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15115 B17280.49;36835 B17280.50;37483 B17280.51;39357 B17280.17;41804 B17280.18;39414 B17280.5\
    2;41826 B17280.53;45368 B17280.19;46079 B17280.20;40032 B17280.41;42320 B17280.69;42581 B17280\
    .21;43246 B17280.22;46220 B17280.43;46561 B17280.44;46710 B17280.23;47027 B17280.24;40033 B172\
    80.54;42321 B17280.70;46215 B17280.25;46567 B17280.73;42648 B17280.56;43266 B17280.57;46772 B1\
    7280.27;47043 B17280.28;46612 B17280.45;47349 B17280.86;47397 B17280.29;47494 B17280.30;47430 \
    B17280.47;47504 B17280.48;47550 B17280.31;47605 B17280.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15121 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-556279) 67108864, degreeTerms% "15121 1;15125 -\
    1;26427 -1;30235 -2;36384 -1;33810 -2;36583 -2;41455 -2;42784 -2;45283 -1;46036 -2;46855 -1;37\
    494 -1;41832 -2;46087 -1;42318 -2;43265 -2;46565 -2;47041 -2;47346 -1;47503 -2;47606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15125 B17280.49;26427 B17280.58;30235 B17280.2;30235 B17280.59;36384 B17280.4;33810 B17280.34;\
    36583 B17280.6;41455 B17280.77;42784 B17280.8;33810 B17280.60;41455 B17280.72;36583 B17280.61;\
    42784 B17280.12;45283 B17280.90;46036 B17280.14;46036 B17280.40;46855 B17280.16;37494 B17280.5\
    1;41832 B17280.18;41832 B17280.53;46087 B17280.20;42318 B17280.69;43265 B17280.22;46565 B17280\
    .78;47041 B17280.24;42318 B17280.70;46565 B17280.73;43265 B17280.57;47041 B17280.28;47346 B172\
    80.71;47503 B17280.30;47503 B17280.48;47606 B17280.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15121 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-344447) 33554432, degreeTerms% "15121 1;15124 -\
    1;27195 -1;30235 -1;34025 -1;36384 -1;34265 -1;36583 -1;42030 -2;42784 -2;39095 -1;41455 -1;45\
    555 -1;46036 -1;46598 -1;46855 -1;39435 -1;41832 -1;45406 -1;46087 -1;42644 -1;43265 -1;46770 \
    -2;47041 -2;46213 -1;46565 -1;47428 -1;47503 -1;47551 -1;47606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15124 B17280.0;27195 B17280.1;30235 B17280.2;34025 B17280.3;36384 B17280.4;34265 B17280.5;3658\
    3 B17280.6;42030 B17280.7;42784 B17280.8;39095 B17280.9;41455 B17280.72;42030 B17280.11;42784 \
    B17280.12;45555 B17280.13;46036 B17280.14;46598 B17280.15;46855 B17280.16;39435 B17280.17;4183\
    2 B17280.18;45406 B17280.19;46087 B17280.20;42644 B17280.21;43265 B17280.22;46770 B17280.23;47\
    041 B17280.24;46213 B17280.25;46565 B17280.73;46770 B17280.27;47041 B17280.28;47428 B17280.29;\
    47503 B17280.30;47551 B17280.31;47606 B17280.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15121 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-344447) 33554432, degreeTerms% "15121 1;15124 -\
    1;27195 -1;30235 -1;34025 -1;36384 -1;39095 -1;41455 -1;42030 -2;42784 -2;34265 -1;36583 -1;45\
    555 -1;46036 -1;46598 -1;46855 -1;39435 -1;41832 -1;45406 -1;46087 -1;46213 -1;46565 -1;46770 \
    -2;47041 -2;42644 -1;43265 -1;47428 -1;47503 -1;47551 -1;47606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15124 B17280.0;27195 B17280.1;30235 B17280.2;34025 B17280.3;36384 B17280.4;34265 B17280.5;3658\
    3 B17280.6;42030 B17280.7;42784 B17280.8;39095 B17280.9;41455 B17280.72;42030 B17280.11;42784 \
    B17280.12;45555 B17280.13;46036 B17280.14;46598 B17280.15;46855 B17280.16;39435 B17280.17;4183\
    2 B17280.18;45406 B17280.19;46087 B17280.20;42644 B17280.21;43265 B17280.22;46770 B17280.23;47\
    041 B17280.24;46213 B17280.25;46565 B17280.73;46770 B17280.27;47041 B17280.28;47428 B17280.29;\
    47503 B17280.30;47551 B17280.31;47606 B17280.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15121 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-422735) 67108864, degreeTerms% "15121 1;15123 -\
    1;31040 -1;33810 -1;34265 -1;36583 -1;39095 -1;41455 -1;42030 -1;42784 -1;44178 -1;45283 -1;45\
    555 -2;46036 -2;46598 -1;46855 -1;40029 -1;42318 -1;42644 -1;43265 -1;46213 -1;46565 -1;46770 \
    -1;47041 -1;46629 -1;47346 -1;47428 -2;47503 -2;47551 -1;47606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15123 B17280.0;31040 B17280.33;33810 B17280.34;34265 B17280.5;36583 B17280.6;39095 B17280\
      .35;41455 B17280.77;42030 B17280.7;42784 B17280.8;44178 B17280.37;45283 B17280.90;45555 \
      B17280.13;46036 B17280.14;45555 B17280.39;46036 B17280.40;46598 B17280.15;46855 B17280.1\
      6;40029 B17280.41;42318 B17280.69;42644 B17280.21;43265 B17280.22;46213 B17280.43;46565 \
      B17280.78;46770 B17280.23;47041 B17280.24;46629 B17280.45;47346 B17280.71;47428 B17280.2\
      9;47503 B17280.30;47428 B17280.47;47503 B17280.48;47551 B17280.31;47606 B17280.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15121 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-422735) 67108864, degreeTerms% "15121 1;15123 \
    -1;31040 -1;33810 -1;39095 -1;41455 -1;34265 -1;36583 -1;42030 -1;42784 -1;44178 -1;45283 -1;4\
    5555 -2;46036 -2;46598 -1;46855 -1;40029 -1;42318 -1;46213 -1;46565 -1;42644 -1;43265 -1;4677\
    0 -1;47041 -1;46629 -1;47346 -1;47428 -2;47503 -2;47551 -1;47606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15123 B17280.0;31040 B17280.33;33810 B17280.34;34265 B17280.5;36583 B17280.6;39095 B17280\
      .35;41455 B17280.77;42030 B17280.7;42784 B17280.8;44178 B17280.37;45283 B17280.90;45555 \
      B17280.13;46036 B17280.14;45555 B17280.39;46036 B17280.40;46598 B17280.15;46855 B17280.1\
      6;40029 B17280.41;42318 B17280.69;42644 B17280.21;43265 B17280.22;46213 B17280.43;46565 \
      B17280.78;46770 B17280.23;47041 B17280.24;46629 B17280.45;47346 B17280.71;47428 B17280.2\
      9;47503 B17280.30;47428 B17280.47;47503 B17280.48;47551 B17280.31;47606 B17280.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15121 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-401299) 33554432, degreeTerms% "15121 1;15122 \
    -1;36862 -1;37494 -1;39435 -2;41832 -2;45406 -1;46087 -1;40029 -2;42318 -2;42644 -2;43265 -2;4\
    6213 -2;46565 -2;46770 -2;47041 -2;46629 -1;47346 -1;47428 -2;47503 -2;47551 -1;47606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15122 B17280.49;36862 B17280.50;37494 B17280.51;39435 B17280.17;41832 B17280.18;39435 B17280.5\
    2;41832 B17280.53;45406 B17280.19;46087 B17280.20;40029 B17280.41;42318 B17280.69;42644 B17280\
    .21;43265 B17280.22;46213 B17280.43;46565 B17280.78;46770 B17280.23;47041 B17280.24;40029 B172\
    80.54;42318 B17280.70;46213 B17280.25;46565 B17280.73;42644 B17280.56;43265 B17280.57;46770 B1\
    7280.27;47041 B17280.28;46629 B17280.45;47346 B17280.71;47428 B17280.29;47503 B17280.30;47428 \
    B17280.47;47503 B17280.48;47551 B17280.31;47606 B17280.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15126 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1460343) 67108864, degreeTerms% "15126 1;1\
    5132 -1;27196 -1;30236 -1;34104 -1;36587 -1;34117 -1;36598 -1;41975 -1;42785 -1;39527 -1;4\
    1833 -1;42503 -1;43269 -1;45483 -1;46090 -1;46660 -1;47048 -1;39539 -1;41847 -1;45456 -1;4\
    6102 -1;42524 -1;43289 -1;46675 -1;47060 -1;46408 -1;47309 -1;47366 -1;47505 -1;47411 -1;4\
    7521 -1;47614 -1;47686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15132 B17280.91;27196 B17280.92;30236 B17280.93;34104 B17280.94;36587 B17280.95;34117 B17280.9\
    6;36598 B17280.97;41975 B17280.98;42785 B17280.99;39527 B17280.100;41833 B17280.101;42503 B172\
    80.102;43269 B17280.103;45483 B17280.104;46090 B17280.105;46660 B17280.106;47048 B17280.107;39\
    539 B17280.108;41847 B17280.109;45456 B17280.110;46102 B17280.111;42524 B17280.112;43289 B1728\
    0.113;46675 B17280.114;47060 B17280.115;46408 B17280.116;47309 B17280.117;47366 B17280.118;475\
    05 B17280.119;47411 B17280.120;47521 B17280.121;47614 B17280.122;47686 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15126 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-655855) 33554432, degreeTerms% "15126 1;15\
    131 -1;27223 -1;30236 -1;34159 -1;36587 -1;34185 -1;36598 -1;42012 -1;42785 -1;39590 -1;41\
    833 -1;42511 -1;43269 -1;45555 -1;46090 -1;46725 -1;47048 -1;39595 -1;41847 -1;45525 -1;46\
    102 -1;42554 -1;43289 -1;46759 -1;47060 -1;46447 -1;47309 -1;47375 -1;47505 -1;47428 -1;47\
    521 -1;47640 -1;47686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15131 B17280.91;27223 B17280.124;30236 B17280.93;34159 B17280.125;36587 B17280.95;34185 B\
      17280.126;36598 B17280.97;42012 B17280.127;42785 B17280.99;39590 B17280.128;41833 B17280\
      .101;42511 B17280.129;43269 B17280.103;45555 B17280.130;46090 B17280.105;46725 B17280.13\
      1;47048 B17280.107;39595 B17280.132;41847 B17280.109;45525 B17280.133;46102 B17280.111;4\
      2554 B17280.134;43289 B17280.113;46759 B17280.135;47060 B17280.115;46447 B17280.136;4730\
      9 B17280.117;47375 B17280.137;47505 B17280.119;47428 B17280.138;47521 B17280.121;47640 B\
      17280.139;47686 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15126 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1933119) 67108864, degreeTerms% "15126 1;1\
    5130 -1;30585 -1;34104 -1;34159 -1;36587 -1;37576 -1;41975 -1;42012 -1;42785 -1;37696 -1;4\
    2503 -1;42511 -1;43269 -1;42972 -1;46660 -1;46725 -1;47048 -1;40428 -1;45456 -1;45525 -1;4\
    6102 -1;42997 -1;46675 -1;46759 -1;47060 -1;43147 -1;47366 -1;47375 -1;47505 -1;43559 -1;4\
    7614 -1;47640 -1;47686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15130 B17280.91;30585 B17280.140;34104 B17280.94;34159 B17280.125;36587 B17280.95;37576 B\
      17280.141;41975 B17280.98;42012 B17280.127;42785 B17280.99;37696 B17280.142;42503 B17280\
      .102;42511 B17280.129;43269 B17280.103;42972 B17280.143;46660 B17280.106;46725 B17280.13\
      1;47048 B17280.107;40428 B17280.144;45456 B17280.110;45525 B17280.133;46102 B17280.111;4\
      2997 B17280.145;46675 B17280.114;46759 B17280.135;47060 B17280.115;43147 B17280.146;4736\
      6 B17280.118;47375 B17280.137;47505 B17280.119;43559 B17280.147;47614 B17280.122;47640 B\
      17280.139;47686 B17280.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15126 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-569631) 33554432, degreeTerms% "15126 1;15\
    129 -1;30615 -1;34117 -1;34185 -1;36598 -1;37576 -1;41975 -1;42012 -1;42785 -1;40460 -1;45\
    483 -1;45555 -1;46090 -1;42972 -1;46660 -1;46725 -1;47048 -1;37745 -1;42524 -1;42554 -1;43\
    289 -1;42997 -1;46675 -1;46759 -1;47060 -1;43191 -1;47411 -1;47428 -1;47521 -1;43559 -1;47\
    614 -1;47640 -1;47686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15129 B17280.91;30615 B17280.148;34117 B17280.96;34185 B17280.126;36598 B17280.97;37576 B\
      17280.141;41975 B17280.98;42012 B17280.127;42785 B17280.99;40460 B17280.149;45483 B17280\
      .104;45555 B17280.130;46090 B17280.105;42972 B17280.143;46660 B17280.106;46725 B17280.13\
      1;47048 B17280.107;37745 B17280.150;42524 B17280.112;42554 B17280.134;43289 B17280.113;4\
      2997 B17280.145;46675 B17280.114;46759 B17280.135;47060 B17280.115;43191 B17280.151;4741\
      1 B17280.120;47428 B17280.138;47521 B17280.121;43559 B17280.147;47614 B17280.122;47640 B\
      17280.139;47686 B17280.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17360


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15126 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1017607) 67108864, degreeTerms% "15126 1;15\
    128 -1;36888 -1;39527 -1;39590 -1;41833 -1;37696 -1;42503 -1;42511 -1;43269 -1;40460 -1;45\
    483 -1;45555 -1;46090 -1;42972 -1;46660 -1;46725 -1;47048 -1;40652 -1;46408 -1;46447 -1;47\
    309 -1;43147 -1;47366 -1;47375 -1;47505 -1;43191 -1;47411 -1;47428 -1;47521 -1;43559 -1;47\
    614 -1;47640 -1;47686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15128 B17280.91;36888 B17280.152;39527 B17280.100;39590 B17280.128;41833 B17280.101;37696 B172\
    80.142;42503 B17280.102;42511 B17280.129;43269 B17280.103;40460 B17280.149;45483 B17280.104;45\
    555 B17280.130;46090 B17280.105;42972 B17280.143;46660 B17280.106;46725 B17280.131;47048 B1728\
    0.107;40652 B17280.153;46408 B17280.116;46447 B17280.136;47309 B17280.117;43147 B17280.146;473\
    66 B17280.118;47375 B17280.137;47505 B17280.119;43191 B17280.151;47411 B17280.120;47428 B17280\
    .138;47521 B17280.121;43559 B17280.147;47614 B17280.122;47640 B17280.139;47686 B17280.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15126 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1037615) 67108864, degreeTerms% "15126 1;15\
    127 -1;36903 -1;39539 -1;39595 -1;41847 -1;40428 -1;45456 -1;45525 -1;46102 -1;37745 -1;42\
    524 -1;42554 -1;43289 -1;42997 -1;46675 -1;46759 -1;47060 -1;40652 -1;46408 -1;46447 -1;47\
    309 -1;43147 -1;47366 -1;47375 -1;47505 -1;43191 -1;47411 -1;47428 -1;47521 -1;43559 -1;47\
    614 -1;47640 -1;47686 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15127 B17280.91;36903 B17280.154;39539 B17280.108;39595 B17280.132;41847 B17280.109;40428 B172\
    80.144;45456 B17280.110;45525 B17280.133;46102 B17280.111;37745 B17280.150;42524 B17280.112;42\
    554 B17280.134;43289 B17280.113;42997 B17280.145;46675 B17280.114;46759 B17280.135;47060 B1728\
    0.115;40652 B17280.153;46408 B17280.116;46447 B17280.136;47309 B17280.117;43147 B17280.146;473\
    66 B17280.118;47375 B17280.137;47505 B17280.119;43191 B17280.151;47411 B17280.120;47428 B17280\
    .138;47521 B17280.121;43559 B17280.147;47614 B17280.122;47640 B17280.139;47686 B17280.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15133 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (67985) 67108864, degreeTerms% "15133 1;15137 -1;\
    27197 -1;30237 -1;34105 -2;36588 -2;41976 -1;42786 -1;39528 -2;41835 -2;42505 -2;43271 -2;4545\
    8 -2;46091 -2;46661 -2;47049 -2;46409 -1;47311 -1;47370 -2;47508 -2;47615 -1;47687 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15137 B17280.155;27197 B17280.92;30237 B17280.93;34105 B17280.94;36588 B17280.95;34105 B17280.\
    96;36588 B17280.97;41976 B17280.98;42786 B17280.99;39528 B17280.100;41835 B17280.101;42505 B17\
    280.102;43271 B17280.103;45458 B17280.104;46091 B17280.105;46661 B17280.106;47049 B17280.107;3\
    9528 B17280.108;41835 B17280.109;45458 B17280.110;46091 B17280.111;42505 B17280.112;43271 B172\
    80.113;46661 B17280.114;47049 B17280.115;46409 B17280.116;47311 B17280.156;47370 B17280.118;47\
    508 B17280.119;47370 B17280.120;47508 B17280.157;47615 B17280.122;47687 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15133 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-503993) 33554432, degreeTerms% "15133 1;15136 -\
    1;27224 -1;30237 -1;34163 -2;36588 -2;42015 -1;42786 -1;39591 -2;41835 -2;42522 -2;43271 -2;45\
    530 -2;46091 -2;46729 -2;47049 -2;46448 -1;47311 -1;47387 -2;47508 -2;47641 -1;47687 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15136 B17280.155;27224 B17280.124;30237 B17280.93;34163 B17280.125;36588 B17280.95;34163 B1728\
    0.126;36588 B17280.97;42015 B17280.127;42786 B17280.99;39591 B17280.128;41835 B17280.101;4252\
    2 B17280.129;43271 B17280.103;45530 B17280.130;46091 B17280.105;46729 B17280.131;47049 B17280.\
    107;39591 B17280.132;41835 B17280.109;45530 B17280.133;46091 B17280.111;42522 B17280.158;4327\
    1 B17280.113;46729 B17280.135;47049 B17280.115;46448 B17280.136;47311 B17280.156;47387 B17280.\
    137;47508 B17280.119;47387 B17280.159;47508 B17280.157;47641 B17280.139;47687 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15133 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-176159) 33554432, degreeTerms% "15133 1;15135 -\
    1;30590 -1;34105 -1;34163 -1;36588 -1;37580 -1;41976 -1;42015 -1;42786 -1;37705 -1;42505 -1;42\
    522 -1;43271 -1;42976 -2;46661 -2;46729 -2;47049 -2;40435 -1;45458 -1;45530 -1;46091 -1;43157 \
    -1;47370 -1;47387 -1;47508 -1;43561 -1;47615 -1;47641 -1;47687 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15135 B17280.155;30590 B17280.140;34105 B17280.94;34163 B17280.125;36588 B17280.95;37580 B1728\
    0.141;41976 B17280.98;42015 B17280.127;42786 B17280.99;37705 B17280.142;42505 B17280.102;4252\
    2 B17280.129;43271 B17280.103;42976 B17280.143;46661 B17280.106;46729 B17280.131;47049 B17280.\
    107;40435 B17280.144;45458 B17280.110;45530 B17280.133;46091 B17280.111;42976 B17280.145;4666\
    1 B17280.114;46729 B17280.135;47049 B17280.115;43157 B17280.146;47370 B17280.118;47387 B17280.\
    137;47508 B17280.119;43561 B17280.147;47615 B17280.122;47641 B17280.139;47687 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15133 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-176159) 33554432, degreeTerms% "15133 1;15135 -\
    1;30590 -1;34105 -1;34163 -1;36588 -1;37580 -1;41976 -1;42015 -1;42786 -1;40435 -1;45458 -1;45\
    530 -1;46091 -1;42976 -2;46661 -2;46729 -2;47049 -2;37705 -1;42505 -1;42522 -1;43271 -1;43157 \
    -1;47370 -1;47387 -1;47508 -1;43561 -1;47615 -1;47641 -1;47687 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15135 B17280.155;30590 B17280.140;34105 B17280.94;34163 B17280.125;36588 B17280.95;37580 B1728\
    0.141;41976 B17280.98;42015 B17280.127;42786 B17280.99;37705 B17280.142;42505 B17280.102;4252\
    2 B17280.129;43271 B17280.103;42976 B17280.143;46661 B17280.106;46729 B17280.131;47049 B17280.\
    107;40435 B17280.144;45458 B17280.110;45530 B17280.133;46091 B17280.111;42976 B17280.145;4666\
    1 B17280.114;46729 B17280.135;47049 B17280.115;43157 B17280.146;47370 B17280.118;47387 B17280.\
    137;47508 B17280.119;43561 B17280.147;47615 B17280.122;47641 B17280.139;47687 B17280.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15133 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-762103) 67108864, degreeTerms% "15133 1;15134 -\
    1;36892 -1;39528 -1;39591 -1;41835 -1;37705 -1;42505 -1;42522 -1;43271 -1;40435 -1;45458 -1;45\
    530 -1;46091 -1;42976 -1;46661 -1;46729 -1;47049 -1;40654 -1;46409 -1;46448 -1;47311 -1;43157 \
    -2;47370 -2;47387 -2;47508 -2;43561 -1;47615 -1;47641 -1;47687 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15134 B17280.155;36892 B17280.152;39528 B17280.100;39591 B17280.128;41835 B17280.101;37705 B17\
    280.142;42505 B17280.102;42522 B17280.129;43271 B17280.103;40435 B17280.149;45458 B17280.104;4\
    5530 B17280.130;46091 B17280.105;42976 B17280.143;46661 B17280.106;46729 B17280.131;47049 B172\
    80.107;40654 B17280.153;46409 B17280.116;46448 B17280.136;47311 B17280.156;43157 B17280.146;47\
    370 B17280.118;47387 B17280.137;47508 B17280.119;43157 B17280.151;47370 B17280.120;47387 B1728\
    0.159;47508 B17280.157;43561 B17280.147;47615 B17280.122;47641 B17280.139;47687 B17280.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15133 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-762103) 67108864, degreeTerms% "15133 1;15134 -\
    1;36892 -1;39528 -1;39591 -1;41835 -1;40435 -1;45458 -1;45530 -1;46091 -1;37705 -1;42505 -1;42\
    522 -1;43271 -1;42976 -1;46661 -1;46729 -1;47049 -1;40654 -1;46409 -1;46448 -1;47311 -1;43157 \
    -2;47370 -2;47387 -2;47508 -2;43561 -1;47615 -1;47641 -1;47687 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15134 B17280.155;36892 B17280.152;39528 B17280.100;39591 B17280.128;41835 B17280.101;37705 B17\
    280.142;42505 B17280.102;42522 B17280.129;43271 B17280.103;40435 B17280.149;45458 B17280.104;4\
    5530 B17280.130;46091 B17280.105;42976 B17280.143;46661 B17280.106;46729 B17280.131;47049 B172\
    80.107;40654 B17280.153;46409 B17280.116;46448 B17280.136;47311 B17280.156;43157 B17280.146;47\
    370 B17280.118;47387 B17280.137;47508 B17280.119;43157 B17280.151;47370 B17280.120;47387 B1728\
    0.159;47508 B17280.157;43561 B17280.147;47615 B17280.122;47641 B17280.139;47687 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15138 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-734781) 33554432, degreeTerms% "15138 1;15144 -\
    1;27198 -1;30238 -1;34106 -1;36589 -1;34119 -1;36600 -1;41977 -1;42788 -1;39515 -1;41834 -1;42\
    504 -1;43270 -1;45471 -1;46092 -1;46662 -1;47050 -1;39540 -1;41848 -1;45459 -1;46104 -1;42526 \
    -1;43291 -1;46678 -1;47063 -1;46396 -1;47310 -1;47367 -1;47507 -1;47402 -1;47523 -1;47616 -1;4\
    7688 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15144 B17280.91;27198 B17280.92;30238 B17280.93;34106 B17280.94;36589 B17280.95;34119 B17280.9\
    6;36600 B17280.97;41977 B17280.98;42788 B17280.99;39515 B17280.100;41834 B17280.101;42504 B172\
    80.102;43270 B17280.103;45471 B17280.104;46092 B17280.105;46662 B17280.106;47050 B17280.107;39\
    540 B17280.108;41848 B17280.160;45459 B17280.110;46104 B17280.111;42526 B17280.112;43291 B1728\
    0.113;46678 B17280.114;47063 B17280.115;46396 B17280.116;47310 B17280.161;47367 B17280.118;475\
    07 B17280.119;47402 B17280.120;47523 B17280.121;47616 B17280.122;47688 B17280.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15138 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-332111) 16777216, degreeTerms% "15138 1;15143 -\
    1;27225 -1;30238 -1;34164 -1;36589 -1;34187 -1;36600 -1;42018 -1;42788 -1;39572 -1;41834 -1;42\
    519 -1;43270 -1;45548 -1;46092 -1;46730 -1;47050 -1;39596 -1;41848 -1;45531 -1;46104 -1;42555 \
    -1;43291 -1;46761 -1;47063 -1;46432 -1;47310 -1;47383 -1;47507 -1;47424 -1;47523 -1;47642 -1;4\
    7688 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15143 B17280.91;27225 B17280.124;30238 B17280.93;34164 B17280.125;36589 B17280.95;34187 B\
      17280.126;36600 B17280.97;42018 B17280.127;42788 B17280.99;39572 B17280.128;41834 B17280\
      .101;42519 B17280.129;43270 B17280.103;45548 B17280.130;46092 B17280.105;46730 B17280.13\
      1;47050 B17280.107;39596 B17280.132;41848 B17280.160;45531 B17280.133;46104 B17280.111;4\
      2555 B17280.134;43291 B17280.113;46761 B17280.135;47063 B17280.115;46432 B17280.136;4731\
      0 B17280.161;47383 B17280.137;47507 B17280.119;47424 B17280.138;47523 B17280.121;47642 B\
      17280.139;47688 B17280.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15138 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1078935) 67108864, degreeTerms% "15138 1;1\
    5142 -1;30591 -1;34106 -1;34164 -1;36589 -1;37584 -1;41977 -1;42018 -1;42788 -1;37701 -1;4\
    2504 -1;42519 -1;43270 -1;42979 -1;46662 -1;46730 -1;47050 -1;40437 -1;45459 -1;45531 -1;4\
    6104 -1;43003 -1;46678 -1;46761 -1;47063 -1;43151 -1;47367 -1;47383 -1;47507 -1;43563 -1;4\
    7616 -1;47642 -1;47688 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15142 B17280.91;30591 B17280.140;34106 B17280.94;34164 B17280.125;36589 B17280.95;37584 B\
      17280.141;41977 B17280.98;42018 B17280.127;42788 B17280.99;37701 B17280.142;42504 B17280\
      .102;42519 B17280.129;43270 B17280.103;42979 B17280.143;46662 B17280.106;46730 B17280.13\
      1;47050 B17280.107;40437 B17280.144;45459 B17280.110;45531 B17280.133;46104 B17280.111;4\
      3003 B17280.145;46678 B17280.114;46761 B17280.135;47063 B17280.115;43151 B17280.146;4736\
      7 B17280.118;47383 B17280.137;47507 B17280.119;43563 B17280.147;47616 B17280.122;47642 B\
      17280.139;47688 B17280.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15138 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1342319) 67108864, degreeTerms% "15138 1;1\
    5141 -1;30617 -1;34119 -1;34187 -1;36600 -1;37584 -1;41977 -1;42018 -1;42788 -1;40449 -1;4\
    5471 -1;45548 -1;46092 -1;42979 -1;46662 -1;46730 -1;47050 -1;37746 -1;42526 -1;42555 -1;4\
    3291 -1;43003 -1;46678 -1;46761 -1;47063 -1;43187 -1;47402 -1;47424 -1;47523 -1;43563 -1;4\
    7616 -1;47642 -1;47688 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15141 B17280.91;30617 B17280.148;34119 B17280.96;34187 B17280.126;36600 B17280.97;37584 B\
      17280.141;41977 B17280.98;42018 B17280.127;42788 B17280.99;40449 B17280.149;45471 B17280\
      .104;45548 B17280.130;46092 B17280.105;42979 B17280.143;46662 B17280.106;46730 B17280.13\
      1;47050 B17280.107;37746 B17280.150;42526 B17280.112;42555 B17280.134;43291 B17280.113;4\
      3003 B17280.145;46678 B17280.114;46761 B17280.135;47063 B17280.115;43187 B17280.151;4740\
      2 B17280.120;47424 B17280.138;47523 B17280.121;43563 B17280.147;47616 B17280.122;47642 B\
      17280.139;47688 B17280.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15138 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1681269) 67108864, degreeTerms% "15138 1;1\
    5140 -1;36867 -1;39515 -1;39572 -1;41834 -1;37701 -1;42504 -1;42519 -1;43270 -1;40449 -1;4\
    5471 -1;45548 -1;46092 -1;42979 -1;46662 -1;46730 -1;47050 -1;40641 -1;46396 -1;46432 -1;4\
    7310 -1;43151 -1;47367 -1;47383 -1;47507 -1;43187 -1;47402 -1;47424 -1;47523 -1;43563 -1;4\
    7616 -1;47642 -1;47688 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15140 B17280.91;36867 B17280.152;39515 B17280.100;39572 B17280.128;41834 B17280.101;37701 B172\
    80.142;42504 B17280.102;42519 B17280.129;43270 B17280.103;40449 B17280.149;45471 B17280.104;45\
    548 B17280.130;46092 B17280.105;42979 B17280.143;46662 B17280.106;46730 B17280.131;47050 B1728\
    0.107;40641 B17280.153;46396 B17280.116;46432 B17280.136;47310 B17280.161;43151 B17280.146;473\
    67 B17280.118;47383 B17280.137;47507 B17280.119;43187 B17280.151;47402 B17280.120;47424 B17280\
    .138;47523 B17280.121;43563 B17280.147;47616 B17280.122;47642 B17280.139;47688 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15138 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-67271) 4194304, degreeTerms% "15138 1;1513\
    9 -1;36904 -1;39540 -1;39596 -1;41848 -1;40437 -1;45459 -1;45531 -1;46104 -1;37746 -1;4252\
    6 -1;42555 -1;43291 -1;43003 -1;46678 -1;46761 -1;47063 -1;40641 -1;46396 -1;46432 -1;4731\
    0 -1;43151 -1;47367 -1;47383 -1;47507 -1;43187 -1;47402 -1;47424 -1;47523 -1;43563 -1;4761\
    6 -1;47642 -1;47688 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15139 B17280.91;36904 B17280.154;39540 B17280.108;39596 B17280.132;41848 B17280.160;40437 B172\
    80.144;45459 B17280.110;45531 B17280.133;46104 B17280.111;37746 B17280.150;42526 B17280.112;42\
    555 B17280.134;43291 B17280.113;43003 B17280.145;46678 B17280.114;46761 B17280.135;47063 B1728\
    0.115;40641 B17280.153;46396 B17280.116;46432 B17280.136;47310 B17280.161;43151 B17280.146;473\
    67 B17280.118;47383 B17280.137;47507 B17280.119;43187 B17280.151;47402 B17280.120;47424 B17280\
    .138;47523 B17280.121;43563 B17280.147;47616 B17280.122;47642 B17280.139;47688 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15145 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1250609) 67108864, degreeTerms% "15145 1;1\
    5151 -1;27199 -1;30239 -1;34107 -1;36590 -1;34118 -1;36599 -1;41978 -1;42789 -1;39529 -1;4\
    1837 -1;42507 -1;43272 -1;45484 -1;46093 -1;46664 -1;47051 -1;39516 -1;41835 -1;45457 -1;4\
    6103 -1;42512 -1;43281 -1;46676 -1;47062 -1;46397 -1;47311 -1;47369 -1;47509 -1;47378 -1;4\
    7522 -1;47617 -1;47689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15151 B17280.91;27199 B17280.92;30239 B17280.93;34107 B17280.94;36590 B17280.95;34118 B17280.9\
    6;36599 B17280.97;41978 B17280.98;42789 B17280.99;39529 B17280.100;41837 B17280.101;42507 B172\
    80.102;43272 B17280.103;45484 B17280.104;46093 B17280.105;46664 B17280.106;47051 B17280.107;39\
    516 B17280.108;41835 B17280.160;45457 B17280.110;46103 B17280.111;42512 B17280.112;43281 B1728\
    0.113;46676 B17280.114;47062 B17280.115;46397 B17280.162;47311 B17280.163;47369 B17280.118;475\
    09 B17280.119;47378 B17280.120;47522 B17280.157;47617 B17280.122;47689 B17280.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15145 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-419697) 33554432, degreeTerms% "15145 1;15\
    150 -1;27226 -1;30239 -1;34165 -1;36590 -1;34186 -1;36599 -1;42019 -1;42789 -1;39592 -1;41\
    837 -1;42523 -1;43272 -1;45556 -1;46093 -1;46731 -1;47051 -1;39573 -1;41835 -1;45528 -1;46\
    103 -1;42552 -1;43281 -1;46760 -1;47062 -1;46433 -1;47311 -1;47386 -1;47509 -1;47421 -1;47\
    522 -1;47643 -1;47689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15150 B17280.91;27226 B17280.124;30239 B17280.93;34165 B17280.125;36590 B17280.95;34186 B\
      17280.126;36599 B17280.97;42019 B17280.127;42789 B17280.99;39592 B17280.128;41837 B17280\
      .101;42523 B17280.129;43272 B17280.103;45556 B17280.130;46093 B17280.105;46731 B17280.13\
      1;47051 B17280.107;39573 B17280.132;41835 B17280.160;45528 B17280.133;46103 B17280.111;4\
      2552 B17280.134;43281 B17280.113;46760 B17280.135;47062 B17280.115;46433 B17280.164;4731\
      1 B17280.163;47386 B17280.137;47509 B17280.119;47421 B17280.138;47522 B17280.157;47643 B\
      17280.139;47689 B17280.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17376


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15145 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-741657) 67108864, degreeTerms% "15145 1;15149 -\
    1;30592 -1;34107 -1;34165 -1;36590 -1;37585 -1;41978 -1;42019 -1;42789 -1;37706 -1;42507 -1;42\
    523 -1;43272 -1;42982 -1;46664 -1;46731 -1;47051 -1;40431 -1;45457 -1;45528 -1;46103 -1;43000 \
    -1;46676 -1;46760 -1;47062 -1;43154 -1;47369 -1;47386 -1;47509 -1;43565 -1;47617 -1;47643 -1;4\
    7689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15149 B17280.91;30592 B17280.140;34107 B17280.94;34165 B17280.125;36590 B17280.95;37585 B\
      17280.141;41978 B17280.98;42019 B17280.127;42789 B17280.99;37706 B17280.142;42507 B17280\
      .102;42523 B17280.129;43272 B17280.103;42982 B17280.143;46664 B17280.106;46731 B17280.13\
      1;47051 B17280.107;40431 B17280.144;45457 B17280.110;45528 B17280.133;46103 B17280.111;4\
      3000 B17280.145;46676 B17280.114;46760 B17280.135;47062 B17280.115;43154 B17280.146;4736\
      9 B17280.118;47386 B17280.137;47509 B17280.119;43565 B17280.147;47617 B17280.122;47643 B\
      17280.139;47689 B17280.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15145 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-774293) 67108864, degreeTerms% "15145 1;15148 -\
    1;30616 -1;34118 -1;34186 -1;36599 -1;37585 -1;41978 -1;42019 -1;42789 -1;40462 -1;45484 -1;45\
    556 -1;46093 -1;42982 -1;46664 -1;46731 -1;47051 -1;37734 -1;42512 -1;42552 -1;43281 -1;43000 \
    -1;46676 -1;46760 -1;47062 -1;43178 -1;47378 -1;47421 -1;47522 -1;43565 -1;47617 -1;47643 -1;4\
    7689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15148 B17280.91;30616 B17280.148;34118 B17280.96;34186 B17280.126;36599 B17280.97;37585 B\
      17280.141;41978 B17280.98;42019 B17280.127;42789 B17280.99;40462 B17280.149;45484 B17280\
      .104;45556 B17280.130;46093 B17280.105;42982 B17280.143;46664 B17280.106;46731 B17280.13\
      1;47051 B17280.107;37734 B17280.150;42512 B17280.112;42552 B17280.134;43281 B17280.113;4\
      3000 B17280.145;46676 B17280.114;46760 B17280.135;47062 B17280.115;43178 B17280.151;4737\
      8 B17280.120;47421 B17280.138;47522 B17280.157;43565 B17280.147;47617 B17280.122;47643 B\
      17280.139;47689 B17280.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15145 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1001375) 67108864, degreeTerms% "15145 1;15\
    147 -1;36893 -1;39529 -1;39592 -1;41837 -1;37706 -1;42507 -1;42523 -1;43272 -1;40462 -1;45\
    484 -1;45556 -1;46093 -1;42982 -1;46664 -1;46731 -1;47051 -1;40643 -1;46397 -1;46433 -1;47\
    311 -1;43154 -1;47369 -1;47386 -1;47509 -1;43178 -1;47378 -1;47421 -1;47522 -1;43565 -1;47\
    617 -1;47643 -1;47689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15147 B17280.91;36893 B17280.152;39529 B17280.100;39592 B17280.128;41837 B17280.101;37706 B172\
    80.142;42507 B17280.102;42523 B17280.129;43272 B17280.103;40462 B17280.149;45484 B17280.104;45\
    556 B17280.130;46093 B17280.105;42982 B17280.143;46664 B17280.106;46731 B17280.131;47051 B1728\
    0.107;40643 B17280.165;46397 B17280.162;46433 B17280.164;47311 B17280.163;43154 B17280.146;473\
    69 B17280.118;47386 B17280.137;47509 B17280.119;43178 B17280.151;47378 B17280.120;47421 B17280\
    .138;47522 B17280.157;43565 B17280.147;47617 B17280.122;47643 B17280.139;47689 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15145 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-494127) 33554432, degreeTerms% "15145 1;15146 -\
    1;36871 -1;39516 -1;39573 -1;41835 -1;40431 -1;45457 -1;45528 -1;46103 -1;37734 -1;42512 -1;42\
    552 -1;43281 -1;43000 -1;46676 -1;46760 -1;47062 -1;40643 -1;46397 -1;46433 -1;47311 -1;43154 \
    -1;47369 -1;47386 -1;47509 -1;43178 -1;47378 -1;47421 -1;47522 -1;43565 -1;47617 -1;47643 -1;4\
    7689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15146 B17280.91;36871 B17280.154;39516 B17280.108;39573 B17280.132;41835 B17280.160;40431 B172\
    80.144;45457 B17280.110;45528 B17280.133;46103 B17280.111;37734 B17280.150;42512 B17280.112;42\
    552 B17280.134;43281 B17280.113;43000 B17280.145;46676 B17280.114;46760 B17280.135;47062 B1728\
    0.115;40643 B17280.165;46397 B17280.162;46433 B17280.164;47311 B17280.163;43154 B17280.146;473\
    69 B17280.118;47386 B17280.137;47509 B17280.119;43178 B17280.151;47378 B17280.120;47421 B17280\
    .138;47522 B17280.157;43565 B17280.147;47617 B17280.122;47643 B17280.139;47689 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15152 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-978179) 67108864, degreeTerms% "15152 1;15157 -\
    1;27201 -1;30241 -1;34109 -1;36591 -1;34125 -1;36601 -1;41981 -1;42790 -1;39534 -1;41838 -1;42\
    504 -1;43273 -1;45492 -1;46094 -1;46665 -1;47052 -1;39546 -1;41849 -1;45462 -1;46105 -1;42531 \
    -1;43292 -1;46683 -1;47064 -1;46417 -1;47312 -1;47367 -1;47510 -1;47415 -1;47524 -1;47622 -1;4\
    7690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15157 B17280.166;27201 B17280.92;30241 B17280.93;34109 B17280.94;36591 B17280.95;34125 B17280.\
    96;36601 B17280.97;41981 B17280.98;42790 B17280.99;39534 B17280.100;41838 B17280.101;42504 B17\
    280.167;43273 B17280.103;45492 B17280.104;46094 B17280.105;46665 B17280.106;47052 B17280.107;3\
    9546 B17280.108;41849 B17280.109;45462 B17280.110;46105 B17280.111;42531 B17280.112;43292 B172\
    80.113;46683 B17280.114;47064 B17280.115;46417 B17280.116;47312 B17280.117;47367 B17280.168;47\
    510 B17280.119;47415 B17280.120;47524 B17280.121;47622 B17280.122;47690 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-978179) 67108864, degreeTerms% "15152 1;15157 -\
    1;27201 -1;30241 -1;34109 -1;36591 -1;34125 -1;36601 -1;41981 -1;42790 -1;39534 -1;41838 -1;42\
    504 -1;43273 -1;45492 -1;46094 -1;46665 -1;47052 -1;39546 -1;41849 -1;45462 -1;46105 -1;42531 \
    -1;43292 -1;46683 -1;47064 -1;46417 -1;47312 -1;47367 -1;47510 -1;47415 -1;47524 -1;47622 -1;4\
    7690 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15152 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1430071) 67108864, degreeTerms% "15152 1;15156 \
    -1;30586 -1;34109 -2;36591 -1;37577 -1;41981 -2;42790 -1;37697 -1;42504 -2;43273 -1;42973 -1;4\
    6665 -2;47052 -1;40429 -1;45462 -2;46105 -1;42998 -1;46683 -2;47064 -1;43148 -1;47367 -2;4751\
    0 -1;43560 -1;47622 -2;47690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15156 B17280.91;30586 B17280.140;34109 B17280.94;34109 B17280.125;36591 B17280.95;37577 B\
      17280.141;41981 B17280.98;41981 B17280.127;42790 B17280.99;37697 B17280.142;42504 B17280\
      .167;42504 B17280.129;43273 B17280.103;42973 B17280.143;46665 B17280.106;46665 B17280.13\
      1;47052 B17280.107;40429 B17280.144;45462 B17280.110;45462 B17280.133;46105 B17280.111;4\
      2998 B17280.145;46683 B17280.114;46683 B17280.135;47064 B17280.115;43148 B17280.146;4736\
      7 B17280.168;47367 B17280.137;47510 B17280.119;43560 B17280.147;47622 B17280.122;47622 B\
      17280.139;47690 B17280.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15152 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-244451) 8388608, degreeTerms% "15152 1;1515\
    5 -1;30618 -1;34125 -2;36601 -1;37577 -1;41981 -2;42790 -1;40461 -1;45492 -2;46094 -1;4297\
    3 -1;46665 -2;47052 -1;37747 -1;42531 -2;43292 -1;42998 -1;46683 -2;47064 -1;43192 -1;4741\
    5 -2;47524 -1;43560 -1;47622 -2;47690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15155 B17280.91;30618 B17280.148;34125 B17280.96;34125 B17280.126;36601 B17280.97;37577 B\
      17280.141;41981 B17280.98;41981 B17280.127;42790 B17280.99;40461 B17280.149;45492 B17280\
      .104;45492 B17280.130;46094 B17280.105;42973 B17280.143;46665 B17280.106;46665 B17280.13\
      1;47052 B17280.107;37747 B17280.150;42531 B17280.112;42531 B17280.134;43292 B17280.113;4\
      2998 B17280.145;46683 B17280.114;46683 B17280.135;47064 B17280.115;43192 B17280.151;4741\
      5 B17280.120;47415 B17280.138;47524 B17280.121;43560 B17280.147;47622 B17280.122;47622 B\
      17280.139;47690 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15152 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1262331) 67108864, degreeTerms% "15152 1;15154 \
    -1;36889 -1;39534 -2;41838 -1;37697 -1;42504 -2;43273 -1;40461 -1;45492 -2;46094 -1;42973 -1;4\
    6665 -2;47052 -1;40653 -1;46417 -2;47312 -1;43148 -1;47367 -2;47510 -1;43192 -1;47415 -2;4752\
    4 -1;43560 -1;47622 -2;47690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15154 B17280.91;36889 B17280.152;39534 B17280.100;39534 B17280.128;41838 B17280.101;37697 B172\
    80.142;42504 B17280.167;42504 B17280.129;43273 B17280.103;40461 B17280.149;45492 B17280.104;45\
    492 B17280.130;46094 B17280.105;42973 B17280.143;46665 B17280.106;46665 B17280.131;47052 B1728\
    0.107;40653 B17280.153;46417 B17280.116;46417 B17280.136;47312 B17280.117;43148 B17280.146;473\
    67 B17280.168;47367 B17280.137;47510 B17280.119;43192 B17280.151;47415 B17280.120;47415 B17280\
    .138;47524 B17280.121;43560 B17280.147;47622 B17280.122;47622 B17280.139;47690 B17280.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15152 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1894169) 67108864, degreeTerms% "15152 1;15153 \
    -1;36905 -1;39546 -2;41849 -1;40429 -1;45462 -2;46105 -1;37747 -1;42531 -2;43292 -1;42998 -1;4\
    6683 -2;47064 -1;40653 -1;46417 -2;47312 -1;43148 -1;47367 -2;47510 -1;43192 -1;47415 -2;4752\
    4 -1;43560 -1;47622 -2;47690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15153 B17280.91;36905 B17280.154;39546 B17280.108;39546 B17280.132;41849 B17280.109;40429 B172\
    80.144;45462 B17280.110;45462 B17280.133;46105 B17280.111;37747 B17280.150;42531 B17280.112;42\
    531 B17280.134;43292 B17280.113;42998 B17280.145;46683 B17280.114;46683 B17280.135;47064 B1728\
    0.115;40653 B17280.153;46417 B17280.116;46417 B17280.136;47312 B17280.117;43148 B17280.146;473\
    67 B17280.168;47367 B17280.137;47510 B17280.119;43192 B17280.151;47415 B17280.120;47415 B17280\
    .138;47524 B17280.121;43560 B17280.147;47622 B17280.122;47622 B17280.139;47690 B17280.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15158 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-88155) 33554432, degreeTerms% "15158 1;15161 -\
    1;27202 -1;30242 -1;34113 -1;36592 -2;34121 -1;41984 -1;42791 -1;39535 -1;41840 -2;42509 -1;43\
    275 -2;45487 -1;46095 -2;46669 -1;47053 -2;39545 -1;45467 -1;42516 -1;46679 -1;46418 -1;47314 \
    -1;47373 -1;47513 -2;47382 -1;47623 -1;47691 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15161 B17280.169;27202 B17280.92;30242 B17280.93;34113 B17280.94;36592 B17280.95;34121 B17280.\
    96;36592 B17280.170;41984 B17280.98;42791 B17280.99;39535 B17280.100;41840 B17280.101;42509 B1\
    7280.102;43275 B17280.103;45487 B17280.104;46095 B17280.105;46669 B17280.106;47053 B17280.107;\
    39545 B17280.108;41840 B17280.171;45467 B17280.110;46095 B17280.172;42516 B17280.173;43275 B17\
    280.174;46679 B17280.114;47053 B17280.175;46418 B17280.116;47314 B17280.156;47373 B17280.118;4\
    7513 B17280.119;47382 B17280.176;47513 B17280.177;47623 B17280.122;47691 B17280.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15158 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-88155) 33554432, degreeTerms% "15158 1;15161 -\
    1;27202 -1;30242 -1;34121 -1;36592 -2;34113 -1;41984 -1;42791 -1;39545 -1;41840 -2;42516 -1;43\
    275 -2;45467 -1;46095 -2;46679 -1;47053 -2;39535 -1;45487 -1;42509 -1;46669 -1;46418 -1;47314 \
    -1;47382 -1;47513 -2;47373 -1;47623 -1;47691 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15161 B17280.169;27202 B17280.92;30242 B17280.93;34113 B17280.94;36592 B17280.95;34121 B17280.\
    96;36592 B17280.170;41984 B17280.98;42791 B17280.99;39535 B17280.100;41840 B17280.101;42509 B1\
    7280.102;43275 B17280.103;45487 B17280.104;46095 B17280.105;46669 B17280.106;47053 B17280.107;\
    39545 B17280.108;41840 B17280.171;45467 B17280.110;46095 B17280.172;42516 B17280.173;43275 B17\
    280.174;46679 B17280.114;47053 B17280.175;46418 B17280.116;47314 B17280.156;47373 B17280.118;4\
    7513 B17280.119;47382 B17280.176;47513 B17280.177;47623 B17280.122;47691 B17280.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15158 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-342879) 33554432, degreeTerms% "15158 1;15160 \
    -1;30593 -1;34113 -1;34121 -1;36592 -1;37581 -1;41984 -2;42791 -1;37707 -1;42509 -1;42516 -1;4\
    3275 -1;42977 -2;46669 -2;46679 -2;47053 -2;40436 -1;45467 -1;45487 -1;46095 -1;43158 -1;4737\
    3 -1;47382 -1;47513 -1;43562 -1;47623 -2;47691 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15160 B17280.169;30593 B17280.140;34113 B17280.94;34121 B17280.125;36592 B17280.95;37581 B1728\
    0.141;41984 B17280.98;41984 B17280.178;42791 B17280.99;37707 B17280.142;42509 B17280.102;4251\
    6 B17280.129;43275 B17280.103;42977 B17280.143;46669 B17280.106;46679 B17280.131;47053 B17280.\
    107;40436 B17280.144;45467 B17280.110;45487 B17280.133;46095 B17280.172;42977 B17280.179;4667\
    9 B17280.114;46669 B17280.135;47053 B17280.175;43158 B17280.146;47373 B17280.118;47382 B17280.\
    137;47513 B17280.119;43562 B17280.147;47623 B17280.122;47623 B17280.180;47691 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15158 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-342879) 33554432, degreeTerms% "15158 1;15160 \
    -1;30593 -1;34121 -1;34113 -1;36592 -1;37581 -1;41984 -2;42791 -1;40436 -1;45487 -1;45467 -1;4\
    6095 -1;42977 -2;46669 -2;46679 -2;47053 -2;37707 -1;42516 -1;42509 -1;43275 -1;43158 -1;4738\
    2 -1;47373 -1;47513 -1;43562 -1;47623 -2;47691 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15160 B17280.169;30593 B17280.140;34113 B17280.94;34121 B17280.125;36592 B17280.95;37581 B1728\
    0.141;41984 B17280.98;41984 B17280.178;42791 B17280.99;37707 B17280.142;42509 B17280.102;4251\
    6 B17280.129;43275 B17280.103;42977 B17280.143;46669 B17280.106;46679 B17280.131;47053 B17280.\
    107;40436 B17280.144;45467 B17280.110;45487 B17280.133;46095 B17280.172;42977 B17280.179;4667\
    9 B17280.114;46669 B17280.135;47053 B17280.175;43158 B17280.146;47373 B17280.118;47382 B17280.\
    137;47513 B17280.119;43562 B17280.147;47623 B17280.122;47623 B17280.180;47691 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15158 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-41341) 4194304, degreeTerms% "15158 1;1515\
    9 -1;36894 -1;39535 -1;39545 -1;41840 -1;37707 -1;42509 -1;42516 -1;43275 -1;40436 -1;4548\
    7 -1;45467 -1;46095 -1;42977 -1;46669 -1;46679 -1;47053 -1;40655 -1;46418 -2;47314 -1;4315\
    8 -2;47373 -2;47382 -2;47513 -2;43562 -1;47623 -2;47691 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15159 B17280.169;36894 B17280.152;39535 B17280.100;39545 B17280.128;41840 B17280.101;37707 B17\
    280.142;42509 B17280.102;42516 B17280.129;43275 B17280.103;40436 B17280.181;45487 B17280.104;4\
    5467 B17280.130;46095 B17280.105;42977 B17280.143;46669 B17280.106;46679 B17280.131;47053 B172\
    80.107;40655 B17280.153;46418 B17280.116;46418 B17280.164;47314 B17280.156;43158 B17280.146;47\
    373 B17280.118;47382 B17280.137;47513 B17280.119;43158 B17280.182;47382 B17280.176;47373 B1728\
    0.138;47513 B17280.177;43562 B17280.147;47623 B17280.122;47623 B17280.180;47691 B17280.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15158 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-41341) 4194304, degreeTerms% "15158 1;1515\
    9 -1;36894 -1;39545 -1;39535 -1;41840 -1;40436 -1;45467 -1;45487 -1;46095 -1;37707 -1;4251\
    6 -1;42509 -1;43275 -1;42977 -1;46679 -1;46669 -1;47053 -1;40655 -1;46418 -2;47314 -1;4315\
    8 -2;47373 -2;47382 -2;47513 -2;43562 -1;47623 -2;47691 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15159 B17280.169;36894 B17280.152;39535 B17280.100;39545 B17280.128;41840 B17280.101;37707 B17\
    280.142;42509 B17280.102;42516 B17280.129;43275 B17280.103;40436 B17280.181;45487 B17280.104;4\
    5467 B17280.130;46095 B17280.105;42977 B17280.143;46669 B17280.106;46679 B17280.131;47053 B172\
    80.107;40655 B17280.153;46418 B17280.116;46418 B17280.164;47314 B17280.156;43158 B17280.146;47\
    373 B17280.118;47382 B17280.137;47513 B17280.119;43158 B17280.182;47382 B17280.176;47373 B1728\
    0.138;47513 B17280.177;43562 B17280.147;47623 B17280.122;47623 B17280.180;47691 B17280.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17392


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15162 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-432009) 33554432, degreeTerms% "15162 1;15168 -\
    1;27203 -1;30243 -1;34114 -1;36593 -1;34127 -1;36603 -1;41987 -1;42793 -1;39531 -1;41839 -1;42\
    508 -1;43274 -1;45490 -1;46096 -1;46670 -1;47054 -1;39547 -1;41850 -1;45468 -1;46107 -1;42532 \
    -1;43294 -1;46685 -1;47067 -1;46411 -1;47313 -1;47371 -1;47512 -1;47414 -1;47526 -1;47624 -1;4\
    7692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15168 B17280.91;27203 B17280.92;30243 B17280.93;34114 B17280.94;36593 B17280.95;34127 B17280.9\
    6;36603 B17280.97;41987 B17280.98;42793 B17280.99;39531 B17280.100;41839 B17280.101;42508 B172\
    80.102;43274 B17280.103;45490 B17280.104;46096 B17280.105;46670 B17280.106;47054 B17280.107;39\
    547 B17280.108;41850 B17280.160;45468 B17280.110;46107 B17280.111;42532 B17280.112;43294 B1728\
    0.113;46685 B17280.114;47067 B17280.115;46411 B17280.116;47313 B17280.117;47371 B17280.118;475\
    12 B17280.119;47414 B17280.120;47526 B17280.121;47624 B17280.122;47692 B17280.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15162 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-758809) 67108864, degreeTerms% "15162 1;15167 -\
    1;27211 -1;30243 -1;34132 -1;36593 -1;34146 -1;36603 -1;41993 -1;42793 -1;39522 -1;41839 -1;42\
    515 -1;43274 -1;45480 -1;46096 -1;46692 -1;47054 -1;39556 -1;41850 -1;45498 -1;46107 -1;42547 \
    -1;43294 -1;46719 -1;47067 -1;46405 -1;47313 -1;47379 -1;47512 -1;47407 -1;47526 -1;47633 -1;4\
    7692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15167 B17280.91;27211 B17280.124;30243 B17280.93;34132 B17280.125;36593 B17280.95;34146 B\
      17280.126;36603 B17280.97;41993 B17280.127;42793 B17280.99;39522 B17280.128;41839 B17280\
      .101;42515 B17280.183;43274 B17280.103;45480 B17280.130;46096 B17280.105;46692 B17280.13\
      1;47054 B17280.107;39556 B17280.132;41850 B17280.160;45498 B17280.133;46107 B17280.111;4\
      2547 B17280.134;43294 B17280.113;46719 B17280.135;47067 B17280.115;46405 B17280.136;4731\
      3 B17280.117;47379 B17280.184;47512 B17280.119;47407 B17280.138;47526 B17280.121;47633 B\
      17280.139;47692 B17280.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15162 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1150463) 67108864, degreeTerms% "15162 1;15\
    166 -1;30594 -1;34114 -1;34132 -1;36593 -1;37586 -1;41987 -1;41993 -1;42793 -1;37702 -1;42\
    508 -1;42515 -1;43274 -1;42980 -1;46670 -1;46692 -1;47054 -1;40438 -1;45468 -1;45498 -1;46\
    107 -1;43004 -1;46685 -1;46719 -1;47067 -1;43152 -1;47371 -1;47379 -1;47512 -1;43564 -1;47\
    624 -1;47633 -1;47692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15166 B17280.91;30594 B17280.140;34114 B17280.94;34132 B17280.125;36593 B17280.95;37586 B\
      17280.141;41987 B17280.98;41993 B17280.127;42793 B17280.99;37702 B17280.142;42508 B17280\
      .102;42515 B17280.183;43274 B17280.103;42980 B17280.143;46670 B17280.106;46692 B17280.13\
      1;47054 B17280.107;40438 B17280.144;45468 B17280.110;45498 B17280.133;46107 B17280.111;4\
      3004 B17280.145;46685 B17280.114;46719 B17280.135;47067 B17280.115;43152 B17280.146;4737\
      1 B17280.118;47379 B17280.184;47512 B17280.119;43564 B17280.147;47624 B17280.122;47633 B\
      17280.139;47692 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15162 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1300223) 67108864, degreeTerms% "15162 1;15\
    165 -1;30620 -1;34127 -1;34146 -1;36603 -1;37586 -1;41987 -1;41993 -1;42793 -1;40450 -1;45\
    490 -1;45480 -1;46096 -1;42980 -1;46670 -1;46692 -1;47054 -1;37748 -1;42532 -1;42547 -1;43\
    294 -1;43004 -1;46685 -1;46719 -1;47067 -1;43188 -1;47414 -1;47407 -1;47526 -1;43564 -1;47\
    624 -1;47633 -1;47692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15165 B17280.91;30620 B17280.148;34127 B17280.96;34146 B17280.126;36603 B17280.97;37586 B\
      17280.141;41987 B17280.98;41993 B17280.127;42793 B17280.99;40450 B17280.181;45490 B17280\
      .104;45480 B17280.130;46096 B17280.105;42980 B17280.143;46670 B17280.106;46692 B17280.13\
      1;47054 B17280.107;37748 B17280.150;42532 B17280.112;42547 B17280.134;43294 B17280.113;4\
      3004 B17280.145;46685 B17280.114;46719 B17280.135;47067 B17280.115;43188 B17280.182;4741\
      4 B17280.120;47407 B17280.138;47526 B17280.121;43564 B17280.147;47624 B17280.122;47633 B\
      17280.139;47692 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15162 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1381051) 67108864, degreeTerms% "15162 1;15\
    164 -1;36868 -1;39531 -1;39522 -1;41839 -1;37702 -1;42508 -1;42515 -1;43274 -1;40450 -1;45\
    490 -1;45480 -1;46096 -1;42980 -1;46670 -1;46692 -1;47054 -1;40642 -1;46411 -1;46405 -1;47\
    313 -1;43152 -1;47371 -1;47379 -1;47512 -1;43188 -1;47414 -1;47407 -1;47526 -1;43564 -1;47\
    624 -1;47633 -1;47692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15164 B17280.91;36868 B17280.185;39531 B17280.100;39522 B17280.128;41839 B17280.101;37702 B172\
    80.142;42508 B17280.102;42515 B17280.183;43274 B17280.103;40450 B17280.181;45490 B17280.104;45\
    480 B17280.130;46096 B17280.105;42980 B17280.143;46670 B17280.106;46692 B17280.131;47054 B1728\
    0.107;40642 B17280.186;46411 B17280.116;46405 B17280.136;47313 B17280.117;43152 B17280.146;473\
    71 B17280.118;47379 B17280.184;47512 B17280.119;43188 B17280.182;47414 B17280.120;47407 B17280\
    .138;47526 B17280.121;43564 B17280.147;47624 B17280.122;47633 B17280.139;47692 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15162 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1669547) 67108864, degreeTerms% "15162 1;15\
    163 -1;36906 -1;39547 -1;39556 -1;41850 -1;40438 -1;45468 -1;45498 -1;46107 -1;37748 -1;42\
    532 -1;42547 -1;43294 -1;43004 -1;46685 -1;46719 -1;47067 -1;40642 -1;46411 -1;46405 -1;47\
    313 -1;43152 -1;47371 -1;47379 -1;47512 -1;43188 -1;47414 -1;47407 -1;47526 -1;43564 -1;47\
    624 -1;47633 -1;47692 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15163 B17280.91;36906 B17280.154;39547 B17280.108;39556 B17280.132;41850 B17280.160;40438 B172\
    80.144;45468 B17280.110;45498 B17280.133;46107 B17280.111;37748 B17280.150;42532 B17280.112;42\
    547 B17280.134;43294 B17280.113;43004 B17280.145;46685 B17280.114;46719 B17280.135;47067 B1728\
    0.115;40642 B17280.186;46411 B17280.116;46405 B17280.136;47313 B17280.117;43152 B17280.146;473\
    71 B17280.118;47379 B17280.184;47512 B17280.119;43188 B17280.182;47414 B17280.120;47407 B17280\
    .138;47526 B17280.121;43564 B17280.147;47624 B17280.122;47633 B17280.139;47692 B17280.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15169 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-658263) 33554432, degreeTerms% "15169 1;15175 -\
    1;27204 -1;30244 -1;34115 -1;36594 -1;34126 -1;36602 -1;41988 -1;42794 -1;39536 -1;41842 -1;42\
    510 -1;43276 -1;45493 -1;46097 -1;46671 -1;47055 -1;39542 -1;41840 -1;45465 -1;46106 -1;42530 \
    -1;43284 -1;46684 -1;47066 -1;46414 -1;47314 -1;47372 -1;47514 -1;47413 -1;47525 -1;47625 -1;4\
    7693 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15175 B17280.91;27204 B17280.92;30244 B17280.93;34115 B17280.94;36594 B17280.95;34126 B17280.9\
    6;36602 B17280.97;41988 B17280.98;42794 B17280.99;39536 B17280.100;41842 B17280.101;42510 B172\
    80.102;43276 B17280.103;45493 B17280.104;46097 B17280.105;46671 B17280.106;47055 B17280.107;39\
    542 B17280.108;41840 B17280.187;45465 B17280.110;46106 B17280.111;42530 B17280.112;43284 B1728\
    0.174;46684 B17280.114;47066 B17280.115;46414 B17280.116;47314 B17280.117;47372 B17280.118;475\
    14 B17280.119;47413 B17280.120;47525 B17280.121;47625 B17280.122;47693 B17280.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15169 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-441631) 16777216, degreeTerms% "15169 1;15174 -\
    1;27212 -1;30244 -1;34142 -1;36594 -1;34136 -1;36602 -1;41996 -1;42794 -1;39555 -1;41842 -1;42\
    517 -1;43276 -1;45503 -1;46097 -1;46715 -1;47055 -1;39523 -1;41840 -1;45475 -1;46106 -1;42520 \
    -1;43284 -1;46696 -1;47066 -1;46406 -1;47314 -1;47380 -1;47514 -1;47385 -1;47525 -1;47634 -1;4\
    7693 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15174 B17280.91;27212 B17280.188;30244 B17280.93;34142 B17280.125;36594 B17280.95;34136 B\
      17280.126;36602 B17280.97;41996 B17280.178;42794 B17280.99;39555 B17280.128;41842 B17280\
      .101;42517 B17280.129;43276 B17280.103;45503 B17280.130;46097 B17280.105;46715 B17280.13\
      1;47055 B17280.107;39523 B17280.132;41840 B17280.187;45475 B17280.133;46106 B17280.111;4\
      2520 B17280.134;43284 B17280.174;46696 B17280.135;47066 B17280.115;46406 B17280.164;4731\
      4 B17280.117;47380 B17280.137;47514 B17280.119;47385 B17280.138;47525 B17280.121;47634 B\
      17280.180;47693 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15169 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-94249) 4194304, degreeTerms% "15169 1;1517\
    3 -1;30595 -1;34115 -1;34142 -1;36594 -1;37587 -1;41988 -1;41996 -1;42794 -1;37708 -1;4251\
    0 -1;42517 -1;43276 -1;42983 -1;46671 -1;46715 -1;47055 -1;40432 -1;45465 -1;45475 -1;4610\
    6 -1;43001 -1;46684 -1;46696 -1;47066 -1;43155 -1;47372 -1;47380 -1;47514 -1;43566 -1;4762\
    5 -1;47634 -1;47693 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15173 B17280.91;30595 B17280.140;34115 B17280.94;34142 B17280.125;36594 B17280.95;37587 B\
      17280.141;41988 B17280.98;41996 B17280.178;42794 B17280.99;37708 B17280.142;42510 B17280\
      .102;42517 B17280.129;43276 B17280.103;42983 B17280.143;46671 B17280.106;46715 B17280.13\
      1;47055 B17280.107;40432 B17280.144;45465 B17280.110;45475 B17280.133;46106 B17280.111;4\
      3001 B17280.145;46684 B17280.114;46696 B17280.135;47066 B17280.115;43155 B17280.146;4737\
      2 B17280.118;47380 B17280.137;47514 B17280.119;43566 B17280.147;47625 B17280.122;47634 B\
      17280.180;47693 B17280.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15169 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1601963) 67108864, degreeTerms% "15169 1;15\
    172 -1;30619 -1;34126 -1;34136 -1;36602 -1;37587 -1;41988 -1;41996 -1;42794 -1;40463 -1;45\
    493 -1;45503 -1;46097 -1;42983 -1;46671 -1;46715 -1;47055 -1;37736 -1;42530 -1;42520 -1;43\
    284 -1;43001 -1;46684 -1;46696 -1;47066 -1;43179 -1;47413 -1;47385 -1;47525 -1;43566 -1;47\
    625 -1;47634 -1;47693 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15172 B17280.91;30619 B17280.148;34126 B17280.96;34136 B17280.126;36602 B17280.97;37587 B\
      17280.141;41988 B17280.98;41996 B17280.178;42794 B17280.99;40463 B17280.149;45493 B17280\
      .104;45503 B17280.130;46097 B17280.105;42983 B17280.143;46671 B17280.106;46715 B17280.13\
      1;47055 B17280.107;37736 B17280.189;42530 B17280.112;42520 B17280.134;43284 B17280.174;4\
      3001 B17280.145;46684 B17280.114;46696 B17280.135;47066 B17280.115;43179 B17280.182;4741\
      3 B17280.120;47385 B17280.138;47525 B17280.121;43566 B17280.147;47625 B17280.122;47634 B\
      17280.180;47693 B17280.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15169 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-225901) 16777216, degreeTerms% "15169 1;15\
    171 -1;36895 -1;39536 -1;39555 -1;41842 -1;37708 -1;42510 -1;42517 -1;43276 -1;40463 -1;45\
    493 -1;45503 -1;46097 -1;42983 -1;46671 -1;46715 -1;47055 -1;40644 -1;46414 -1;46406 -1;47\
    314 -1;43155 -1;47372 -1;47380 -1;47514 -1;43179 -1;47413 -1;47385 -1;47525 -1;43566 -1;47\
    625 -1;47634 -1;47693 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15171 B17280.91;36895 B17280.152;39536 B17280.100;39555 B17280.128;41842 B17280.101;37708 B172\
    80.142;42510 B17280.102;42517 B17280.129;43276 B17280.103;40463 B17280.149;45493 B17280.104;45\
    503 B17280.130;46097 B17280.105;42983 B17280.143;46671 B17280.106;46715 B17280.131;47055 B1728\
    0.107;40644 B17280.190;46414 B17280.116;46406 B17280.164;47314 B17280.117;43155 B17280.146;473\
    72 B17280.118;47380 B17280.137;47514 B17280.119;43179 B17280.182;47413 B17280.120;47385 B17280\
    .138;47525 B17280.121;43566 B17280.147;47625 B17280.122;47634 B17280.180;47693 B17280.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15169 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-909871) 67108864, degreeTerms% "15169 1;15\
    170 -1;36873 -1;39542 -1;39523 -1;41840 -1;40432 -1;45465 -1;45475 -1;46106 -1;37736 -1;42\
    530 -1;42520 -1;43284 -1;43001 -1;46684 -1;46696 -1;47066 -1;40644 -1;46414 -1;46406 -1;47\
    314 -1;43155 -1;47372 -1;47380 -1;47514 -1;43179 -1;47413 -1;47385 -1;47525 -1;43566 -1;47\
    625 -1;47634 -1;47693 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15170 B17280.91;36873 B17280.191;39542 B17280.108;39523 B17280.132;41840 B17280.187;40432 B172\
    80.144;45465 B17280.110;45475 B17280.133;46106 B17280.111;37736 B17280.189;42530 B17280.112;42\
    520 B17280.134;43284 B17280.174;43001 B17280.145;46684 B17280.114;46696 B17280.135;47066 B1728\
    0.115;40644 B17280.190;46414 B17280.116;46406 B17280.164;47314 B17280.117;43155 B17280.146;473\
    72 B17280.118;47380 B17280.137;47514 B17280.119;43179 B17280.182;47413 B17280.120;47385 B17280\
    .138;47525 B17280.121;43566 B17280.147;47625 B17280.122;47634 B17280.180;47693 B17280.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15176 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-256845) 16777216, degreeTerms% "15176 1;15\
    182 -1;27205 -1;30246 -1;34110 -1;36595 -1;34122 -1;36604 -1;41980 -1;42795 -1;39537 -1;41\
    843 -1;42505 -1;43277 -1;45488 -1;46098 -1;46666 -1;47056 -1;39548 -1;41851 -1;45463 -1;46\
    108 -1;42527 -1;43295 -1;46680 -1;47068 -1;46419 -1;47315 -1;47370 -1;47516 -1;47412 -1;47\
    530 -1;47626 -1;47694 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15182 B17280.91;27205 B17280.92;30246 B17280.93;34110 B17280.94;36595 B17280.95;34122 B17280.9\
    6;36604 B17280.97;41980 B17280.98;42795 B17280.99;39537 B17280.100;41843 B17280.101;42505 B172\
    80.167;43277 B17280.103;45488 B17280.104;46098 B17280.105;46666 B17280.106;47056 B17280.107;39\
    548 B17280.108;41851 B17280.109;45463 B17280.110;46108 B17280.111;42527 B17280.112;43295 B1728\
    0.113;46680 B17280.114;47068 B17280.115;46419 B17280.116;47315 B17280.156;47370 B17280.168;475\
    16 B17280.119;47412 B17280.120;47530 B17280.121;47626 B17280.122;47694 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15176 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1550581) 67108864, degreeTerms% "15176 1;1\
    5181 -1;27227 -1;30246 -1;34160 -1;36595 -1;34170 -1;36604 -1;42008 -1;42795 -1;39593 -1;4\
    1843 -1;42512 -1;43277 -1;45537 -1;46098 -1;46726 -1;47056 -1;39597 -1;41851 -1;45526 -1;4\
    6108 -1;42533 -1;43295 -1;46738 -1;47068 -1;46449 -1;47315 -1;47378 -1;47516 -1;47417 -1;4\
    7530 -1;47644 -1;47694 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15181 B17280.91;27227 B17280.124;30246 B17280.93;34160 B17280.125;36595 B17280.95;34170 B\
      17280.126;36604 B17280.97;42008 B17280.127;42795 B17280.99;39593 B17280.128;41843 B17280\
      .101;42512 B17280.129;43277 B17280.103;45537 B17280.130;46098 B17280.105;46726 B17280.13\
      1;47056 B17280.107;39597 B17280.132;41851 B17280.109;45526 B17280.133;46108 B17280.111;4\
      2533 B17280.158;43295 B17280.113;46738 B17280.135;47068 B17280.115;46449 B17280.136;4731\
      5 B17280.156;47378 B17280.137;47516 B17280.119;47417 B17280.159;47530 B17280.121;47644 B\
      17280.139;47694 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15176 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-514077) 33554432, degreeTerms% "15176 1;15\
    180 -1;30587 -1;34110 -1;34160 -1;36595 -1;37572 -1;41980 -1;42008 -1;42795 -1;37698 -1;42\
    505 -1;42512 -1;43277 -1;42955 -1;46666 -1;46726 -1;47056 -1;40421 -1;45463 -1;45526 -1;46\
    108 -1;42958 -1;46680 -1;46738 -1;47068 -1;43139 -1;47370 -1;47378 -1;47516 -1;43551 -1;47\
    626 -1;47644 -1;47694 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15180 B17280.91;30587 B17280.140;34110 B17280.94;34160 B17280.125;36595 B17280.95;37572 B\
      17280.141;41980 B17280.98;42008 B17280.127;42795 B17280.99;37698 B17280.142;42505 B17280\
      .167;42512 B17280.129;43277 B17280.103;42955 B17280.143;46666 B17280.106;46726 B17280.13\
      1;47056 B17280.107;40421 B17280.144;45463 B17280.110;45526 B17280.133;46108 B17280.111;4\
      2958 B17280.145;46680 B17280.114;46738 B17280.135;47068 B17280.115;43139 B17280.146;4737\
      0 B17280.168;47378 B17280.137;47516 B17280.119;43551 B17280.147;47626 B17280.122;47644 B\
      17280.139;47694 B17280.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15176 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-326393) 33554432, degreeTerms% "15176 1;15\
    179 -1;30600 -1;34122 -1;34170 -1;36604 -1;37572 -1;41980 -1;42008 -1;42795 -1;40426 -1;45\
    488 -1;45537 -1;46098 -1;42955 -1;46666 -1;46726 -1;47056 -1;37715 -1;42527 -1;42533 -1;43\
    295 -1;42958 -1;46680 -1;46738 -1;47068 -1;43146 -1;47412 -1;47417 -1;47530 -1;43551 -1;47\
    626 -1;47644 -1;47694 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15179 B17280.91;30600 B17280.148;34122 B17280.96;34170 B17280.126;36604 B17280.97;37572 B\
      17280.141;41980 B17280.98;42008 B17280.127;42795 B17280.99;40426 B17280.149;45488 B17280\
      .104;45537 B17280.130;46098 B17280.105;42955 B17280.143;46666 B17280.106;46726 B17280.13\
      1;47056 B17280.107;37715 B17280.150;42527 B17280.112;42533 B17280.158;43295 B17280.113;4\
      2958 B17280.145;46680 B17280.114;46738 B17280.135;47068 B17280.115;43146 B17280.151;4741\
      2 B17280.120;47417 B17280.159;47530 B17280.121;43551 B17280.147;47626 B17280.122;47644 B\
      17280.139;47694 B17280.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17392
end
end
end
