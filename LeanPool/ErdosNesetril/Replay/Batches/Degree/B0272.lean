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
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Replay.Keys.P077
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows17472
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P057

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0272 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17408


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15176 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-942087) 67108864, degreeTerms% "15176 1;15178 -\
    1;36890 -1;39537 -1;39593 -1;41843 -1;37698 -1;42505 -1;42512 -1;43277 -1;40426 -1;45488 -1;45\
    537 -1;46098 -1;42955 -1;46666 -1;46726 -1;47056 -1;40651 -1;46419 -1;46449 -1;47315 -1;43139 \
    -1;47370 -1;47378 -1;47516 -1;43146 -1;47412 -1;47417 -1;47530 -1;43551 -1;47626 -1;47644 -1;4\
    7694 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15178 B17280.91;36890 B17280.152;39537 B17280.100;39593 B17280.128;41843 B17280.101;37698 B172\
    80.142;42505 B17280.167;42512 B17280.129;43277 B17280.103;40426 B17280.149;45488 B17280.104;45\
    537 B17280.130;46098 B17280.105;42955 B17280.143;46666 B17280.106;46726 B17280.131;47056 B1728\
    0.107;40651 B17280.153;46419 B17280.116;46449 B17280.136;47315 B17280.156;43139 B17280.146;473\
    70 B17280.168;47378 B17280.137;47516 B17280.119;43146 B17280.151;47412 B17280.120;47417 B17280\
    .159;47530 B17280.121;43551 B17280.147;47626 B17280.122;47644 B17280.139;47694 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15176 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-425847) 67108864, degreeTerms% "15176 1;15177 -\
    1;36898 -1;39548 -1;39597 -1;41851 -1;40421 -1;45463 -1;45526 -1;46108 -1;37715 -1;42527 -1;42\
    533 -1;43295 -1;42958 -1;46680 -1;46738 -1;47068 -1;40651 -1;46419 -1;46449 -1;47315 -1;43139 \
    -1;47370 -1;47378 -1;47516 -1;43146 -1;47412 -1;47417 -1;47530 -1;43551 -1;47626 -1;47644 -1;4\
    7694 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15177 B17280.91;36898 B17280.154;39548 B17280.108;39597 B17280.132;41851 B17280.109;40421 B172\
    80.144;45463 B17280.110;45526 B17280.133;46108 B17280.111;37715 B17280.150;42527 B17280.112;42\
    533 B17280.158;43295 B17280.113;42958 B17280.145;46680 B17280.114;46738 B17280.135;47068 B1728\
    0.115;40651 B17280.153;46419 B17280.116;46449 B17280.136;47315 B17280.156;43139 B17280.146;473\
    70 B17280.168;47378 B17280.137;47516 B17280.119;43146 B17280.151;47412 B17280.120;47417 B17280\
    .159;47530 B17280.121;43551 B17280.147;47626 B17280.122;47644 B17280.139;47694 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15183 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-250779) 33554432, degreeTerms% "15183 1;15189 -\
    1;27206 -1;30247 -1;34111 -1;36596 -1;34128 -1;36606 -1;41982 -1;42797 -1;39538 -1;41844 -1;42\
    506 -1;43278 -1;45494 -1;46099 -1;46668 -1;47057 -1;39543 -1;41851 -1;45461 -1;46110 -1;42533 \
    -1;43298 -1;46686 -1;47072 -1;46415 -1;47315 -1;47368 -1;47517 -1;47417 -1;47532 -1;47627 -1;4\
    7695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15189 B17280.91;27206 B17280.92;30247 B17280.93;34111 B17280.94;36596 B17280.95;34128 B17280.9\
    6;36606 B17280.97;41982 B17280.98;42797 B17280.99;39538 B17280.100;41844 B17280.101;42506 B172\
    80.167;43278 B17280.103;45494 B17280.104;46099 B17280.105;46668 B17280.106;47057 B17280.107;39\
    543 B17280.108;41851 B17280.160;45461 B17280.110;46110 B17280.111;42533 B17280.112;43298 B1728\
    0.113;46686 B17280.114;47072 B17280.115;46415 B17280.116;47315 B17280.117;47368 B17280.168;475\
    17 B17280.119;47417 B17280.120;47532 B17280.121;47627 B17280.122;47695 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15183 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-103173) 33554432, degreeTerms% "15183 1;15188 -\
    1;27228 -1;30247 -1;34161 -1;36596 -1;34188 -1;36606 -1;42013 -1;42797 -1;39594 -1;41844 -1;42\
    513 -1;43278 -1;45557 -1;46099 -1;46728 -1;47057 -1;39580 -1;41851 -1;45517 -1;46110 -1;42556 \
    -1;43298 -1;46762 -1;47072 -1;46440 -1;47315 -1;47376 -1;47517 -1;47429 -1;47532 -1;47645 -1;4\
    7695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15188 B17280.91;27228 B17280.124;30247 B17280.93;34161 B17280.125;36596 B17280.95;34188 B\
      17280.126;36606 B17280.97;42013 B17280.127;42797 B17280.99;39594 B17280.128;41844 B17280\
      .101;42513 B17280.129;43278 B17280.103;45557 B17280.130;46099 B17280.105;46728 B17280.13\
      1;47057 B17280.107;39580 B17280.132;41851 B17280.160;45517 B17280.133;46110 B17280.111;4\
      2556 B17280.134;43298 B17280.113;46762 B17280.135;47072 B17280.115;46440 B17280.164;4731\
      5 B17280.117;47376 B17280.137;47517 B17280.119;47429 B17280.138;47532 B17280.121;47645 B\
      17280.139;47695 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15183 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-243027) 16777216, degreeTerms% "15183 1;15187 -\
    1;30588 -1;34111 -1;34161 -1;36596 -1;37578 -1;41982 -1;42013 -1;42797 -1;37699 -1;42506 -1;42\
    513 -1;43278 -1;42964 -1;46668 -1;46728 -1;47057 -1;40413 -1;45461 -1;45517 -1;46110 -1;42992 \
    -1;46686 -1;46762 -1;47072 -1;43130 -1;47368 -1;47376 -1;47517 -1;43554 -1;47627 -1;47645 -1;4\
    7695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15187 B17280.91;30588 B17280.140;34111 B17280.94;34161 B17280.125;36596 B17280.95;37578 B\
      17280.141;41982 B17280.98;42013 B17280.127;42797 B17280.99;37699 B17280.142;42506 B17280\
      .167;42513 B17280.129;43278 B17280.103;42964 B17280.143;46668 B17280.106;46728 B17280.13\
      1;47057 B17280.107;40413 B17280.144;45461 B17280.110;45517 B17280.133;46110 B17280.111;4\
      2992 B17280.145;46686 B17280.114;46762 B17280.135;47072 B17280.115;43130 B17280.146;4736\
      8 B17280.168;47376 B17280.137;47517 B17280.119;43554 B17280.147;47627 B17280.122;47645 B\
      17280.139;47695 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15183 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-622847) 67108864, degreeTerms% "15183 1;15186 -\
    1;30621 -1;34128 -1;34188 -1;36606 -1;37578 -1;41982 -1;42013 -1;42797 -1;40458 -1;45494 -1;45\
    557 -1;46099 -1;42964 -1;46668 -1;46728 -1;47057 -1;37740 -1;42533 -1;42556 -1;43298 -1;42992 \
    -1;46686 -1;46762 -1;47072 -1;43171 -1;47417 -1;47429 -1;47532 -1;43554 -1;47627 -1;47645 -1;4\
    7695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15186 B17280.91;30621 B17280.148;34128 B17280.96;34188 B17280.126;36606 B17280.97;37578 B\
      17280.141;41982 B17280.98;42013 B17280.127;42797 B17280.99;40458 B17280.149;45494 B17280\
      .104;45557 B17280.130;46099 B17280.105;42964 B17280.143;46668 B17280.106;46728 B17280.13\
      1;47057 B17280.107;37740 B17280.150;42533 B17280.112;42556 B17280.134;43298 B17280.113;4\
      2992 B17280.145;46686 B17280.114;46762 B17280.135;47072 B17280.115;43171 B17280.151;4741\
      7 B17280.120;47429 B17280.138;47532 B17280.121;43554 B17280.147;47627 B17280.122;47645 B\
      17280.139;47695 B17280.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15183 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1094973) 67108864, degreeTerms% "15183 1;15\
    185 -1;36891 -1;39538 -1;39594 -1;41844 -1;37699 -1;42506 -1;42513 -1;43278 -1;40458 -1;45\
    494 -1;45557 -1;46099 -1;42964 -1;46668 -1;46728 -1;47057 -1;40633 -1;46415 -1;46440 -1;47\
    315 -1;43130 -1;47368 -1;47376 -1;47517 -1;43171 -1;47417 -1;47429 -1;47532 -1;43554 -1;47\
    627 -1;47645 -1;47695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15185 B17280.91;36891 B17280.152;39538 B17280.100;39594 B17280.128;41844 B17280.101;37699 B172\
    80.142;42506 B17280.167;42513 B17280.129;43278 B17280.103;40458 B17280.149;45494 B17280.104;45\
    557 B17280.130;46099 B17280.105;42964 B17280.143;46668 B17280.106;46728 B17280.131;47057 B1728\
    0.107;40633 B17280.165;46415 B17280.116;46440 B17280.164;47315 B17280.117;43130 B17280.146;473\
    68 B17280.168;47376 B17280.137;47517 B17280.119;43171 B17280.151;47417 B17280.120;47429 B17280\
    .138;47532 B17280.121;43554 B17280.147;47627 B17280.122;47645 B17280.139;47695 B17280.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15183 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-232973) 16777216, degreeTerms% "15183 1;15184 -\
    1;36880 -1;39543 -1;39580 -1;41851 -1;40413 -1;45461 -1;45517 -1;46110 -1;37740 -1;42533 -1;42\
    556 -1;43298 -1;42992 -1;46686 -1;46762 -1;47072 -1;40633 -1;46415 -1;46440 -1;47315 -1;43130 \
    -1;47368 -1;47376 -1;47517 -1;43171 -1;47417 -1;47429 -1;47532 -1;43554 -1;47627 -1;47645 -1;4\
    7695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15184 B17280.91;36880 B17280.154;39543 B17280.108;39580 B17280.132;41851 B17280.160;40413 B172\
    80.144;45461 B17280.110;45517 B17280.133;46110 B17280.111;37740 B17280.150;42533 B17280.112;42\
    556 B17280.134;43298 B17280.113;42992 B17280.145;46686 B17280.114;46762 B17280.135;47072 B1728\
    0.115;40633 B17280.165;46415 B17280.116;46440 B17280.164;47315 B17280.117;43130 B17280.146;473\
    68 B17280.168;47376 B17280.137;47517 B17280.119;43171 B17280.151;47417 B17280.120;47429 B17280\
    .138;47532 B17280.121;43554 B17280.147;47627 B17280.122;47645 B17280.139;47695 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15190 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1146769) 67108864, degreeTerms% "15190 1;15\
    196 -1;27207 -1;30248 -1;34116 -1;36597 -1;34123 -1;36605 -1;41985 -1;42799 -1;39532 -1;41\
    845 -1;42509 -1;43279 -1;45486 -1;46100 -1;46672 -1;47059 -1;39549 -1;41852 -1;45469 -1;46\
    109 -1;42529 -1;43297 -1;46682 -1;47070 -1;46412 -1;47317 -1;47373 -1;47520 -1;47394 -1;47\
    531 -1;47628 -1;47696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15196 B17280.91;27207 B17280.92;30248 B17280.93;34116 B17280.94;36597 B17280.95;34123 B17280.9\
    6;36605 B17280.97;41985 B17280.98;42799 B17280.99;39532 B17280.100;41845 B17280.101;42509 B172\
    80.167;43279 B17280.103;45486 B17280.104;46100 B17280.105;46672 B17280.106;47059 B17280.107;39\
    549 B17280.108;41852 B17280.109;45469 B17280.110;46109 B17280.111;42529 B17280.112;43297 B1728\
    0.113;46682 B17280.114;47070 B17280.115;46412 B17280.116;47317 B17280.117;47373 B17280.168;475\
    20 B17280.119;47394 B17280.176;47531 B17280.121;47628 B17280.122;47696 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15190 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1929503) 67108864, degreeTerms% "15190 1;15\
    195 -1;27229 -1;30248 -1;34166 -1;36597 -1;34176 -1;36605 -1;42016 -1;42799 -1;39579 -1;41\
    845 -1;42520 -1;43279 -1;45522 -1;46100 -1;46732 -1;47059 -1;39598 -1;41852 -1;45532 -1;46\
    109 -1;42542 -1;43297 -1;46753 -1;47070 -1;46439 -1;47317 -1;47385 -1;47520 -1;47399 -1;47\
    531 -1;47646 -1;47696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15195 B17280.91;27229 B17280.124;30248 B17280.93;34166 B17280.125;36597 B17280.95;34176 B\
      17280.126;36605 B17280.97;42016 B17280.127;42799 B17280.99;39579 B17280.128;41845 B17280\
      .101;42520 B17280.129;43279 B17280.103;45522 B17280.130;46100 B17280.105;46732 B17280.13\
      1;47059 B17280.107;39598 B17280.132;41852 B17280.109;45532 B17280.133;46109 B17280.111;4\
      2542 B17280.158;43297 B17280.113;46753 B17280.135;47070 B17280.115;46439 B17280.136;4731\
      7 B17280.117;47385 B17280.137;47520 B17280.119;47399 B17280.159;47531 B17280.121;47646 B\
      17280.139;47696 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15190 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-905793) 33554432, degreeTerms% "15190 1;15\
    194 -1;30596 -1;34116 -1;34166 -1;36597 -1;37582 -1;41985 -1;42016 -1;42799 -1;37703 -1;42\
    509 -1;42520 -1;43279 -1;42975 -1;46672 -1;46732 -1;47059 -1;40434 -1;45469 -1;45532 -1;46\
    109 -1;42967 -1;46682 -1;46753 -1;47070 -1;43150 -1;47373 -1;47385 -1;47520 -1;43556 -1;47\
    628 -1;47646 -1;47696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15194 B17280.91;30596 B17280.140;34116 B17280.94;34166 B17280.125;36597 B17280.95;37582 B\
      17280.141;41985 B17280.98;42016 B17280.127;42799 B17280.99;37703 B17280.142;42509 B17280\
      .167;42520 B17280.129;43279 B17280.103;42975 B17280.143;46672 B17280.106;46732 B17280.13\
      1;47059 B17280.107;40434 B17280.144;45469 B17280.110;45532 B17280.133;46109 B17280.111;4\
      2967 B17280.145;46682 B17280.114;46753 B17280.135;47070 B17280.115;43150 B17280.146;4737\
      3 B17280.168;47385 B17280.137;47520 B17280.119;43556 B17280.192;47628 B17280.122;47646 B\
      17280.139;47696 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15190 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-94915) 8388608, degreeTerms% "15190 1;1519\
    3 -1;30606 -1;34123 -1;34176 -1;36605 -1;37582 -1;41985 -1;42016 -1;42799 -1;40418 -1;4548\
    6 -1;45522 -1;46100 -1;42975 -1;46672 -1;46732 -1;47059 -1;37722 -1;42529 -1;42542 -1;4329\
    7 -1;42967 -1;46682 -1;46753 -1;47070 -1;43137 -1;47394 -1;47399 -1;47531 -1;43556 -1;4762\
    8 -1;47646 -1;47696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15193 B17280.91;30606 B17280.148;34123 B17280.96;34176 B17280.126;36605 B17280.97;37582 B\
      17280.141;41985 B17280.98;42016 B17280.127;42799 B17280.99;40418 B17280.149;45486 B17280\
      .104;45522 B17280.130;46100 B17280.105;42975 B17280.143;46672 B17280.106;46732 B17280.13\
      1;47059 B17280.107;37722 B17280.150;42529 B17280.112;42542 B17280.158;43297 B17280.113;4\
      2967 B17280.145;46682 B17280.114;46753 B17280.135;47070 B17280.115;43137 B17280.151;4739\
      4 B17280.176;47399 B17280.159;47531 B17280.121;43556 B17280.192;47628 B17280.122;47646 B\
      17280.139;47696 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15190 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-204941) 8388608, degreeTerms% "15190 1;15192 -\
    1;36877 -1;39532 -1;39579 -1;41845 -1;37703 -1;42509 -1;42520 -1;43279 -1;40418 -1;45486 -1;45\
    522 -1;46100 -1;42975 -1;46672 -1;46732 -1;47059 -1;40632 -1;46412 -1;46439 -1;47317 -1;43150 \
    -1;47373 -1;47385 -1;47520 -1;43137 -1;47394 -1;47399 -1;47531 -1;43556 -1;47628 -1;47646 -1;4\
    7696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15192 B17280.91;36877 B17280.152;39532 B17280.100;39579 B17280.128;41845 B17280.101;37703 B172\
    80.142;42509 B17280.167;42520 B17280.129;43279 B17280.103;40418 B17280.149;45486 B17280.104;45\
    522 B17280.130;46100 B17280.105;42975 B17280.143;46672 B17280.106;46732 B17280.131;47059 B1728\
    0.107;40632 B17280.153;46412 B17280.116;46439 B17280.136;47317 B17280.117;43150 B17280.146;473\
    73 B17280.168;47385 B17280.137;47520 B17280.119;43137 B17280.151;47394 B17280.176;47399 B17280\
    .159;47531 B17280.121;43556 B17280.192;47628 B17280.122;47646 B17280.139;47696 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15190 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-88481) 4194304, degreeTerms% "15190 1;1519\
    1 -1;36901 -1;39549 -1;39598 -1;41852 -1;40434 -1;45469 -1;45532 -1;46109 -1;37722 -1;4252\
    9 -1;42542 -1;43297 -1;42967 -1;46682 -1;46753 -1;47070 -1;40632 -1;46412 -1;46439 -1;4731\
    7 -1;43150 -1;47373 -1;47385 -1;47520 -1;43137 -1;47394 -1;47399 -1;47531 -1;43556 -1;4762\
    8 -1;47646 -1;47696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15191 B17280.91;36901 B17280.154;39549 B17280.108;39598 B17280.132;41852 B17280.109;40434 B172\
    80.144;45469 B17280.110;45532 B17280.133;46109 B17280.111;37722 B17280.150;42529 B17280.112;42\
    542 B17280.158;43297 B17280.113;42967 B17280.145;46682 B17280.114;46753 B17280.135;47070 B1728\
    0.115;40632 B17280.153;46412 B17280.116;46439 B17280.136;47317 B17280.117;43150 B17280.146;473\
    73 B17280.168;47385 B17280.137;47520 B17280.119;43137 B17280.151;47394 B17280.176;47399 B17280\
    .159;47531 B17280.121;43556 B17280.192;47628 B17280.122;47646 B17280.139;47696 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15197 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-632273) 33554432, degreeTerms% "15197 1;15\
    203 -1;27208 -1;30249 -1;34129 -1;36607 -1;34140 -1;36614 -1;41989 -1;42807 -1;39514 -1;41\
    833 -1;42511 -1;43280 -1;45470 -1;46112 -1;46689 -1;47074 -1;39550 -1;41853 -1;45495 -1;46\
    123 -1;42544 -1;43300 -1;46714 -1;47082 -1;46394 -1;47309 -1;47375 -1;47521 -1;47401 -1;47\
    533 -1;47629 -1;47697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15203 B17280.91;27208 B17280.92;30249 B17280.93;34129 B17280.94;36607 B17280.95;34140 B17280.9\
    6;36614 B17280.97;41989 B17280.98;42807 B17280.99;39514 B17280.100;41833 B17280.193;42511 B172\
    80.102;43280 B17280.103;45470 B17280.104;46112 B17280.105;46689 B17280.106;47074 B17280.107;39\
    550 B17280.108;41853 B17280.160;45495 B17280.110;46123 B17280.111;42544 B17280.112;43300 B1728\
    0.113;46714 B17280.114;47082 B17280.115;46394 B17280.116;47309 B17280.194;47375 B17280.118;475\
    21 B17280.119;47401 B17280.120;47533 B17280.157;47629 B17280.122;47697 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15197 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-138123) 8388608, degreeTerms% "15197 1;15202 -\
    1;27230 -1;30249 -1;34189 -1;36607 -1;34192 -1;36614 -1;42030 -1;42807 -1;39569 -1;41833 -1;42\
    551 -1;43280 -1;45546 -1;46112 -1;46765 -1;47074 -1;39599 -1;41853 -1;45558 -1;46123 -1;42558 \
    -1;43300 -1;46770 -1;47082 -1;46426 -1;47309 -1;47419 -1;47521 -1;47423 -1;47533 -1;47647 -1;4\
    7697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15202 B17280.91;27230 B17280.124;30249 B17280.93;34189 B17280.125;36607 B17280.95;34192 B\
      17280.126;36614 B17280.97;42030 B17280.127;42807 B17280.99;39569 B17280.128;41833 B17280\
      .193;42551 B17280.183;43280 B17280.103;45546 B17280.130;46112 B17280.105;46765 B17280.13\
      1;47074 B17280.107;39599 B17280.132;41853 B17280.160;45558 B17280.133;46123 B17280.111;4\
      2558 B17280.134;43300 B17280.113;46770 B17280.135;47082 B17280.115;46426 B17280.136;4730\
      9 B17280.194;47419 B17280.184;47521 B17280.119;47423 B17280.138;47533 B17280.157;47647 B\
      17280.139;47697 B17280.123"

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

end EN.Certificate.ReplayDegreeRows.Rows17408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17424


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15197 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-457987) 16777216, degreeTerms% "15197 1;15201 -\
    1;30622 -1;34129 -1;34189 -1;36607 -1;37598 -1;41989 -1;42030 -1;42807 -1;37730 -1;42511 -1;42\
    551 -1;43280 -1;43009 -1;46689 -1;46765 -1;47074 -1;40464 -1;45495 -1;45558 -1;46123 -1;43016 \
    -1;46714 -1;46770 -1;47082 -1;43172 -1;47375 -1;47419 -1;47521 -1;43567 -1;47629 -1;47647 -1;4\
    7697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15201 B17280.91;30622 B17280.140;34129 B17280.94;34189 B17280.125;36607 B17280.95;37598 B\
      17280.141;41989 B17280.98;42030 B17280.127;42807 B17280.99;37730 B17280.142;42511 B17280\
      .102;42551 B17280.183;43280 B17280.103;43009 B17280.143;46689 B17280.106;46765 B17280.13\
      1;47074 B17280.107;40464 B17280.144;45495 B17280.110;45558 B17280.133;46123 B17280.111;4\
      3016 B17280.145;46714 B17280.114;46770 B17280.135;47082 B17280.115;43172 B17280.146;4737\
      5 B17280.118;47419 B17280.184;47521 B17280.119;43567 B17280.147;47629 B17280.122;47647 B\
      17280.139;47697 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15197 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-474791) 16777216, degreeTerms% "15197 1;15200 -\
    1;30627 -1;34140 -1;34192 -1;36614 -1;37598 -1;41989 -1;42030 -1;42807 -1;40445 -1;45470 -1;45\
    546 -1;46112 -1;43009 -1;46689 -1;46765 -1;47074 -1;37749 -1;42544 -1;42558 -1;43300 -1;43016 \
    -1;46714 -1;46770 -1;47082 -1;43184 -1;47401 -1;47423 -1;47533 -1;43567 -1;47629 -1;47647 -1;4\
    7697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15200 B17280.91;30627 B17280.148;34140 B17280.96;34192 B17280.126;36614 B17280.97;37598 B\
      17280.141;41989 B17280.98;42030 B17280.127;42807 B17280.99;40445 B17280.149;45470 B17280\
      .104;45546 B17280.130;46112 B17280.105;43009 B17280.143;46689 B17280.106;46765 B17280.13\
      1;47074 B17280.107;37749 B17280.150;42544 B17280.112;42558 B17280.134;43300 B17280.113;4\
      3016 B17280.145;46714 B17280.114;46770 B17280.135;47082 B17280.115;43184 B17280.151;4740\
      1 B17280.120;47423 B17280.138;47533 B17280.157;43567 B17280.147;47629 B17280.122;47647 B\
      17280.139;47697 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15197 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-268077) 33554432, degreeTerms% "15197 1;15199 -\
    1;36863 -1;39514 -1;39569 -1;41833 -1;37730 -1;42511 -1;42551 -1;43280 -1;40445 -1;45470 -1;45\
    546 -1;46112 -1;43009 -1;46689 -1;46765 -1;47074 -1;40634 -1;46394 -1;46426 -1;47309 -1;43172 \
    -1;47375 -1;47419 -1;47521 -1;43184 -1;47401 -1;47423 -1;47533 -1;43567 -1;47629 -1;47647 -1;4\
    7697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15199 B17280.91;36863 B17280.152;39514 B17280.100;39569 B17280.128;41833 B17280.193;37730 B172\
    80.142;42511 B17280.102;42551 B17280.183;43280 B17280.103;40445 B17280.149;45470 B17280.104;45\
    546 B17280.130;46112 B17280.105;43009 B17280.143;46689 B17280.106;46765 B17280.131;47074 B1728\
    0.107;40634 B17280.153;46394 B17280.116;46426 B17280.136;47309 B17280.194;43172 B17280.146;473\
    75 B17280.118;47419 B17280.184;47521 B17280.119;43184 B17280.151;47401 B17280.120;47423 B17280\
    .138;47533 B17280.157;43567 B17280.147;47629 B17280.122;47647 B17280.139;47697 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15197 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-860373) 33554432, degreeTerms% "15197 1;15198 -\
    1;36907 -1;39550 -1;39599 -1;41853 -1;40464 -1;45495 -1;45558 -1;46123 -1;37749 -1;42544 -1;42\
    558 -1;43300 -1;43016 -1;46714 -1;46770 -1;47082 -1;40634 -1;46394 -1;46426 -1;47309 -1;43172 \
    -1;47375 -1;47419 -1;47521 -1;43184 -1;47401 -1;47423 -1;47533 -1;43567 -1;47629 -1;47647 -1;4\
    7697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15198 B17280.91;36907 B17280.154;39550 B17280.108;39599 B17280.132;41853 B17280.160;40464 B172\
    80.144;45495 B17280.110;45558 B17280.133;46123 B17280.111;37749 B17280.150;42544 B17280.112;42\
    558 B17280.134;43300 B17280.113;43016 B17280.145;46714 B17280.114;46770 B17280.135;47082 B1728\
    0.115;40634 B17280.153;46394 B17280.116;46426 B17280.136;47309 B17280.194;43172 B17280.146;473\
    75 B17280.118;47419 B17280.184;47521 B17280.119;43184 B17280.151;47401 B17280.120;47423 B17280\
    .138;47533 B17280.157;43567 B17280.147;47629 B17280.122;47647 B17280.139;47697 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15204 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1069369) 33554432, degreeTerms% "15204 1;15208 \
    -1;27209 -1;30250 -1;34130 -2;36608 -2;41990 -1;42808 -1;39517 -2;41836 -2;42514 -2;43282 -2;4\
    5472 -2;46114 -2;46691 -2;47075 -2;46395 -1;47310 -1;47377 -2;47523 -2;47630 -1;47698 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15208 B17280.155;27209 B17280.92;30250 B17280.93;34130 B17280.94;36608 B17280.95;34130 B17280.\
    96;36608 B17280.97;41990 B17280.98;42808 B17280.99;39517 B17280.100;41836 B17280.193;42514 B17\
    280.102;43282 B17280.103;45472 B17280.104;46114 B17280.105;46691 B17280.106;47075 B17280.107;3\
    9517 B17280.108;41836 B17280.160;45472 B17280.110;46114 B17280.111;42514 B17280.112;43282 B172\
    80.113;46691 B17280.114;47075 B17280.115;46395 B17280.116;47310 B17280.194;47377 B17280.118;47\
    523 B17280.119;47377 B17280.120;47523 B17280.157;47630 B17280.122;47698 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15204 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1319143) 33554432, degreeTerms% "15204 1;15207 \
    -1;27231 -1;30250 -1;34190 -2;36608 -2;42031 -1;42808 -1;39574 -2;41836 -2;42553 -2;43282 -2;4\
    5549 -2;46114 -2;46766 -2;47075 -2;46429 -1;47310 -1;47420 -2;47523 -2;47648 -1;47698 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15207 B17280.155;27231 B17280.124;30250 B17280.93;34190 B17280.125;36608 B17280.95;34190 B1728\
    0.126;36608 B17280.97;42031 B17280.127;42808 B17280.99;39574 B17280.128;41836 B17280.193;4255\
    3 B17280.183;43282 B17280.103;45549 B17280.130;46114 B17280.105;46766 B17280.131;47075 B17280.\
    107;39574 B17280.132;41836 B17280.160;45549 B17280.133;46114 B17280.111;42553 B17280.134;4328\
    2 B17280.113;46766 B17280.135;47075 B17280.115;46429 B17280.136;47310 B17280.194;47420 B17280.\
    184;47523 B17280.119;47420 B17280.138;47523 B17280.157;47648 B17280.139;47698 B17280.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15204 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-981807) 67108864, degreeTerms% "15204 1;15206 -\
    1;30623 -1;34130 -1;34190 -1;36608 -1;37599 -1;41990 -1;42031 -1;42808 -1;37735 -1;42514 -1;42\
    553 -1;43282 -1;43012 -2;46691 -2;46766 -2;47075 -2;40451 -1;45472 -1;45549 -1;46114 -1;43175 \
    -1;47377 -1;47420 -1;47523 -1;43569 -1;47630 -1;47648 -1;47698 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15206 B17280.155;30623 B17280.140;34130 B17280.94;34190 B17280.125;36608 B17280.95;37599 B1728\
    0.141;41990 B17280.98;42031 B17280.127;42808 B17280.99;37735 B17280.142;42514 B17280.102;4255\
    3 B17280.183;43282 B17280.103;43012 B17280.143;46691 B17280.106;46766 B17280.131;47075 B17280.\
    107;40451 B17280.144;45472 B17280.110;45549 B17280.133;46114 B17280.111;43012 B17280.145;4669\
    1 B17280.114;46766 B17280.135;47075 B17280.115;43175 B17280.146;47377 B17280.118;47420 B17280.\
    184;47523 B17280.119;43569 B17280.147;47630 B17280.122;47648 B17280.139;47698 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15204 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-981807) 67108864, degreeTerms% "15204 1;15206 -\
    1;30623 -1;34130 -1;34190 -1;36608 -1;37599 -1;41990 -1;42031 -1;42808 -1;40451 -1;45472 -1;45\
    549 -1;46114 -1;43012 -2;46691 -2;46766 -2;47075 -2;37735 -1;42514 -1;42553 -1;43282 -1;43175 \
    -1;47377 -1;47420 -1;47523 -1;43569 -1;47630 -1;47648 -1;47698 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15206 B17280.155;30623 B17280.140;34130 B17280.94;34190 B17280.125;36608 B17280.95;37599 B1728\
    0.141;41990 B17280.98;42031 B17280.127;42808 B17280.99;37735 B17280.142;42514 B17280.102;4255\
    3 B17280.183;43282 B17280.103;43012 B17280.143;46691 B17280.106;46766 B17280.131;47075 B17280.\
    107;40451 B17280.144;45472 B17280.110;45549 B17280.133;46114 B17280.111;43012 B17280.145;4669\
    1 B17280.114;46766 B17280.135;47075 B17280.115;43175 B17280.146;47377 B17280.118;47420 B17280.\
    184;47523 B17280.119;43569 B17280.147;47630 B17280.122;47648 B17280.139;47698 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15204 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1085131) 67108864, degreeTerms% "15204 1;15205 \
    -1;36872 -1;39517 -1;39574 -1;41836 -1;37735 -1;42514 -1;42553 -1;43282 -1;40451 -1;45472 -1;4\
    5549 -1;46114 -1;43012 -1;46691 -1;46766 -1;47075 -1;40637 -1;46395 -1;46429 -1;47310 -1;4317\
    5 -2;47377 -2;47420 -2;47523 -2;43569 -1;47630 -1;47648 -1;47698 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15205 B17280.155;36872 B17280.152;39517 B17280.100;39574 B17280.128;41836 B17280.193;37735 B17\
    280.142;42514 B17280.102;42553 B17280.183;43282 B17280.103;40451 B17280.149;45472 B17280.104;4\
    5549 B17280.130;46114 B17280.105;43012 B17280.143;46691 B17280.106;46766 B17280.131;47075 B172\
    80.107;40637 B17280.153;46395 B17280.116;46429 B17280.136;47310 B17280.194;43175 B17280.146;47\
    377 B17280.118;47420 B17280.184;47523 B17280.119;43175 B17280.151;47377 B17280.120;47420 B1728\
    0.138;47523 B17280.157;43569 B17280.147;47630 B17280.122;47648 B17280.139;47698 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15204 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1085131) 67108864, degreeTerms% "15204 1;15205 \
    -1;36872 -1;39517 -1;39574 -1;41836 -1;40451 -1;45472 -1;45549 -1;46114 -1;37735 -1;42514 -1;4\
    2553 -1;43282 -1;43012 -1;46691 -1;46766 -1;47075 -1;40637 -1;46395 -1;46429 -1;47310 -1;4317\
    5 -2;47377 -2;47420 -2;47523 -2;43569 -1;47630 -1;47648 -1;47698 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15205 B17280.155;36872 B17280.152;39517 B17280.100;39574 B17280.128;41836 B17280.193;37735 B17\
    280.142;42514 B17280.102;42553 B17280.183;43282 B17280.103;40451 B17280.149;45472 B17280.104;4\
    5549 B17280.130;46114 B17280.105;43012 B17280.143;46691 B17280.106;46766 B17280.131;47075 B172\
    80.107;40637 B17280.153;46395 B17280.116;46429 B17280.136;47310 B17280.194;43175 B17280.146;47\
    377 B17280.118;47420 B17280.184;47523 B17280.119;43175 B17280.151;47377 B17280.120;47420 B1728\
    0.138;47523 B17280.157;43569 B17280.147;47630 B17280.122;47648 B17280.139;47698 B17280.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15209 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-847157) 67108864, degreeTerms% "15209 1;15\
    214 -1;27213 -1;30252 -1;34137 -1;36609 -1;34148 -1;36616 -1;41999 -1;42809 -1;39519 -1;41\
    838 -1;42519 -1;43283 -1;45478 -1;46115 -1;46697 -1;47076 -1;39557 -1;41855 -1;45504 -1;46\
    124 -1;42548 -1;43301 -1;46721 -1;47083 -1;46399 -1;47312 -1;47383 -1;47524 -1;47406 -1;47\
    534 -1;47635 -1;47699 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15214 B17280.166;27213 B17280.92;30252 B17280.93;34137 B17280.94;36609 B17280.95;34148 B17280.\
    96;36616 B17280.97;41999 B17280.98;42809 B17280.99;39519 B17280.100;41838 B17280.193;42519 B17\
    280.102;43283 B17280.103;45478 B17280.104;46115 B17280.105;46697 B17280.106;47076 B17280.107;3\
    9557 B17280.108;41855 B17280.160;45504 B17280.110;46124 B17280.111;42548 B17280.112;43301 B172\
    80.113;46721 B17280.114;47083 B17280.115;46399 B17280.116;47312 B17280.194;47383 B17280.118;47\
    524 B17280.119;47406 B17280.120;47534 B17280.157;47635 B17280.122;47699 B17280.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-847157) 67108864, degreeTerms% "15209 1;15\
    214 -1;27213 -1;30252 -1;34137 -1;36609 -1;34148 -1;36616 -1;41999 -1;42809 -1;39519 -1;41\
    838 -1;42519 -1;43283 -1;45478 -1;46115 -1;46697 -1;47076 -1;39557 -1;41855 -1;45504 -1;46\
    124 -1;42548 -1;43301 -1;46721 -1;47083 -1;46399 -1;47312 -1;47383 -1;47524 -1;47406 -1;47\
    534 -1;47635 -1;47699 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15209 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1276503) 67108864, degreeTerms% "15209 1;1\
    5213 -1;30624 -1;34137 -2;36609 -1;37600 -1;41999 -2;42809 -1;37731 -1;42519 -2;43283 -1;4\
    3010 -1;46697 -2;47076 -1;40465 -1;45504 -2;46124 -1;43017 -1;46721 -2;47083 -1;43173 -1;4\
    7383 -2;47524 -1;43568 -1;47635 -2;47699 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15213 B17280.91;30624 B17280.140;34137 B17280.94;34137 B17280.125;36609 B17280.95;37600 B\
      17280.141;41999 B17280.98;41999 B17280.127;42809 B17280.99;37731 B17280.142;42519 B17280\
      .102;42519 B17280.183;43283 B17280.103;43010 B17280.143;46697 B17280.106;46697 B17280.13\
      1;47076 B17280.107;40465 B17280.144;45504 B17280.110;45504 B17280.133;46124 B17280.111;4\
      3017 B17280.145;46721 B17280.114;46721 B17280.135;47083 B17280.115;43173 B17280.146;4738\
      3 B17280.118;47383 B17280.184;47524 B17280.119;43568 B17280.147;47635 B17280.122;47635 B\
      17280.139;47699 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15209 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-79173) 4194304, degreeTerms% "15209 1;1521\
    2 -1;30628 -1;34148 -2;36616 -1;37600 -1;41999 -2;42809 -1;40446 -1;45478 -2;46115 -1;4301\
    0 -1;46697 -2;47076 -1;37750 -1;42548 -2;43301 -1;43017 -1;46721 -2;47083 -1;43185 -1;4740\
    6 -2;47534 -1;43568 -1;47635 -2;47699 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15212 B17280.91;30628 B17280.148;34148 B17280.96;34148 B17280.126;36616 B17280.97;37600 B\
      17280.141;41999 B17280.98;41999 B17280.127;42809 B17280.99;40446 B17280.149;45478 B17280\
      .104;45478 B17280.130;46115 B17280.105;43010 B17280.143;46697 B17280.106;46697 B17280.13\
      1;47076 B17280.107;37750 B17280.150;42548 B17280.112;42548 B17280.134;43301 B17280.113;4\
      3017 B17280.145;46721 B17280.114;46721 B17280.135;47083 B17280.115;43185 B17280.151;4740\
      6 B17280.120;47406 B17280.138;47534 B17280.157;43568 B17280.147;47635 B17280.122;47635 B\
      17280.139;47699 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15209 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-326853) 16777216, degreeTerms% "15209 1;15211 \
    -1;36864 -1;39519 -2;41838 -1;37731 -1;42519 -2;43283 -1;40446 -1;45478 -2;46115 -1;43010 -1;4\
    6697 -2;47076 -1;40635 -1;46399 -2;47312 -1;43173 -1;47383 -2;47524 -1;43185 -1;47406 -2;4753\
    4 -1;43568 -1;47635 -2;47699 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15211 B17280.91;36864 B17280.152;39519 B17280.100;39519 B17280.128;41838 B17280.193;37731 B172\
    80.142;42519 B17280.102;42519 B17280.183;43283 B17280.103;40446 B17280.149;45478 B17280.104;45\
    478 B17280.130;46115 B17280.105;43010 B17280.143;46697 B17280.106;46697 B17280.131;47076 B1728\
    0.107;40635 B17280.153;46399 B17280.116;46399 B17280.136;47312 B17280.194;43173 B17280.146;473\
    83 B17280.118;47383 B17280.184;47524 B17280.119;43185 B17280.151;47406 B17280.120;47406 B17280\
    .138;47534 B17280.157;43568 B17280.147;47635 B17280.122;47635 B17280.139;47699 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15209 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-77325) 4194304, degreeTerms% "15209 1;1521\
    0 -1;36908 -1;39557 -2;41855 -1;40465 -1;45504 -2;46124 -1;37750 -1;42548 -2;43301 -1;4301\
    7 -1;46721 -2;47083 -1;40635 -1;46399 -2;47312 -1;43173 -1;47383 -2;47524 -1;43185 -1;4740\
    6 -2;47534 -1;43568 -1;47635 -2;47699 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15210 B17280.91;36908 B17280.154;39557 B17280.108;39557 B17280.132;41855 B17280.160;40465 B172\
    80.144;45504 B17280.110;45504 B17280.133;46124 B17280.111;37750 B17280.150;42548 B17280.112;42\
    548 B17280.134;43301 B17280.113;43017 B17280.145;46721 B17280.114;46721 B17280.135;47083 B1728\
    0.115;40635 B17280.153;46399 B17280.116;46399 B17280.136;47312 B17280.194;43173 B17280.146;473\
    83 B17280.118;47383 B17280.184;47524 B17280.119;43185 B17280.151;47406 B17280.120;47406 B17280\
    .138;47534 B17280.157;43568 B17280.147;47635 B17280.122;47635 B17280.139;47699 B17280.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17440


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15215 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1055707) 67108864, degreeTerms% "15215 1;15218 \
    -1;27214 -1;30253 -1;34138 -1;36610 -2;34147 -1;42000 -1;42810 -1;39524 -1;41841 -2;42521 -1;4\
    3285 -2;45481 -1;46117 -2;46698 -1;47077 -2;39552 -1;45501 -1;42546 -1;46720 -1;46402 -1;4731\
    3 -1;47384 -1;47526 -2;47405 -1;47636 -1;47700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15218 B17280.169;27214 B17280.92;30253 B17280.93;34138 B17280.94;36610 B17280.95;34147 B17280.\
    96;36610 B17280.170;42000 B17280.98;42810 B17280.99;39524 B17280.100;41841 B17280.193;42521 B1\
    7280.102;43285 B17280.103;45481 B17280.104;46117 B17280.105;46698 B17280.106;47077 B17280.107;\
    39552 B17280.108;41841 B17280.187;45501 B17280.110;46117 B17280.172;42546 B17280.112;43285 B17\
    280.174;46720 B17280.114;47077 B17280.175;46402 B17280.116;47313 B17280.194;47384 B17280.118;4\
    7526 B17280.119;47405 B17280.120;47526 B17280.177;47636 B17280.122;47700 B17280.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15215 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1055707) 67108864, degreeTerms% "15215 1;15218 \
    -1;27214 -1;30253 -1;34147 -1;36610 -2;34138 -1;42000 -1;42810 -1;39552 -1;41841 -2;42546 -1;4\
    3285 -2;45501 -1;46117 -2;46720 -1;47077 -2;39524 -1;45481 -1;42521 -1;46698 -1;46402 -1;4731\
    3 -1;47405 -1;47526 -2;47384 -1;47636 -1;47700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15218 B17280.169;27214 B17280.92;30253 B17280.93;34138 B17280.94;36610 B17280.95;34147 B17280.\
    96;36610 B17280.170;42000 B17280.98;42810 B17280.99;39524 B17280.100;41841 B17280.193;42521 B1\
    7280.102;43285 B17280.103;45481 B17280.104;46117 B17280.105;46698 B17280.106;47077 B17280.107;\
    39552 B17280.108;41841 B17280.187;45501 B17280.110;46117 B17280.172;42546 B17280.112;43285 B17\
    280.174;46720 B17280.114;47077 B17280.175;46402 B17280.116;47313 B17280.194;47384 B17280.118;4\
    7526 B17280.119;47405 B17280.120;47526 B17280.177;47636 B17280.122;47700 B17280.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15215 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-257261) 16777216, degreeTerms% "15215 1;15217 -\
    1;30625 -1;34138 -1;34147 -1;36610 -1;37601 -1;42000 -2;42810 -1;37737 -1;42521 -1;42546 -1;43\
    285 -1;43013 -2;46698 -2;46720 -2;47077 -2;40452 -1;45501 -1;45481 -1;46117 -1;43176 -1;47384 \
    -1;47405 -1;47526 -1;43570 -1;47636 -2;47700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15217 B17280.169;30625 B17280.140;34138 B17280.94;34147 B17280.125;36610 B17280.95;37601 B1728\
    0.141;42000 B17280.98;42000 B17280.178;42810 B17280.99;37737 B17280.142;42521 B17280.102;4254\
    6 B17280.183;43285 B17280.103;43013 B17280.143;46698 B17280.106;46720 B17280.131;47077 B17280.\
    107;40452 B17280.195;45501 B17280.110;45481 B17280.133;46117 B17280.172;43013 B17280.179;4672\
    0 B17280.114;46698 B17280.135;47077 B17280.175;43176 B17280.146;47384 B17280.118;47405 B17280.\
    184;47526 B17280.119;43570 B17280.147;47636 B17280.122;47636 B17280.180;47700 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15215 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-257261) 16777216, degreeTerms% "15215 1;15217 -\
    1;30625 -1;34147 -1;34138 -1;36610 -1;37601 -1;42000 -2;42810 -1;40452 -1;45481 -1;45501 -1;46\
    117 -1;43013 -2;46698 -2;46720 -2;47077 -2;37737 -1;42546 -1;42521 -1;43285 -1;43176 -1;47405 \
    -1;47384 -1;47526 -1;43570 -1;47636 -2;47700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15217 B17280.169;30625 B17280.140;34138 B17280.94;34147 B17280.125;36610 B17280.95;37601 B1728\
    0.141;42000 B17280.98;42000 B17280.178;42810 B17280.99;37737 B17280.142;42521 B17280.102;4254\
    6 B17280.183;43285 B17280.103;43013 B17280.143;46698 B17280.106;46720 B17280.131;47077 B17280.\
    107;40452 B17280.195;45501 B17280.110;45481 B17280.133;46117 B17280.172;43013 B17280.179;4672\
    0 B17280.114;46698 B17280.135;47077 B17280.175;43176 B17280.146;47384 B17280.118;47405 B17280.\
    184;47526 B17280.119;43570 B17280.147;47636 B17280.122;47636 B17280.180;47700 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15215 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-946661) 67108864, degreeTerms% "15215 1;15216 -\
    1;36874 -1;39524 -1;39552 -1;41841 -1;37737 -1;42521 -1;42546 -1;43285 -1;40452 -1;45481 -1;45\
    501 -1;46117 -1;43013 -1;46698 -1;46720 -1;47077 -1;40638 -1;46402 -2;47313 -1;43176 -2;47384 \
    -2;47405 -2;47526 -2;43570 -1;47636 -2;47700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15216 B17280.169;36874 B17280.152;39524 B17280.100;39552 B17280.128;41841 B17280.193;37737 B17\
    280.142;42521 B17280.102;42546 B17280.183;43285 B17280.103;40452 B17280.149;45481 B17280.104;4\
    5501 B17280.130;46117 B17280.105;43013 B17280.143;46698 B17280.106;46720 B17280.131;47077 B172\
    80.107;40638 B17280.153;46402 B17280.116;46402 B17280.164;47313 B17280.194;43176 B17280.146;47\
    384 B17280.118;47405 B17280.184;47526 B17280.119;43176 B17280.182;47405 B17280.120;47384 B1728\
    0.138;47526 B17280.177;43570 B17280.147;47636 B17280.122;47636 B17280.180;47700 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15215 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-946661) 67108864, degreeTerms% "15215 1;15216 -\
    1;36874 -1;39552 -1;39524 -1;41841 -1;40452 -1;45501 -1;45481 -1;46117 -1;37737 -1;42546 -1;42\
    521 -1;43285 -1;43013 -1;46720 -1;46698 -1;47077 -1;40638 -1;46402 -2;47313 -1;43176 -2;47384 \
    -2;47405 -2;47526 -2;43570 -1;47636 -2;47700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15216 B17280.169;36874 B17280.152;39524 B17280.100;39552 B17280.128;41841 B17280.193;37737 B17\
    280.142;42521 B17280.102;42546 B17280.183;43285 B17280.103;40452 B17280.149;45481 B17280.104;4\
    5501 B17280.130;46117 B17280.105;43013 B17280.143;46698 B17280.106;46720 B17280.131;47077 B172\
    80.107;40638 B17280.153;46402 B17280.116;46402 B17280.164;47313 B17280.194;43176 B17280.146;47\
    384 B17280.118;47405 B17280.184;47526 B17280.119;43176 B17280.182;47405 B17280.120;47384 B1728\
    0.138;47526 B17280.177;43570 B17280.147;47636 B17280.122;47636 B17280.180;47700 B17280.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15219 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-598957) 33554432, degreeTerms% "15219 1;15225 -\
    1;27215 -1;30255 -1;34133 -1;36611 -1;34143 -1;36618 -1;41992 -1;42811 -1;39525 -1;41845 -1;42\
    516 -1;43286 -1;45476 -1;46118 -1;46693 -1;47078 -1;39558 -1;41859 -1;45499 -1;46125 -1;42528 \
    -1;43302 -1;46716 -1;47084 -1;46407 -1;47317 -1;47382 -1;47528 -1;47404 -1;47536 -1;47637 -1;4\
    7701 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15225 B17280.91;27215 B17280.92;30255 B17280.93;34133 B17280.94;36611 B17280.95;34143 B17280.9\
    6;36618 B17280.97;41992 B17280.98;42811 B17280.99;39525 B17280.100;41845 B17280.193;42516 B172\
    80.102;43286 B17280.103;45476 B17280.104;46118 B17280.105;46693 B17280.106;47078 B17280.107;39\
    558 B17280.108;41859 B17280.160;45499 B17280.110;46125 B17280.111;42528 B17280.173;43302 B1728\
    0.113;46716 B17280.114;47084 B17280.115;46407 B17280.116;47317 B17280.161;47382 B17280.118;475\
    28 B17280.119;47404 B17280.120;47536 B17280.157;47637 B17280.122;47701 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15219 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1065481) 67108864, degreeTerms% "15219 1;15\
    224 -1;27232 -1;30255 -1;34171 -1;36611 -1;34172 -1;36618 -1;42011 -1;42811 -1;39575 -1;41\
    845 -1;42530 -1;43286 -1;45535 -1;46118 -1;46739 -1;47078 -1;39600 -1;41859 -1;45538 -1;46\
    125 -1;42534 -1;43302 -1;46740 -1;47084 -1;46434 -1;47317 -1;47413 -1;47528 -1;47416 -1;47\
    536 -1;47649 -1;47701 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15224 B17280.91;27232 B17280.124;30255 B17280.93;34171 B17280.125;36611 B17280.95;34172 B\
      17280.126;36618 B17280.97;42011 B17280.127;42811 B17280.99;39575 B17280.128;41845 B17280\
      .193;42530 B17280.129;43286 B17280.103;45535 B17280.130;46118 B17280.105;46739 B17280.13\
      1;47078 B17280.107;39600 B17280.132;41859 B17280.160;45538 B17280.133;46125 B17280.111;4\
      2534 B17280.158;43302 B17280.113;46740 B17280.135;47084 B17280.115;46434 B17280.136;4731\
      7 B17280.161;47413 B17280.137;47528 B17280.119;47416 B17280.159;47536 B17280.157;47649 B\
      17280.139;47701 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15219 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-15931) 1048576, degreeTerms% "15219 1;1522\
    3 -1;30601 -1;34133 -1;34171 -1;36611 -1;37575 -1;41992 -1;42011 -1;42811 -1;37712 -1;4251\
    6 -1;42530 -1;43286 -1;42960 -1;46693 -1;46739 -1;47078 -1;40427 -1;45499 -1;45538 -1;4612\
    5 -1;42962 -1;46716 -1;46740 -1;47084 -1;43142 -1;47382 -1;47413 -1;47528 -1;43552 -1;4763\
    7 -1;47649 -1;47701 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15223 B17280.91;30601 B17280.140;34133 B17280.94;34171 B17280.125;36611 B17280.95;37575 B\
      17280.141;41992 B17280.98;42011 B17280.127;42811 B17280.99;37712 B17280.142;42516 B17280\
      .102;42530 B17280.129;43286 B17280.103;42960 B17280.143;46693 B17280.106;46739 B17280.13\
      1;47078 B17280.107;40427 B17280.144;45499 B17280.110;45538 B17280.133;46125 B17280.111;4\
      2962 B17280.145;46716 B17280.114;46740 B17280.135;47084 B17280.115;43142 B17280.146;4738\
      2 B17280.118;47413 B17280.137;47528 B17280.119;43552 B17280.147;47637 B17280.122;47649 B\
      17280.139;47701 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15219 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-513903) 33554432, degreeTerms% "15219 1;15222 -\
    1;30602 -1;34143 -1;34172 -1;36618 -1;37575 -1;41992 -1;42011 -1;42811 -1;40423 -1;45476 -1;45\
    535 -1;46118 -1;42960 -1;46693 -1;46739 -1;47078 -1;37716 -1;42528 -1;42534 -1;43302 -1;42962 \
    -1;46716 -1;46740 -1;47084 -1;43144 -1;47404 -1;47416 -1;47536 -1;43552 -1;47637 -1;47649 -1;4\
    7701 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15222 B17280.91;30602 B17280.148;34143 B17280.96;34172 B17280.126;36618 B17280.97;37575 B\
      17280.141;41992 B17280.98;42011 B17280.127;42811 B17280.99;40423 B17280.149;45476 B17280\
      .104;45535 B17280.130;46118 B17280.105;42960 B17280.143;46693 B17280.106;46739 B17280.13\
      1;47078 B17280.107;37716 B17280.150;42528 B17280.173;42534 B17280.158;43302 B17280.113;4\
      2962 B17280.145;46716 B17280.114;46740 B17280.135;47084 B17280.115;43144 B17280.151;4740\
      4 B17280.120;47416 B17280.159;47536 B17280.157;43552 B17280.147;47637 B17280.122;47649 B\
      17280.139;47701 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15219 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-34441) 2097152, degreeTerms% "15219 1;1522\
    1 -1;36869 -1;39525 -1;39575 -1;41845 -1;37712 -1;42516 -1;42530 -1;43286 -1;40423 -1;4547\
    6 -1;45535 -1;46118 -1;42960 -1;46693 -1;46739 -1;47078 -1;40640 -1;46407 -1;46434 -1;4731\
    7 -1;43142 -1;47382 -1;47413 -1;47528 -1;43144 -1;47404 -1;47416 -1;47536 -1;43552 -1;4763\
    7 -1;47649 -1;47701 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15221 B17280.91;36869 B17280.152;39525 B17280.100;39575 B17280.128;41845 B17280.193;37712 B172\
    80.142;42516 B17280.102;42530 B17280.129;43286 B17280.103;40423 B17280.149;45476 B17280.104;45\
    535 B17280.130;46118 B17280.105;42960 B17280.143;46693 B17280.106;46739 B17280.131;47078 B1728\
    0.107;40640 B17280.153;46407 B17280.116;46434 B17280.136;47317 B17280.161;43142 B17280.146;473\
    82 B17280.118;47413 B17280.137;47528 B17280.119;43144 B17280.151;47404 B17280.120;47416 B17280\
    .159;47536 B17280.157;43552 B17280.147;47637 B17280.122;47649 B17280.139;47701 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15219 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-917103) 67108864, degreeTerms% "15219 1;15\
    220 -1;36899 -1;39558 -1;39600 -1;41859 -1;40427 -1;45499 -1;45538 -1;46125 -1;37716 -1;42\
    528 -1;42534 -1;43302 -1;42962 -1;46716 -1;46740 -1;47084 -1;40640 -1;46407 -1;46434 -1;47\
    317 -1;43142 -1;47382 -1;47413 -1;47528 -1;43144 -1;47404 -1;47416 -1;47536 -1;43552 -1;47\
    637 -1;47649 -1;47701 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15220 B17280.91;36899 B17280.154;39558 B17280.108;39600 B17280.132;41859 B17280.160;40427 B172\
    80.144;45499 B17280.110;45538 B17280.133;46125 B17280.111;37716 B17280.150;42528 B17280.173;42\
    534 B17280.158;43302 B17280.113;42962 B17280.145;46716 B17280.114;46740 B17280.135;47084 B1728\
    0.115;40640 B17280.153;46407 B17280.116;46434 B17280.136;47317 B17280.161;43142 B17280.146;473\
    82 B17280.118;47413 B17280.137;47528 B17280.119;43144 B17280.151;47404 B17280.120;47416 B17280\
    .159;47536 B17280.157;43552 B17280.147;47637 B17280.122;47649 B17280.139;47701 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15226 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1061) 131072, degreeTerms% "15226 1;15232 \
    -1;27216 -1;30256 -1;34134 -1;36612 -1;34149 -1;36621 -1;41994 -1;42813 -1;39526 -1;41846 \
    -1;42518 -1;43287 -1;45482 -1;46119 -1;46695 -1;47079 -1;39553 -1;41857 -1;45497 -1;46127 \
    -1;42549 -1;43304 -1;46722 -1;47087 -1;46403 -1;47316 -1;47381 -1;47529 -1;47409 -1;47538 \
    -1;47638 -1;47702 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15232 B17280.91;27216 B17280.92;30256 B17280.93;34134 B17280.94;36612 B17280.95;34149 B17280.9\
    6;36621 B17280.97;41994 B17280.98;42813 B17280.99;39526 B17280.100;41846 B17280.193;42518 B172\
    80.102;43287 B17280.103;45482 B17280.104;46119 B17280.105;46695 B17280.106;47079 B17280.107;39\
    553 B17280.108;41857 B17280.160;45497 B17280.110;46127 B17280.111;42549 B17280.112;43304 B1728\
    0.113;46722 B17280.114;47087 B17280.115;46403 B17280.116;47316 B17280.194;47381 B17280.118;475\
    29 B17280.119;47409 B17280.120;47538 B17280.157;47638 B17280.122;47702 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15226 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-862885) 33554432, degreeTerms% "15226 1;15\
    231 -1;27233 -1;30256 -1;34177 -1;36612 -1;34193 -1;36621 -1;42024 -1;42813 -1;39576 -1;41\
    846 -1;42539 -1;43287 -1;45550 -1;46119 -1;46754 -1;47079 -1;39581 -1;41857 -1;45523 -1;46\
    127 -1;42557 -1;43304 -1;46771 -1;47087 -1;46430 -1;47316 -1;47395 -1;47529 -1;47426 -1;47\
    538 -1;47650 -1;47702 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15231 B17280.91;27233 B17280.124;30256 B17280.93;34177 B17280.125;36612 B17280.95;34193 B\
      17280.126;36621 B17280.97;42024 B17280.127;42813 B17280.99;39576 B17280.128;41846 B17280\
      .193;42539 B17280.129;43287 B17280.103;45550 B17280.130;46119 B17280.105;46754 B17280.13\
      1;47079 B17280.107;39581 B17280.132;41857 B17280.160;45523 B17280.133;46127 B17280.111;4\
      2557 B17280.158;43304 B17280.113;46771 B17280.135;47087 B17280.115;46430 B17280.136;4731\
      6 B17280.194;47395 B17280.137;47529 B17280.119;47426 B17280.138;47538 B17280.157;47650 B\
      17280.139;47702 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15226 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2063319) 67108864, degreeTerms% "15226 1;1\
    5230 -1;30607 -1;34134 -1;34177 -1;36612 -1;37592 -1;41994 -1;42024 -1;42813 -1;37719 -1;4\
    2518 -1;42539 -1;43287 -1;42969 -1;46695 -1;46754 -1;47079 -1;40419 -1;45497 -1;45523 -1;4\
    6127 -1;42996 -1;46722 -1;46771 -1;47087 -1;43133 -1;47381 -1;47395 -1;47529 -1;43557 -1;4\
    7638 -1;47650 -1;47702 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15230 B17280.91;30607 B17280.140;34134 B17280.94;34177 B17280.125;36612 B17280.95;37592 B\
      17280.141;41994 B17280.98;42024 B17280.127;42813 B17280.99;37719 B17280.142;42518 B17280\
      .102;42539 B17280.129;43287 B17280.103;42969 B17280.143;46695 B17280.106;46754 B17280.13\
      1;47079 B17280.107;40419 B17280.144;45497 B17280.110;45523 B17280.133;46127 B17280.111;4\
      2996 B17280.145;46722 B17280.114;46771 B17280.135;47087 B17280.115;43133 B17280.146;4738\
      1 B17280.118;47395 B17280.137;47529 B17280.119;43557 B17280.147;47638 B17280.122;47650 B\
      17280.139;47702 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15226 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-157495) 8388608, degreeTerms% "15226 1;15229 -\
    1;30629 -1;34149 -1;34193 -1;36621 -1;37592 -1;41994 -1;42024 -1;42813 -1;40448 -1;45482 -1;45\
    550 -1;46119 -1;42969 -1;46695 -1;46754 -1;47079 -1;37741 -1;42549 -1;42557 -1;43304 -1;42996 \
    -1;46722 -1;46771 -1;47087 -1;43169 -1;47409 -1;47426 -1;47538 -1;43557 -1;47638 -1;47650 -1;4\
    7702 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15229 B17280.91;30629 B17280.148;34149 B17280.96;34193 B17280.126;36621 B17280.97;37592 B\
      17280.141;41994 B17280.98;42024 B17280.127;42813 B17280.99;40448 B17280.149;45482 B17280\
      .104;45550 B17280.130;46119 B17280.105;42969 B17280.143;46695 B17280.106;46754 B17280.13\
      1;47079 B17280.107;37741 B17280.150;42549 B17280.112;42557 B17280.158;43304 B17280.113;4\
      2996 B17280.145;46722 B17280.114;46771 B17280.135;47087 B17280.115;43169 B17280.151;4740\
      9 B17280.120;47426 B17280.138;47538 B17280.157;43557 B17280.147;47638 B17280.122;47650 B\
      17280.139;47702 B17280.123"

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

end EN.Certificate.ReplayDegreeRows.Rows17440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17456


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15226 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1103095) 67108864, degreeTerms% "15226 1;15\
    228 -1;36870 -1;39526 -1;39576 -1;41846 -1;37719 -1;42518 -1;42539 -1;43287 -1;40448 -1;45\
    482 -1;45550 -1;46119 -1;42969 -1;46695 -1;46754 -1;47079 -1;40629 -1;46403 -1;46430 -1;47\
    316 -1;43133 -1;47381 -1;47395 -1;47529 -1;43169 -1;47409 -1;47426 -1;47538 -1;43557 -1;47\
    638 -1;47650 -1;47702 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15228 B17280.91;36870 B17280.152;39526 B17280.100;39576 B17280.128;41846 B17280.193;37719 B172\
    80.142;42518 B17280.102;42539 B17280.129;43287 B17280.103;40448 B17280.149;45482 B17280.104;45\
    550 B17280.130;46119 B17280.105;42969 B17280.143;46695 B17280.106;46754 B17280.131;47079 B1728\
    0.107;40629 B17280.165;46403 B17280.116;46430 B17280.136;47316 B17280.194;43133 B17280.146;473\
    81 B17280.118;47395 B17280.137;47529 B17280.119;43169 B17280.151;47409 B17280.120;47426 B17280\
    .138;47538 B17280.157;43557 B17280.147;47638 B17280.122;47650 B17280.139;47702 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15226 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1139017) 67108864, degreeTerms% "15226 1;15\
    227 -1;36881 -1;39553 -1;39581 -1;41857 -1;40419 -1;45497 -1;45523 -1;46127 -1;37741 -1;42\
    549 -1;42557 -1;43304 -1;42996 -1;46722 -1;46771 -1;47087 -1;40629 -1;46403 -1;46430 -1;47\
    316 -1;43133 -1;47381 -1;47395 -1;47529 -1;43169 -1;47409 -1;47426 -1;47538 -1;43557 -1;47\
    638 -1;47650 -1;47702 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15227 B17280.91;36881 B17280.154;39553 B17280.108;39581 B17280.132;41857 B17280.160;40419 B172\
    80.144;45497 B17280.110;45523 B17280.133;46127 B17280.111;37741 B17280.150;42549 B17280.112;42\
    557 B17280.158;43304 B17280.113;42996 B17280.145;46722 B17280.114;46771 B17280.135;47087 B1728\
    0.115;40629 B17280.165;46403 B17280.116;46430 B17280.136;47316 B17280.194;43133 B17280.146;473\
    81 B17280.118;47395 B17280.137;47529 B17280.119;43169 B17280.151;47409 B17280.120;47426 B17280\
    .138;47538 B17280.157;43557 B17280.147;47638 B17280.122;47650 B17280.139;47702 B17280.123"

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
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15233 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-191651) 16777216, degreeTerms% "15233 1;15239 -\
    1;27217 -1;30257 -1;34139 -1;36613 -1;34144 -1;36619 -1;41997 -1;42815 -1;39520 -1;41843 -1;42\
    522 -1;43288 -1;45474 -1;46120 -1;46699 -1;47081 -1;39559 -1;41860 -1;45505 -1;46126 -1;42537 \
    -1;43303 -1;46718 -1;47085 -1;46400 -1;47315 -1;47387 -1;47532 -1;47392 -1;47537 -1;47639 -1;4\
    7703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15239 B17280.91;27217 B17280.92;30257 B17280.93;34139 B17280.94;36613 B17280.95;34144 B17280.9\
    6;36619 B17280.97;41997 B17280.98;42815 B17280.99;39520 B17280.100;41843 B17280.193;42522 B172\
    80.102;43288 B17280.103;45474 B17280.104;46120 B17280.105;46699 B17280.106;47081 B17280.107;39\
    559 B17280.108;41860 B17280.160;45505 B17280.110;46126 B17280.111;42537 B17280.173;43303 B1728\
    0.113;46718 B17280.114;47085 B17280.115;46400 B17280.116;47315 B17280.194;47387 B17280.118;475\
    32 B17280.119;47392 B17280.176;47537 B17280.157;47639 B17280.122;47703 B17280.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15233 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-225797) 8388608, degreeTerms% "15233 1;1523\
    8 -1;27234 -1;30257 -1;34191 -1;36613 -1;34178 -1;36619 -1;42025 -1;42815 -1;39570 -1;4184\
    3 -1;42552 -1;43288 -1;45520 -1;46120 -1;46767 -1;47081 -1;39601 -1;41860 -1;45559 -1;4612\
    6 -1;42543 -1;43303 -1;46755 -1;47085 -1;46427 -1;47315 -1;47421 -1;47532 -1;47398 -1;4753\
    7 -1;47651 -1;47703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15238 B17280.91;27234 B17280.124;30257 B17280.93;34191 B17280.125;36613 B17280.95;34178 B\
      17280.126;36619 B17280.97;42025 B17280.178;42815 B17280.99;39570 B17280.128;41843 B17280\
      .193;42552 B17280.129;43288 B17280.103;45520 B17280.130;46120 B17280.105;46767 B17280.13\
      1;47081 B17280.107;39601 B17280.132;41860 B17280.160;45559 B17280.133;46126 B17280.111;4\
      2543 B17280.158;43303 B17280.113;46755 B17280.135;47085 B17280.115;46427 B17280.136;4731\
      5 B17280.194;47421 B17280.137;47532 B17280.119;47398 B17280.159;47537 B17280.157;47651 B\
      17280.139;47703 B17280.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15233 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-514621) 33554432, degreeTerms% "15233 1;15237 -\
    1;30626 -1;34139 -1;34191 -1;36613 -1;37593 -1;41997 -1;42025 -1;42815 -1;37732 -1;42522 -1;42\
    552 -1;43288 -1;42994 -1;46699 -1;46767 -1;47081 -1;40459 -1;45505 -1;45559 -1;46126 -1;42971 \
    -1;46718 -1;46755 -1;47085 -1;43167 -1;47387 -1;47421 -1;47532 -1;43558 -1;47639 -1;47651 -1;4\
    7703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15237 B17280.91;30626 B17280.140;34139 B17280.94;34191 B17280.125;36613 B17280.95;37593 B\
      17280.196;41997 B17280.98;42025 B17280.178;42815 B17280.99;37732 B17280.142;42522 B17280\
      .102;42552 B17280.129;43288 B17280.103;42994 B17280.143;46699 B17280.106;46767 B17280.13\
      1;47081 B17280.107;40459 B17280.144;45505 B17280.110;45559 B17280.133;46126 B17280.111;4\
      2971 B17280.145;46718 B17280.114;46755 B17280.135;47085 B17280.115;43167 B17280.146;4738\
      7 B17280.118;47421 B17280.137;47532 B17280.119;43558 B17280.192;47639 B17280.122;47651 B\
      17280.139;47703 B17280.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15233 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1139253) 67108864, degreeTerms% "15233 1;15\
    236 -1;30608 -1;34144 -1;34178 -1;36619 -1;37593 -1;41997 -1;42025 -1;42815 -1;40415 -1;45\
    474 -1;45520 -1;46120 -1;42994 -1;46699 -1;46767 -1;47081 -1;37723 -1;42537 -1;42543 -1;43\
    303 -1;42971 -1;46718 -1;46755 -1;47085 -1;43135 -1;47392 -1;47398 -1;47537 -1;43558 -1;47\
    639 -1;47651 -1;47703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15236 B17280.91;30608 B17280.148;34144 B17280.96;34178 B17280.126;36619 B17280.97;37593 B\
      17280.196;41997 B17280.98;42025 B17280.178;42815 B17280.99;40415 B17280.149;45474 B17280\
      .104;45520 B17280.130;46120 B17280.105;42994 B17280.143;46699 B17280.106;46767 B17280.13\
      1;47081 B17280.107;37723 B17280.150;42537 B17280.173;42543 B17280.158;43303 B17280.113;4\
      2971 B17280.145;46718 B17280.114;46755 B17280.135;47085 B17280.115;43135 B17280.151;4739\
      2 B17280.176;47398 B17280.159;47537 B17280.157;43558 B17280.192;47639 B17280.122;47651 B\
      17280.139;47703 B17280.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15233 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-373721) 33554432, degreeTerms% "15233 1;15235 -\
    1;36865 -1;39520 -1;39570 -1;41843 -1;37732 -1;42522 -1;42552 -1;43288 -1;40415 -1;45474 -1;45\
    520 -1;46120 -1;42994 -1;46699 -1;46767 -1;47081 -1;40626 -1;46400 -1;46427 -1;47315 -1;43167 \
    -1;47387 -1;47421 -1;47532 -1;43135 -1;47392 -1;47398 -1;47537 -1;43558 -1;47639 -1;47651 -1;4\
    7703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15235 B17280.91;36865 B17280.152;39520 B17280.100;39570 B17280.128;41843 B17280.193;37732 B172\
    80.142;42522 B17280.102;42552 B17280.129;43288 B17280.103;40415 B17280.149;45474 B17280.104;45\
    520 B17280.130;46120 B17280.105;42994 B17280.143;46699 B17280.106;46767 B17280.131;47081 B1728\
    0.107;40626 B17280.153;46400 B17280.116;46427 B17280.136;47315 B17280.194;43167 B17280.146;473\
    87 B17280.118;47421 B17280.137;47532 B17280.119;43135 B17280.151;47392 B17280.176;47398 B17280\
    .159;47537 B17280.157;43558 B17280.192;47639 B17280.122;47651 B17280.139;47703 B17280.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15233 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1394869) 67108864, degreeTerms% "15233 1;15\
    234 -1;36902 -1;39559 -1;39601 -1;41860 -1;40459 -1;45505 -1;45559 -1;46126 -1;37723 -1;42\
    537 -1;42543 -1;43303 -1;42971 -1;46718 -1;46755 -1;47085 -1;40626 -1;46400 -1;46427 -1;47\
    315 -1;43167 -1;47387 -1;47421 -1;47532 -1;43135 -1;47392 -1;47398 -1;47537 -1;43558 -1;47\
    639 -1;47651 -1;47703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15234 B17280.91;36902 B17280.154;39559 B17280.108;39601 B17280.132;41860 B17280.160;40459 B172\
    80.144;45505 B17280.110;45559 B17280.133;46126 B17280.111;37723 B17280.150;42537 B17280.173;42\
    543 B17280.158;43303 B17280.113;42971 B17280.145;46718 B17280.114;46755 B17280.135;47085 B1728\
    0.115;40626 B17280.153;46400 B17280.116;46427 B17280.136;47315 B17280.194;43167 B17280.146;473\
    87 B17280.118;47421 B17280.137;47532 B17280.119;43135 B17280.151;47392 B17280.176;47398 B17280\
    .159;47537 B17280.157;43558 B17280.192;47639 B17280.122;47651 B17280.139;47703 B17280.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15240 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1364235) 67108864, degreeTerms% "15240 1;15243 \
    -1;27235 -1;30262 -1;34167 -2;36622 -2;42007 -1;42816 -1;39602 -2;41861 -2;42524 -2;43305 -2;4\
    5533 -2;46129 -2;46735 -2;47088 -2;46450 -1;47318 -1;47411 -2;47543 -2;47652 -1;47704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15243 B17280.169;27235 B17280.92;30262 B17280.93;34167 B17280.94;36622 B17280.95;34167 B17280.\
    96;36622 B17280.97;42007 B17280.98;42816 B17280.99;39602 B17280.100;41861 B17280.101;42524 B17\
    280.167;43305 B17280.103;45533 B17280.104;46129 B17280.105;46735 B17280.106;47088 B17280.107;3\
    9602 B17280.108;41861 B17280.109;45533 B17280.110;46129 B17280.111;42524 B17280.173;43305 B172\
    80.113;46735 B17280.114;47088 B17280.115;46450 B17280.116;47318 B17280.156;47411 B17280.168;47\
    543 B17280.119;47411 B17280.176;47543 B17280.157;47652 B17280.122;47704 B17280.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1364235) 67108864, degreeTerms% "15240 1;15243 \
    -1;27235 -1;30262 -1;34167 -2;36622 -2;42007 -1;42816 -1;39602 -2;41861 -2;42524 -2;43305 -2;4\
    5533 -2;46129 -2;46735 -2;47088 -2;46450 -1;47318 -1;47411 -2;47543 -2;47652 -1;47704 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15240 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (39763) 33554432, degreeTerms% "15240 1;1524\
    2 -1;30597 -1;34167 -2;36622 -1;37571 -1;42007 -2;42816 -1;37709 -1;42524 -2;43305 -1;4295\
    3 -2;46735 -4;47088 -2;40420 -1;45533 -2;46129 -1;43138 -1;47411 -2;47543 -1;43549 -1;4765\
    2 -2;47704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15242 B17280.155;30597 B17280.140;34167 B17280.94;34167 B17280.125;36622 B17280.95;37571 B1728\
    0.141;42007 B17280.98;42007 B17280.127;42816 B17280.99;37709 B17280.142;42524 B17280.167;4252\
    4 B17280.129;43305 B17280.103;42953 B17280.143;46735 B17280.106;46735 B17280.131;47088 B17280.\
    107;40420 B17280.144;45533 B17280.110;45533 B17280.133;46129 B17280.111;42953 B17280.145;4673\
    5 B17280.114;46735 B17280.135;47088 B17280.115;43138 B17280.146;47411 B17280.168;47411 B17280.\
    137;47543 B17280.119;43549 B17280.147;47652 B17280.122;47652 B17280.139;47704 B17280.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15240 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (39763) 33554432, degreeTerms% "15240 1;1524\
    2 -1;30597 -1;34167 -2;36622 -1;37571 -1;42007 -2;42816 -1;40420 -1;45533 -2;46129 -1;4295\
    3 -2;46735 -4;47088 -2;37709 -1;42524 -2;43305 -1;43138 -1;47411 -2;47543 -1;43549 -1;4765\
    2 -2;47704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15242 B17280.155;30597 B17280.140;34167 B17280.94;34167 B17280.125;36622 B17280.95;37571 B1728\
    0.141;42007 B17280.98;42007 B17280.127;42816 B17280.99;37709 B17280.142;42524 B17280.167;4252\
    4 B17280.129;43305 B17280.103;42953 B17280.143;46735 B17280.106;46735 B17280.131;47088 B17280.\
    107;40420 B17280.144;45533 B17280.110;45533 B17280.133;46129 B17280.111;42953 B17280.145;4673\
    5 B17280.114;46735 B17280.135;47088 B17280.115;43138 B17280.146;47411 B17280.168;47411 B17280.\
    137;47543 B17280.119;43549 B17280.147;47652 B17280.122;47652 B17280.139;47704 B17280.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15240 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-803) 67108864, degreeTerms% "15240 1;15241 -1;\
    36896 -1;39602 -2;41861 -1;37709 -1;42524 -2;43305 -1;40420 -1;45533 -2;46129 -1;42953 -1;4673\
    5 -2;47088 -1;40650 -1;46450 -2;47318 -1;43138 -2;47411 -4;47543 -2;43549 -1;47652 -2;47704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15241 B17280.155;36896 B17280.152;39602 B17280.100;39602 B17280.128;41861 B17280.101;37709 B17\
    280.142;42524 B17280.167;42524 B17280.129;43305 B17280.103;40420 B17280.149;45533 B17280.104;4\
    5533 B17280.130;46129 B17280.105;42953 B17280.143;46735 B17280.106;46735 B17280.131;47088 B172\
    80.107;40650 B17280.153;46450 B17280.116;46450 B17280.136;47318 B17280.156;43138 B17280.146;47\
    411 B17280.168;47411 B17280.137;47543 B17280.119;43138 B17280.151;47411 B17280.176;47411 B1728\
    0.159;47543 B17280.157;43549 B17280.147;47652 B17280.122;47652 B17280.139;47704 B17280.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15240 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-803) 67108864, degreeTerms% "15240 1;15241 -1;\
    36896 -1;39602 -2;41861 -1;40420 -1;45533 -2;46129 -1;37709 -1;42524 -2;43305 -1;42953 -1;4673\
    5 -2;47088 -1;40650 -1;46450 -2;47318 -1;43138 -2;47411 -4;47543 -2;43549 -1;47652 -2;47704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15241 B17280.155;36896 B17280.152;39602 B17280.100;39602 B17280.128;41861 B17280.101;37709 B17\
    280.142;42524 B17280.167;42524 B17280.129;43305 B17280.103;40420 B17280.149;45533 B17280.104;4\
    5533 B17280.130;46129 B17280.105;42953 B17280.143;46735 B17280.106;46735 B17280.131;47088 B172\
    80.107;40650 B17280.153;46450 B17280.116;46450 B17280.136;47318 B17280.156;43138 B17280.146;47\
    411 B17280.168;47411 B17280.137;47543 B17280.119;43138 B17280.151;47411 B17280.176;47411 B1728\
    0.159;47543 B17280.157;43549 B17280.147;47652 B17280.122;47652 B17280.139;47704 B17280.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15244 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-505547) 67108864, degreeTerms% "15244 1;15\
    249 -1;27236 -1;30263 -1;34168 -1;36623 -1;34173 -1;36624 -1;42009 -1;42818 -1;39603 -1;41\
    862 -1;42525 -1;43307 -1;45539 -1;46130 -1;46737 -1;47090 -1;39582 -1;41863 -1;45518 -1;46\
    131 -1;42531 -1;43308 -1;46741 -1;47092 -1;46441 -1;47319 -1;47391 -1;47544 -1;47415 -1;47\
    547 -1;47653 -1;47705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15249 B17280.166;27236 B17280.92;30263 B17280.93;34168 B17280.94;36623 B17280.95;34173 B17280.\
    96;36624 B17280.97;42009 B17280.98;42818 B17280.99;39603 B17280.100;41862 B17280.101;42525 B17\
    280.167;43307 B17280.103;45539 B17280.104;46130 B17280.105;46737 B17280.106;47090 B17280.107;3\
    9582 B17280.108;41863 B17280.109;45518 B17280.110;46131 B17280.111;42531 B17280.173;43308 B172\
    80.113;46741 B17280.114;47092 B17280.115;46441 B17280.162;47319 B17280.117;47391 B17280.168;47\
    544 B17280.119;47415 B17280.176;47547 B17280.157;47653 B17280.122;47705 B17280.123"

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

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-505547) 67108864, degreeTerms% "15244 1;15\
    249 -1;27236 -1;30263 -1;34168 -1;36623 -1;34173 -1;36624 -1;42009 -1;42818 -1;39603 -1;41\
    862 -1;42525 -1;43307 -1;45539 -1;46130 -1;46737 -1;47090 -1;39582 -1;41863 -1;45518 -1;46\
    131 -1;42531 -1;43308 -1;46741 -1;47092 -1;46441 -1;47319 -1;47391 -1;47544 -1;47415 -1;47\
    547 -1;47653 -1;47705 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows17456
end
end

/- ENReplay.Batches.Degree.B0273 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17472


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15244 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1469941) 67108864, degreeTerms% "15244 1;15248 \
    -1;30598 -1;34168 -2;36623 -1;37573 -1;42009 -2;42818 -1;37710 -1;42525 -2;43307 -1;42954 -1;4\
    6737 -2;47090 -1;40412 -1;45518 -2;46131 -1;42957 -1;46741 -2;47092 -1;43129 -1;47391 -2;4754\
    4 -1;43550 -1;47653 -2;47705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15248 B17472.0;30598 B17472.1;34168 B17472.2;34168 B17472.3;36623 B17472.4;37573 B17472.5;4200\
    9 B17472.6;42009 B17472.7;42818 B17472.8;37710 B17472.9;42525 B17472.10;42525 B17472.11;43307 \
    B17472.12;42954 B17472.13;46737 B17472.14;46737 B17472.15;47090 B17472.16;40412 B17472.17;4551\
    8 B17472.18;45518 B17472.19;46131 B17472.20;42957 B17472.21;46741 B17472.22;46741 B17472.23;47\
    092 B17472.24;43129 B17472.25;47391 B17472.26;47391 B17472.27;47544 B17472.28;43550 B17472.29;\
    47653 B17472.30;47653 B17472.31;47705 B17472.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15244 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-382947) 33554432, degreeTerms% "15244 1;15247 -\
    1;30603 -1;34173 -2;36624 -1;37573 -1;42009 -2;42818 -1;40425 -1;45539 -2;46130 -1;42954 -1;46\
    737 -2;47090 -1;37713 -1;42531 -2;43308 -1;42957 -1;46741 -2;47092 -1;43141 -1;47415 -2;47547 \
    -1;43550 -1;47653 -2;47705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15247 B17472.0;30603 B17472.33;34173 B17472.34;34173 B17472.35;36624 B17472.36;37573 B174\
      72.5;42009 B17472.6;42009 B17472.7;42818 B17472.8;40425 B17472.37;45539 B17472.38;45539 \
      B17472.39;46130 B17472.40;42954 B17472.13;46737 B17472.14;46737 B17472.15;47090 B17472.1\
      6;37713 B17472.41;42531 B17472.42;42531 B17472.43;43308 B17472.44;42957 B17472.21;46741 \
      B17472.22;46741 B17472.23;47092 B17472.24;43141 B17472.45;47415 B17472.46;47415 B17472.4\
      7;47547 B17472.48;43550 B17472.29;47653 B17472.30;47653 B17472.31;47705 B17472.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15244 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-42203) 4194304, degreeTerms% "15244 1;1524\
    6 -1;36897 -1;39603 -2;41862 -1;37710 -1;42525 -2;43307 -1;40425 -1;45539 -2;46130 -1;4295\
    4 -1;46737 -2;47090 -1;40631 -1;46441 -2;47319 -1;43129 -1;47391 -2;47544 -1;43141 -1;4741\
    5 -2;47547 -1;43550 -1;47653 -2;47705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15246 B17472.0;36897 B17472.49;39603 B17472.50;39603 B17472.51;41862 B17472.52;37710 B17472.9;\
    42525 B17472.10;42525 B17472.11;43307 B17472.12;40425 B17472.37;45539 B17472.38;45539 B17472.3\
    9;46130 B17472.40;42954 B17472.13;46737 B17472.14;46737 B17472.15;47090 B17472.16;40631 B17472\
    .53;46441 B17472.54;46441 B17472.55;47319 B17472.56;43129 B17472.25;47391 B17472.26;47391 B174\
    72.27;47544 B17472.28;43141 B17472.45;47415 B17472.46;47415 B17472.47;47547 B17472.48;43550 B1\
    7472.29;47653 B17472.30;47653 B17472.31;47705 B17472.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15244 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-378067) 67108864, degreeTerms% "15244 1;15245 -\
    1;36878 -1;39582 -2;41863 -1;40412 -1;45518 -2;46131 -1;37713 -1;42531 -2;43308 -1;42957 -1;46\
    741 -2;47092 -1;40631 -1;46441 -2;47319 -1;43129 -1;47391 -2;47544 -1;43141 -1;47415 -2;47547 \
    -1;43550 -1;47653 -2;47705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15245 B17472.0;36878 B17472.57;39582 B17472.58;39582 B17472.59;41863 B17472.60;40412 B174\
      72.17;45518 B17472.18;45518 B17472.19;46131 B17472.20;37713 B17472.41;42531 B17472.42;42\
      531 B17472.43;43308 B17472.44;42957 B17472.21;46741 B17472.22;46741 B17472.23;47092 B174\
      72.24;40631 B17472.53;46441 B17472.54;46441 B17472.55;47319 B17472.56;43129 B17472.25;47\
      391 B17472.26;47391 B17472.27;47544 B17472.28;43141 B17472.45;47415 B17472.46;47415 B174\
      72.47;47547 B17472.48;43550 B17472.29;47653 B17472.30;47653 B17472.31;47705 B17472.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15250 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-167711) 8388608, degreeTerms% "15250 1;1525\
    5 -1;27237 -1;30264 -1;34174 -1;36625 -1;34194 -1;36628 -1;42020 -1;42823 -1;39604 -1;4186\
    5 -1;42535 -1;43310 -1;45560 -1;46133 -1;46752 -1;47094 -1;39577 -1;41861 -1;45516 -1;4613\
    6 -1;42554 -1;43312 -1;46774 -1;47099 -1;46435 -1;47318 -1;47389 -1;47548 -1;47428 -1;4755\
    1 -1;47654 -1;47706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15255 B17472.61;27237 B17472.62;30264 B17472.63;34174 B17472.2;36625 B17472.4;34194 B17472.34;\
    36628 B17472.36;42020 B17472.6;42823 B17472.8;39604 B17472.50;41865 B17472.52;42535 B17472.10;\
    43310 B17472.12;45560 B17472.38;46133 B17472.40;46752 B17472.14;47094 B17472.16;39577 B17472.5\
    8;41861 B17472.64;45516 B17472.18;46136 B17472.20;42554 B17472.42;43312 B17472.44;46774 B17472\
    .22;47099 B17472.24;46435 B17472.54;47318 B17472.65;47389 B17472.26;47548 B17472.28;47428 B174\
    72.46;47551 B17472.48;47654 B17472.30;47706 B17472.32"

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
noncomputable def row5 : WeightedRow := ⟨mkRat (-167711) 8388608, degreeTerms% "15250 1;1525\
    5 -1;27237 -1;30264 -1;34174 -1;36625 -1;34194 -1;36628 -1;42020 -1;42823 -1;39604 -1;4186\
    5 -1;42535 -1;43310 -1;45560 -1;46133 -1;46752 -1;47094 -1;39577 -1;41861 -1;45516 -1;4613\
    6 -1;42554 -1;43312 -1;46774 -1;47099 -1;46435 -1;47318 -1;47389 -1;47548 -1;47428 -1;4755\
    1 -1;47654 -1;47706 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15250 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1143775) 67108864, degreeTerms% "15250 1;15254 \
    -1;30604 -1;34174 -2;36625 -1;37588 -1;42020 -2;42823 -1;37717 -1;42535 -2;43310 -1;42963 -1;4\
    6752 -2;47094 -1;40411 -1;45516 -2;46136 -1;42991 -1;46774 -2;47099 -1;43128 -1;47389 -2;4754\
    8 -1;43553 -1;47654 -2;47706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15254 B17472.0;30604 B17472.1;34174 B17472.2;34174 B17472.3;36625 B17472.4;37588 B17472.5;4202\
    0 B17472.6;42020 B17472.7;42823 B17472.8;37717 B17472.9;42535 B17472.10;42535 B17472.11;43310 \
    B17472.12;42963 B17472.13;46752 B17472.14;46752 B17472.15;47094 B17472.16;40411 B17472.17;4551\
    6 B17472.18;45516 B17472.19;46136 B17472.20;42991 B17472.21;46774 B17472.22;46774 B17472.23;47\
    099 B17472.24;43128 B17472.25;47389 B17472.26;47389 B17472.27;47548 B17472.28;43553 B17472.29;\
    47654 B17472.30;47654 B17472.31;47706 B17472.32"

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
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15250 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1010175) 67108864, degreeTerms% "15250 1;15253 \
    -1;30630 -1;34194 -2;36628 -1;37588 -1;42020 -2;42823 -1;40457 -1;45560 -2;46133 -1;42963 -1;4\
    6752 -2;47094 -1;37738 -1;42554 -2;43312 -1;42991 -1;46774 -2;47099 -1;43166 -1;47428 -2;4755\
    1 -1;43553 -1;47654 -2;47706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15253 B17472.0;30630 B17472.33;34194 B17472.34;34194 B17472.35;36628 B17472.36;37588 B174\
      72.5;42020 B17472.6;42020 B17472.7;42823 B17472.8;40457 B17472.37;45560 B17472.38;45560 \
      B17472.39;46133 B17472.40;42963 B17472.13;46752 B17472.14;46752 B17472.15;47094 B17472.1\
      6;37738 B17472.41;42554 B17472.42;42554 B17472.43;43312 B17472.44;42991 B17472.21;46774 \
      B17472.22;46774 B17472.23;47099 B17472.24;43166 B17472.45;47428 B17472.46;47428 B17472.4\
      7;47551 B17472.48;43553 B17472.29;47654 B17472.30;47654 B17472.31;47706 B17472.32"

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
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15250 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1445209) 67108864, degreeTerms% "15250 1;15252 \
    -1;36900 -1;39604 -2;41865 -1;37717 -1;42535 -2;43310 -1;40457 -1;45560 -2;46133 -1;42963 -1;4\
    6752 -2;47094 -1;40625 -1;46435 -2;47318 -1;43128 -1;47389 -2;47548 -1;43166 -1;47428 -2;4755\
    1 -1;43553 -1;47654 -2;47706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15252 B17472.0;36900 B17472.49;39604 B17472.50;39604 B17472.51;41865 B17472.52;37717 B17472.9;\
    42535 B17472.10;42535 B17472.11;43310 B17472.12;40457 B17472.37;45560 B17472.38;45560 B17472.3\
    9;46133 B17472.40;42963 B17472.13;46752 B17472.14;46752 B17472.15;47094 B17472.16;40625 B17472\
    .53;46435 B17472.54;46435 B17472.55;47318 B17472.65;43128 B17472.25;47389 B17472.26;47389 B174\
    72.27;47548 B17472.28;43166 B17472.45;47428 B17472.46;47428 B17472.47;47551 B17472.48;43553 B1\
    7472.29;47654 B17472.30;47654 B17472.31;47706 B17472.32"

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
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15250 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1451503) 67108864, degreeTerms% "15250 1;15251 \
    -1;36875 -1;39577 -2;41861 -1;40411 -1;45516 -2;46136 -1;37738 -1;42554 -2;43312 -1;42991 -1;4\
    6774 -2;47099 -1;40625 -1;46435 -2;47318 -1;43128 -1;47389 -2;47548 -1;43166 -1;47428 -2;4755\
    1 -1;43553 -1;47654 -2;47706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15251 B17472.0;36875 B17472.57;39577 B17472.58;39577 B17472.59;41861 B17472.64;40411 B174\
      72.17;45516 B17472.18;45516 B17472.19;46136 B17472.20;37738 B17472.41;42554 B17472.42;42\
      554 B17472.43;43312 B17472.44;42991 B17472.21;46774 B17472.22;46774 B17472.23;47099 B174\
      72.24;40625 B17472.53;46435 B17472.54;46435 B17472.55;47318 B17472.65;43128 B17472.25;47\
      389 B17472.26;47389 B17472.27;47548 B17472.28;43166 B17472.45;47428 B17472.46;47428 B174\
      72.47;47551 B17472.48;43553 B17472.29;47654 B17472.30;47654 B17472.31;47706 B17472.32"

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
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15256 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-325151) 33554432, degreeTerms% "15256 1;15259 \
    -1;27238 -1;30265 -1;34179 -2;36627 -2;42022 -1;42824 -1;39583 -2;41864 -2;42540 -2;43311 -2;4\
    5524 -2;46134 -2;46756 -2;47096 -2;46437 -1;47320 -1;47397 -2;47550 -2;47655 -1;47707 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15259 B17472.66;27238 B17472.62;30265 B17472.63;34179 B17472.2;36627 B17472.4;34179 B17472.34;\
    36627 B17472.36;42022 B17472.6;42824 B17472.8;39583 B17472.50;41864 B17472.67;42540 B17472.10;\
    43311 B17472.12;45524 B17472.38;46134 B17472.40;46756 B17472.14;47096 B17472.16;39583 B17472.5\
    8;41864 B17472.64;45524 B17472.18;46134 B17472.20;42540 B17472.42;43311 B17472.44;46756 B17472\
    .22;47096 B17472.24;46437 B17472.68;47320 B17472.69;47397 B17472.26;47550 B17472.28;47397 B174\
    72.46;47550 B17472.48;47655 B17472.30;47707 B17472.32"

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

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-325151) 33554432, degreeTerms% "15256 1;15259 \
    -1;27238 -1;30265 -1;34179 -2;36627 -2;42022 -1;42824 -1;39583 -2;41864 -2;42540 -2;43311 -2;4\
    5524 -2;46134 -2;46756 -2;47096 -2;46437 -1;47320 -1;47397 -2;47550 -2;47655 -1;47707 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15256 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (173285) 67108864, degreeTerms% "15256 1;15258 -\
    1;30609 -1;34179 -2;36627 -1;37590 -1;42022 -2;42824 -1;37720 -1;42540 -2;43311 -1;42966 -2;46\
    756 -4;47096 -2;40417 -1;45524 -2;46134 -1;43132 -1;47397 -2;47550 -1;43555 -1;47655 -2;47707 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15258 B17472.70;30609 B17472.1;34179 B17472.2;34179 B17472.3;36627 B17472.4;37590 B17472.5;420\
    22 B17472.6;42022 B17472.7;42824 B17472.8;37720 B17472.9;42540 B17472.10;42540 B17472.11;4331\
    1 B17472.12;42966 B17472.13;46756 B17472.14;46756 B17472.15;47096 B17472.16;40417 B17472.17;45\
    524 B17472.18;45524 B17472.19;46134 B17472.20;42966 B17472.21;46756 B17472.22;46756 B17472.23;\
    47096 B17472.24;43132 B17472.25;47397 B17472.26;47397 B17472.27;47550 B17472.28;43555 B17472.2\
    9;47655 B17472.30;47655 B17472.31;47707 B17472.32"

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
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15256 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (173285) 67108864, degreeTerms% "15256 1;15258 -\
    1;30609 -1;34179 -2;36627 -1;37590 -1;42022 -2;42824 -1;40417 -1;45524 -2;46134 -1;42966 -2;46\
    756 -4;47096 -2;37720 -1;42540 -2;43311 -1;43132 -1;47397 -2;47550 -1;43555 -1;47655 -2;47707 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15258 B17472.70;30609 B17472.1;34179 B17472.2;34179 B17472.3;36627 B17472.4;37590 B17472.5;420\
    22 B17472.6;42022 B17472.7;42824 B17472.8;37720 B17472.9;42540 B17472.10;42540 B17472.11;4331\
    1 B17472.12;42966 B17472.13;46756 B17472.14;46756 B17472.15;47096 B17472.16;40417 B17472.17;45\
    524 B17472.18;45524 B17472.19;46134 B17472.20;42966 B17472.21;46756 B17472.22;46756 B17472.23;\
    47096 B17472.24;43132 B17472.25;47397 B17472.26;47397 B17472.27;47550 B17472.28;43555 B17472.2\
    9;47655 B17472.30;47655 B17472.31;47707 B17472.32"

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
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15256 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-509527) 67108864, degreeTerms% "15256 1;15257 \
    -1;36879 -1;39583 -2;41864 -1;37720 -1;42540 -2;43311 -1;40417 -1;45524 -2;46134 -1;42966 -1;4\
    6756 -2;47096 -1;40628 -1;46437 -2;47320 -1;43132 -2;47397 -4;47550 -2;43555 -1;47655 -2;4770\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15257 B17472.70;36879 B17472.49;39583 B17472.50;39583 B17472.51;41864 B17472.67;37720 B17\
      472.9;42540 B17472.10;42540 B17472.11;43311 B17472.12;40417 B17472.37;45524 B17472.38;45\
      524 B17472.39;46134 B17472.40;42966 B17472.13;46756 B17472.14;46756 B17472.15;47096 B174\
      72.16;40628 B17472.71;46437 B17472.68;46437 B17472.72;47320 B17472.69;43132 B17472.25;47\
      397 B17472.26;47397 B17472.27;47550 B17472.28;43132 B17472.45;47397 B17472.46;47397 B174\
      72.47;47550 B17472.48;43555 B17472.29;47655 B17472.30;47655 B17472.31;47707 B17472.32"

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
  DegreeReuse.fromVerified 4 ⟨7166, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15256 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-509527) 67108864, degreeTerms% "15256 1;15257 \
    -1;36879 -1;39583 -2;41864 -1;40417 -1;45524 -2;46134 -1;37720 -1;42540 -2;43311 -1;42966 -1;4\
    6756 -2;47096 -1;40628 -1;46437 -2;47320 -1;43132 -2;47397 -4;47550 -2;43555 -1;47655 -2;4770\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15257 B17472.70;36879 B17472.49;39583 B17472.50;39583 B17472.51;41864 B17472.67;37720 B17\
      472.9;42540 B17472.10;42540 B17472.11;43311 B17472.12;40417 B17472.37;45524 B17472.38;45\
      524 B17472.39;46134 B17472.40;42966 B17472.13;46756 B17472.14;46756 B17472.15;47096 B174\
      72.16;40628 B17472.71;46437 B17472.68;46437 B17472.72;47320 B17472.69;43132 B17472.25;47\
      397 B17472.26;47397 B17472.27;47550 B17472.28;43132 B17472.45;47397 B17472.46;47397 B174\
      72.47;47550 B17472.48;43555 B17472.29;47655 B17472.30;47655 B17472.31;47707 B17472.32"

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

end EN.Certificate.ReplayDegreeRows.Rows17472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17488


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15260 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-232651) 16777216, degreeTerms% "15260 1;15263 -\
    1;27239 -1;30266 -1;34300 -2;36629 -2;42032 -1;42825 -1;39710 -2;41867 -2;42680 -2;43314 -2;45\
    561 -2;46140 -2;46780 -2;47101 -2;46523 -1;47321 -1;47432 -2;47552 -2;47656 -1;47708 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15263 B17472.73;27239 B17472.74;30266 B17472.75;34300 B17472.76;36629 B17472.77;34300 B17472.7\
    8;36629 B17472.79;42032 B17472.80;42825 B17472.81;39710 B17472.82;41867 B17472.83;42680 B17472\
    .84;43314 B17472.85;45561 B17472.86;46140 B17472.87;46780 B17472.88;47101 B17472.89;39710 B174\
    72.90;41867 B17472.91;45561 B17472.92;46140 B17472.93;42680 B17472.94;43314 B17472.95;46780 B1\
    7472.96;47101 B17472.97;46523 B17472.98;47321 B17472.99;47432 B17472.100;47552 B17472.101;4743\
    2 B17472.102;47552 B17472.103;47656 B17472.104;47708 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-232651) 16777216, degreeTerms% "15260 1;15263 -\
    1;27239 -1;30266 -1;34300 -2;36629 -2;42032 -1;42825 -1;39710 -2;41867 -2;42680 -2;43314 -2;45\
    561 -2;46140 -2;46780 -2;47101 -2;46523 -1;47321 -1;47432 -2;47552 -2;47656 -1;47708 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15260 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-302889) 16777216, degreeTerms% "15260 1;15262 -\
    1;31129 -1;34300 -2;36629 -1;39886 -1;42032 -2;42825 -1;40256 -1;42680 -2;43314 -1;46298 -2;46\
    780 -4;47101 -2;44281 -1;45561 -2;46140 -1;46956 -1;47432 -2;47552 -1;47607 -1;47656 -2;47708 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15262 B17472.106;31129 B17472.107;34300 B17472.76;34300 B17472.108;36629 B17472.77;39886 B1747\
    2.109;42032 B17472.80;42032 B17472.110;42825 B17472.81;40256 B17472.111;42680 B17472.84;42680 \
    B17472.112;43314 B17472.85;46298 B17472.113;46780 B17472.88;46780 B17472.114;47101 B17472.89;4\
    4281 B17472.115;45561 B17472.92;45561 B17472.116;46140 B17472.93;46298 B17472.117;46780 B17472\
    .96;46780 B17472.118;47101 B17472.97;46956 B17472.119;47432 B17472.100;47432 B17472.120;47552 \
    B17472.101;47607 B17472.121;47656 B17472.104;47656 B17472.122;47708 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15260 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-302889) 16777216, degreeTerms% "15260 1;15262 -\
    1;31129 -1;34300 -2;36629 -1;39886 -1;42032 -2;42825 -1;44281 -1;45561 -2;46140 -1;46298 -2;46\
    780 -4;47101 -2;40256 -1;42680 -2;43314 -1;46956 -1;47432 -2;47552 -1;47607 -1;47656 -2;47708 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15262 B17472.106;31129 B17472.107;34300 B17472.76;34300 B17472.108;36629 B17472.77;39886 B1747\
    2.109;42032 B17472.80;42032 B17472.110;42825 B17472.81;40256 B17472.111;42680 B17472.84;42680 \
    B17472.112;43314 B17472.85;46298 B17472.113;46780 B17472.88;46780 B17472.114;47101 B17472.89;4\
    4281 B17472.115;45561 B17472.92;45561 B17472.116;46140 B17472.93;46298 B17472.117;46780 B17472\
    .96;46780 B17472.118;47101 B17472.97;46956 B17472.119;47432 B17472.100;47432 B17472.120;47552 \
    B17472.101;47607 B17472.121;47656 B17472.104;47656 B17472.122;47708 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15260 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1001333) 67108864, degreeTerms% "15260 1;15261 \
    -1;37952 -1;39710 -2;41867 -1;40256 -1;42680 -2;43314 -1;44281 -1;45561 -2;46140 -1;46298 -1;4\
    6780 -2;47101 -1;44626 -1;46523 -2;47321 -1;46956 -2;47432 -4;47552 -2;47607 -1;47656 -2;4770\
    8 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15261 B17472.106;37952 B17472.123;39710 B17472.82;39710 B17472.124;41867 B17472.83;40256 B1747\
    2.111;42680 B17472.84;42680 B17472.112;43314 B17472.85;44281 B17472.125;45561 B17472.86;45561 \
    B17472.126;46140 B17472.87;46298 B17472.113;46780 B17472.88;46780 B17472.114;47101 B17472.89;4\
    4626 B17472.127;46523 B17472.98;46523 B17472.128;47321 B17472.99;46956 B17472.119;47432 B17472\
    .100;47432 B17472.120;47552 B17472.101;46956 B17472.129;47432 B17472.102;47432 B17472.130;4755\
    2 B17472.103;47607 B17472.121;47656 B17472.104;47656 B17472.122;47708 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15260 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1001333) 67108864, degreeTerms% "15260 1;15261 \
    -1;37952 -1;39710 -2;41867 -1;44281 -1;45561 -2;46140 -1;40256 -1;42680 -2;43314 -1;46298 -1;4\
    6780 -2;47101 -1;44626 -1;46523 -2;47321 -1;46956 -2;47432 -4;47552 -2;47607 -1;47656 -2;4770\
    8 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15261 B17472.106;37952 B17472.123;39710 B17472.82;39710 B17472.124;41867 B17472.83;40256 B1747\
    2.111;42680 B17472.84;42680 B17472.112;43314 B17472.85;44281 B17472.125;45561 B17472.86;45561 \
    B17472.126;46140 B17472.87;46298 B17472.113;46780 B17472.88;46780 B17472.114;47101 B17472.89;4\
    4626 B17472.127;46523 B17472.98;46523 B17472.128;47321 B17472.99;46956 B17472.119;47432 B17472\
    .100;47432 B17472.120;47552 B17472.101;46956 B17472.129;47432 B17472.102;47432 B17472.130;4755\
    2 B17472.103;47607 B17472.121;47656 B17472.104;47656 B17472.122;47708 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15264 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4135) 131072, degreeTerms% "15264 1;15270 -1;27\
    240 -1;30267 -1;34287 -1;36630 -1;34301 -1;36631 -1;42033 -1;42826 -1;39711 -1;41868 -1;42666 \
    -1;43315 -1;45562 -1;46141 -1;46781 -1;47102 -1;39712 -1;41869 -1;45563 -1;46142 -1;42682 -1;4\
    3317 -1;46782 -1;47103 -1;46524 -1;47322 -1;47433 -1;47553 -1;47436 -1;47554 -1;47658 -1;4771\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15270 B17472.131;27240 B17472.74;30267 B17472.75;34287 B17472.76;36630 B17472.77;34301 B17472.\
    78;36631 B17472.79;42033 B17472.80;42826 B17472.81;39711 B17472.82;41868 B17472.83;42666 B1747\
    2.84;43315 B17472.85;45562 B17472.86;46141 B17472.87;46781 B17472.88;47102 B17472.89;39712 B17\
    472.90;41869 B17472.91;45563 B17472.92;46142 B17472.93;42682 B17472.94;43317 B17472.95;46782 B\
    17472.96;47103 B17472.97;46524 B17472.98;47322 B17472.132;47433 B17472.100;47553 B17472.101;47\
    436 B17472.102;47554 B17472.133;47658 B17472.104;47710 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15264 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-406253) 16777216, degreeTerms% "15264 1;15269 -\
    1;27243 -1;30267 -1;34305 -1;36630 -1;34309 -1;36631 -1;42036 -1;42826 -1;39718 -1;41868 -1;42\
    685 -1;43315 -1;45567 -1;46141 -1;46786 -1;47102 -1;39719 -1;41869 -1;45568 -1;46142 -1;42690 \
    -1;43317 -1;46787 -1;47103 -1;46529 -1;47322 -1;47438 -1;47553 -1;47440 -1;47554 -1;47660 -1;4\
    7710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15269 B17472.131;27243 B17472.134;30267 B17472.75;34305 B17472.108;36630 B17472.77;34309 B1747\
    2.135;36631 B17472.79;42036 B17472.110;42826 B17472.81;39718 B17472.124;41868 B17472.83;42685 \
    B17472.112;43315 B17472.85;45567 B17472.126;46141 B17472.87;46786 B17472.114;47102 B17472.89;3\
    9719 B17472.136;41869 B17472.91;45568 B17472.116;46142 B17472.93;42690 B17472.137;43317 B17472\
    .95;46787 B17472.118;47103 B17472.97;46529 B17472.128;47322 B17472.132;47438 B17472.120;47553 \
    B17472.101;47440 B17472.130;47554 B17472.133;47660 B17472.122;47710 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15264 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2027107) 67108864, degreeTerms% "15264 1;15\
    268 -1;31100 -1;34287 -1;34305 -1;36630 -1;39869 -1;42033 -1;42036 -1;42826 -1;40209 -1;42\
    666 -1;42685 -1;43315 -1;46261 -1;46781 -1;46786 -1;47102 -1;44246 -1;45563 -1;45568 -1;46\
    142 -1;46299 -1;46782 -1;46787 -1;47103 -1;46906 -1;47433 -1;47438 -1;47553 -1;47608 -1;47\
    658 -1;47660 -1;47710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15268 B17472.131;31100 B17472.107;34287 B17472.76;34305 B17472.108;36630 B17472.77;39869 B1747\
    2.109;42033 B17472.80;42036 B17472.110;42826 B17472.81;40209 B17472.111;42666 B17472.84;42685 \
    B17472.112;43315 B17472.85;46261 B17472.113;46781 B17472.88;46786 B17472.114;47102 B17472.89;4\
    4246 B17472.115;45563 B17472.92;45568 B17472.116;46142 B17472.93;46299 B17472.117;46782 B17472\
    .96;46787 B17472.118;47103 B17472.97;46906 B17472.119;47433 B17472.100;47438 B17472.120;47553 \
    B17472.101;47608 B17472.121;47658 B17472.104;47660 B17472.122;47710 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15264 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-799537) 33554432, degreeTerms% "15264 1;15267 -\
    1;31130 -1;34301 -1;34309 -1;36631 -1;39869 -1;42033 -1;42036 -1;42826 -1;44282 -1;45562 -1;45\
    567 -1;46141 -1;46261 -1;46781 -1;46786 -1;47102 -1;40257 -1;42682 -1;42690 -1;43317 -1;46299 \
    -1;46782 -1;46787 -1;47103 -1;46957 -1;47436 -1;47440 -1;47554 -1;47608 -1;47658 -1;47660 -1;4\
    7710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15267 B17472.131;31130 B17472.138;34301 B17472.78;34309 B17472.135;36631 B17472.79;39869 B1747\
    2.109;42033 B17472.80;42036 B17472.110;42826 B17472.81;44282 B17472.125;45562 B17472.86;45567 \
    B17472.126;46141 B17472.87;46261 B17472.113;46781 B17472.88;46786 B17472.114;47102 B17472.89;4\
    0257 B17472.139;42682 B17472.94;42690 B17472.137;43317 B17472.95;46299 B17472.117;46782 B17472\
    .96;46787 B17472.118;47103 B17472.97;46957 B17472.129;47436 B17472.102;47440 B17472.130;47554 \
    B17472.133;47608 B17472.121;47658 B17472.104;47660 B17472.122;47710 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15264 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1225019) 67108864, degreeTerms% "15264 1;1\
    5266 -1;37953 -1;39711 -1;39718 -1;41868 -1;40209 -1;42666 -1;42685 -1;43315 -1;44282 -1;4\
    5562 -1;45567 -1;46141 -1;46261 -1;46781 -1;46786 -1;47102 -1;44627 -1;46524 -1;46529 -1;4\
    7322 -1;46906 -1;47433 -1;47438 -1;47553 -1;46957 -1;47436 -1;47440 -1;47554 -1;47608 -1;4\
    7658 -1;47660 -1;47710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15266 B17472.131;37953 B17472.123;39711 B17472.82;39718 B17472.124;41868 B17472.83;40209 B1747\
    2.111;42666 B17472.84;42685 B17472.112;43315 B17472.85;44282 B17472.125;45562 B17472.86;45567 \
    B17472.126;46141 B17472.87;46261 B17472.113;46781 B17472.88;46786 B17472.114;47102 B17472.89;4\
    4627 B17472.127;46524 B17472.98;46529 B17472.128;47322 B17472.132;46906 B17472.119;47433 B1747\
    2.100;47438 B17472.120;47553 B17472.101;46957 B17472.129;47436 B17472.102;47440 B17472.130;475\
    54 B17472.133;47608 B17472.121;47658 B17472.104;47660 B17472.122;47710 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15264 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-871085) 33554432, degreeTerms% "15264 1;15\
    265 -1;37954 -1;39712 -1;39719 -1;41869 -1;44246 -1;45563 -1;45568 -1;46142 -1;40257 -1;42\
    682 -1;42690 -1;43317 -1;46299 -1;46782 -1;46787 -1;47103 -1;44627 -1;46524 -1;46529 -1;47\
    322 -1;46906 -1;47433 -1;47438 -1;47553 -1;46957 -1;47436 -1;47440 -1;47554 -1;47608 -1;47\
    658 -1;47660 -1;47710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15265 B17472.131;37954 B17472.140;39712 B17472.90;39719 B17472.136;41869 B17472.91;44246 B1747\
    2.115;45563 B17472.92;45568 B17472.116;46142 B17472.93;40257 B17472.139;42682 B17472.94;42690 \
    B17472.137;43317 B17472.95;46299 B17472.117;46782 B17472.96;46787 B17472.118;47103 B17472.97;4\
    4627 B17472.127;46524 B17472.98;46529 B17472.128;47322 B17472.132;46906 B17472.119;47433 B1747\
    2.100;47438 B17472.120;47553 B17472.101;46957 B17472.129;47436 B17472.102;47440 B17472.130;475\
    54 B17472.133;47608 B17472.121;47658 B17472.104;47660 B17472.122;47710 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15271 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-990975) 67108864, degreeTerms% "15271 1;15\
    277 -1;27241 -1;30268 -1;34302 -1;36632 -1;34303 -1;36633 -1;42035 -1;42828 -1;39697 -1;41\
    868 -1;42681 -1;43316 -1;45564 -1;46143 -1;46784 -1;47104 -1;39713 -1;41870 -1;45566 -1;46\
    144 -1;42684 -1;43318 -1;46785 -1;47105 -1;46510 -1;47322 -1;47435 -1;47554 -1;47437 -1;47\
    555 -1;47659 -1;47711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15277 B17472.131;27241 B17472.74;30268 B17472.75;34302 B17472.76;36632 B17472.77;34303 B17472.\
    78;36633 B17472.79;42035 B17472.80;42828 B17472.81;39697 B17472.82;41868 B17472.141;42681 B174\
    72.84;43316 B17472.85;45564 B17472.86;46143 B17472.87;46784 B17472.88;47104 B17472.89;39713 B1\
    7472.90;41870 B17472.142;45566 B17472.92;46144 B17472.93;42684 B17472.94;43318 B17472.95;4678\
    5 B17472.96;47105 B17472.97;46510 B17472.98;47322 B17472.99;47435 B17472.100;47554 B17472.101;\
    47437 B17472.102;47555 B17472.103;47659 B17472.104;47711 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15271 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1423395) 67108864, degreeTerms% "15271 1;1\
    5276 -1;27244 -1;30268 -1;34310 -1;36632 -1;34311 -1;36633 -1;42037 -1;42828 -1;39715 -1;4\
    1868 -1;42689 -1;43316 -1;45569 -1;46143 -1;46788 -1;47104 -1;39720 -1;41870 -1;45570 -1;4\
    6144 -1;42691 -1;43318 -1;46789 -1;47105 -1;46526 -1;47322 -1;47439 -1;47554 -1;47441 -1;4\
    7555 -1;47661 -1;47711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15276 B17472.131;27244 B17472.134;30268 B17472.75;34310 B17472.108;36632 B17472.77;34311 \
      B17472.135;36633 B17472.79;42037 B17472.110;42828 B17472.81;39715 B17472.124;41868 B1747\
      2.141;42689 B17472.112;43316 B17472.85;45569 B17472.126;46143 B17472.87;46788 B17472.114\
      \x3b47104 B17472.89;39720 B17472.136;41870 B17472.142;45570 B17472.116;46144 B17472.93;4\
      2691 B17472.137;43318 B17472.95;46789 B17472.118;47105 B17472.97;46526 B17472.128;47322 \
      B17472.99;47439 B17472.120;47554 B17472.101;47441 B17472.130;47555 B17472.103;47661 B174\
      72.122;47711 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15271 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-133339) 8388608, degreeTerms% "15271 1;15275 -\
    1;31131 -1;34302 -1;34310 -1;36632 -1;39887 -1;42035 -1;42037 -1;42828 -1;40242 -1;42681 -1;42\
    689 -1;43316 -1;46300 -1;46784 -1;46788 -1;47104 -1;44283 -1;45566 -1;45570 -1;46144 -1;46301 \
    -1;46785 -1;46789 -1;47105 -1;46933 -1;47435 -1;47439 -1;47554 -1;47609 -1;47659 -1;47661 -1;4\
    7711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15275 B17472.131;31131 B17472.107;34302 B17472.76;34310 B17472.108;36632 B17472.77;39887 B1747\
    2.109;42035 B17472.80;42037 B17472.110;42828 B17472.81;40242 B17472.111;42681 B17472.84;42689 \
    B17472.112;43316 B17472.85;46300 B17472.113;46784 B17472.88;46788 B17472.114;47104 B17472.89;4\
    4283 B17472.115;45566 B17472.92;45570 B17472.116;46144 B17472.93;46301 B17472.117;46785 B17472\
    .96;46789 B17472.118;47105 B17472.97;46933 B17472.119;47435 B17472.100;47439 B17472.120;47554 \
    B17472.101;47609 B17472.121;47659 B17472.104;47661 B17472.122;47711 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15271 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-665651) 33554432, degreeTerms% "15271 1;15\
    274 -1;31132 -1;34303 -1;34311 -1;36633 -1;39887 -1;42035 -1;42037 -1;42828 -1;44270 -1;45\
    564 -1;45569 -1;46143 -1;46300 -1;46784 -1;46788 -1;47104 -1;40258 -1;42684 -1;42691 -1;43\
    318 -1;46301 -1;46785 -1;46789 -1;47105 -1;46950 -1;47437 -1;47441 -1;47555 -1;47609 -1;47\
    659 -1;47661 -1;47711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15274 B17472.131;31132 B17472.138;34303 B17472.78;34311 B17472.135;36633 B17472.79;39887 B1747\
    2.109;42035 B17472.80;42037 B17472.110;42828 B17472.81;44270 B17472.125;45564 B17472.86;45569 \
    B17472.126;46143 B17472.87;46300 B17472.113;46784 B17472.88;46788 B17472.114;47104 B17472.89;4\
    0258 B17472.139;42684 B17472.94;42691 B17472.137;43318 B17472.95;46301 B17472.117;46785 B17472\
    .96;46789 B17472.118;47105 B17472.97;46950 B17472.129;47437 B17472.102;47441 B17472.130;47555 \
    B17472.103;47609 B17472.121;47659 B17472.104;47661 B17472.122;47711 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17504


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15271 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1248715) 67108864, degreeTerms% "15271 1;15\
    273 -1;37928 -1;39697 -1;39715 -1;41868 -1;40242 -1;42681 -1;42689 -1;43316 -1;44270 -1;45\
    564 -1;45569 -1;46143 -1;46300 -1;46784 -1;46788 -1;47104 -1;44606 -1;46510 -1;46526 -1;47\
    322 -1;46933 -1;47435 -1;47439 -1;47554 -1;46950 -1;47437 -1;47441 -1;47555 -1;47609 -1;47\
    659 -1;47661 -1;47711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15273 B17472.131;37928 B17472.123;39697 B17472.82;39715 B17472.124;41868 B17472.141;4024\
      2 B17472.111;42681 B17472.84;42689 B17472.112;43316 B17472.85;44270 B17472.125;45564 B17\
      472.86;45569 B17472.126;46143 B17472.87;46300 B17472.113;46784 B17472.88;46788 B17472.11\
      4;47104 B17472.89;44606 B17472.127;46510 B17472.98;46526 B17472.128;47322 B17472.99;4693\
      3 B17472.119;47435 B17472.100;47439 B17472.120;47554 B17472.101;46950 B17472.129;47437 B\
      17472.102;47441 B17472.130;47555 B17472.103;47609 B17472.121;47659 B17472.104;47661 B174\
      72.122;47711 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15271 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-345625) 33554432, degreeTerms% "15271 1;15272 -\
    1;37955 -1;39713 -1;39720 -1;41870 -1;44283 -1;45566 -1;45570 -1;46144 -1;40258 -1;42684 -1;42\
    691 -1;43318 -1;46301 -1;46785 -1;46789 -1;47105 -1;44606 -1;46510 -1;46526 -1;47322 -1;46933 \
    -1;47435 -1;47439 -1;47554 -1;46950 -1;47437 -1;47441 -1;47555 -1;47609 -1;47659 -1;47661 -1;4\
    7711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15272 B17472.131;37955 B17472.140;39713 B17472.90;39720 B17472.136;41870 B17472.142;4428\
      3 B17472.115;45566 B17472.92;45570 B17472.116;46144 B17472.93;40258 B17472.139;42684 B17\
      472.94;42691 B17472.137;43318 B17472.95;46301 B17472.117;46785 B17472.96;46789 B17472.11\
      8;47105 B17472.97;44606 B17472.127;46510 B17472.98;46526 B17472.128;47322 B17472.99;4693\
      3 B17472.119;47435 B17472.100;47439 B17472.120;47554 B17472.101;46950 B17472.129;47437 B\
      17472.102;47441 B17472.130;47555 B17472.103;47609 B17472.121;47659 B17472.104;47661 B174\
      72.122;47711 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15278 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-524883) 67108864, degreeTerms% "15278 1;15281 -\
    1;27245 -1;30270 -1;34306 -2;36634 -2;42038 -1;42829 -1;39721 -2;41871 -2;42686 -2;43319 -2;45\
    571 -2;46145 -2;46790 -2;47106 -2;46530 -1;47323 -1;47443 -2;47557 -2;47664 -1;47714 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15281 B17472.73;27245 B17472.74;30270 B17472.75;34306 B17472.76;36634 B17472.77;34306 B17472.7\
    8;36634 B17472.79;42038 B17472.80;42829 B17472.81;39721 B17472.82;41871 B17472.83;42686 B17472\
    .84;43319 B17472.85;45571 B17472.86;46145 B17472.87;46790 B17472.88;47106 B17472.89;39721 B174\
    72.90;41871 B17472.91;45571 B17472.92;46145 B17472.93;42686 B17472.94;43319 B17472.95;46790 B1\
    7472.96;47106 B17472.97;46530 B17472.98;47323 B17472.143;47443 B17472.100;47557 B17472.101;474\
    43 B17472.102;47557 B17472.103;47664 B17472.104;47714 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-524883) 67108864, degreeTerms% "15278 1;15281 -\
    1;27245 -1;30270 -1;34306 -2;36634 -2;42038 -1;42829 -1;39721 -2;41871 -2;42686 -2;43319 -2;45\
    571 -2;46145 -2;46790 -2;47106 -2;46530 -1;47323 -1;47443 -2;47557 -2;47664 -1;47714 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15278 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-120051) 16777216, degreeTerms% "15278 1;15280 -\
    1;31111 -1;34306 -2;36634 -1;39859 -1;42038 -2;42829 -1;40220 -1;42686 -2;43319 -1;46274 -2;46\
    790 -4;47106 -2;44256 -1;45571 -2;46145 -1;46916 -1;47443 -2;47557 -1;47612 -1;47664 -2;47714 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15280 B17472.106;31111 B17472.107;34306 B17472.76;34306 B17472.108;36634 B17472.77;39859 B1747\
    2.109;42038 B17472.80;42038 B17472.110;42829 B17472.81;40220 B17472.111;42686 B17472.84;42686 \
    B17472.112;43319 B17472.85;46274 B17472.113;46790 B17472.88;46790 B17472.114;47106 B17472.89;4\
    4256 B17472.115;45571 B17472.92;45571 B17472.116;46145 B17472.93;46274 B17472.117;46790 B17472\
    .96;46790 B17472.118;47106 B17472.97;46916 B17472.119;47443 B17472.100;47443 B17472.120;47557 \
    B17472.101;47612 B17472.121;47664 B17472.104;47664 B17472.122;47714 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15278 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-120051) 16777216, degreeTerms% "15278 1;15280 -\
    1;31111 -1;34306 -2;36634 -1;39859 -1;42038 -2;42829 -1;44256 -1;45571 -2;46145 -1;46274 -2;46\
    790 -4;47106 -2;40220 -1;42686 -2;43319 -1;46916 -1;47443 -2;47557 -1;47612 -1;47664 -2;47714 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15280 B17472.106;31111 B17472.107;34306 B17472.76;34306 B17472.108;36634 B17472.77;39859 B1747\
    2.109;42038 B17472.80;42038 B17472.110;42829 B17472.81;40220 B17472.111;42686 B17472.84;42686 \
    B17472.112;43319 B17472.85;46274 B17472.113;46790 B17472.88;46790 B17472.114;47106 B17472.89;4\
    4256 B17472.115;45571 B17472.92;45571 B17472.116;46145 B17472.93;46274 B17472.117;46790 B17472\
    .96;46790 B17472.118;47106 B17472.97;46916 B17472.119;47443 B17472.100;47443 B17472.120;47557 \
    B17472.101;47612 B17472.121;47664 B17472.104;47664 B17472.122;47714 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15278 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-949009) 67108864, degreeTerms% "15278 1;15279 -\
    1;37956 -1;39721 -2;41871 -1;40220 -1;42686 -2;43319 -1;44256 -1;45571 -2;46145 -1;46274 -1;46\
    790 -2;47106 -1;44628 -1;46530 -2;47323 -1;46916 -2;47443 -4;47557 -2;47612 -1;47664 -2;47714 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15279 B17472.106;37956 B17472.123;39721 B17472.82;39721 B17472.124;41871 B17472.83;40220 B1747\
    2.111;42686 B17472.84;42686 B17472.112;43319 B17472.85;44256 B17472.125;45571 B17472.86;45571 \
    B17472.126;46145 B17472.87;46274 B17472.113;46790 B17472.88;46790 B17472.114;47106 B17472.89;4\
    4628 B17472.127;46530 B17472.98;46530 B17472.128;47323 B17472.143;46916 B17472.119;47443 B1747\
    2.100;47443 B17472.120;47557 B17472.101;46916 B17472.129;47443 B17472.102;47443 B17472.130;475\
    57 B17472.103;47612 B17472.121;47664 B17472.104;47664 B17472.122;47714 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15278 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-949009) 67108864, degreeTerms% "15278 1;15279 -\
    1;37956 -1;39721 -2;41871 -1;44256 -1;45571 -2;46145 -1;40220 -1;42686 -2;43319 -1;46274 -1;46\
    790 -2;47106 -1;44628 -1;46530 -2;47323 -1;46916 -2;47443 -4;47557 -2;47612 -1;47664 -2;47714 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15279 B17472.106;37956 B17472.123;39721 B17472.82;39721 B17472.124;41871 B17472.83;40220 B1747\
    2.111;42686 B17472.84;42686 B17472.112;43319 B17472.85;44256 B17472.125;45571 B17472.86;45571 \
    B17472.126;46145 B17472.87;46274 B17472.113;46790 B17472.88;46790 B17472.114;47106 B17472.89;4\
    4628 B17472.127;46530 B17472.98;46530 B17472.128;47323 B17472.143;46916 B17472.119;47443 B1747\
    2.100;47443 B17472.120;47557 B17472.101;46916 B17472.129;47443 B17472.102;47443 B17472.130;475\
    57 B17472.103;47612 B17472.121;47664 B17472.104;47664 B17472.122;47714 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15282 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1305509) 67108864, degreeTerms% "15282 1;15\
    287 -1;27246 -1;30271 -1;34307 -1;36635 -1;34312 -1;36636 -1;42040 -1;42831 -1;39722 -1;41\
    872 -1;42688 -1;43320 -1;45572 -1;46146 -1;46792 -1;47107 -1;39716 -1;41871 -1;45573 -1;46\
    147 -1;42692 -1;43321 -1;46794 -1;47109 -1;46527 -1;47323 -1;47444 -1;47558 -1;47447 -1;47\
    559 -1;47665 -1;47715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15287 B17472.144;27246 B17472.74;30271 B17472.75;34307 B17472.76;36635 B17472.77;34312 B17472.\
    78;36636 B17472.79;42040 B17472.80;42831 B17472.81;39722 B17472.82;41872 B17472.83;42688 B1747\
    2.84;43320 B17472.85;45572 B17472.86;46146 B17472.87;46792 B17472.88;47107 B17472.89;39716 B17\
    472.90;41871 B17472.142;45573 B17472.92;46147 B17472.93;42692 B17472.94;43321 B17472.95;46794 \
    B17472.96;47109 B17472.97;46527 B17472.145;47323 B17472.146;47444 B17472.100;47558 B17472.101;\
    47447 B17472.102;47559 B17472.103;47665 B17472.104;47715 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1305509) 67108864, degreeTerms% "15282 1;15\
    287 -1;27246 -1;30271 -1;34307 -1;36635 -1;34312 -1;36636 -1;42040 -1;42831 -1;39722 -1;41\
    872 -1;42688 -1;43320 -1;45572 -1;46146 -1;46792 -1;47107 -1;39716 -1;41871 -1;45573 -1;46\
    147 -1;42692 -1;43321 -1;46794 -1;47109 -1;46527 -1;47323 -1;47444 -1;47558 -1;47447 -1;47\
    559 -1;47665 -1;47715 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15282 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-614931) 33554432, degreeTerms% "15282 1;15286 \
    -1;31118 -1;34307 -2;36635 -1;39878 -1;42040 -2;42831 -1;40228 -1;42688 -2;43320 -1;46291 -1;4\
    6792 -2;47107 -1;44235 -1;45573 -2;46147 -1;46302 -1;46794 -2;47109 -1;46893 -1;47444 -2;4755\
    8 -1;47613 -1;47665 -2;47715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15286 B17472.131;31118 B17472.107;34307 B17472.76;34307 B17472.108;36635 B17472.77;39878 B1747\
    2.109;42040 B17472.80;42040 B17472.110;42831 B17472.81;40228 B17472.111;42688 B17472.84;42688 \
    B17472.112;43320 B17472.85;46291 B17472.113;46792 B17472.88;46792 B17472.114;47107 B17472.89;4\
    4235 B17472.115;45573 B17472.92;45573 B17472.116;46147 B17472.93;46302 B17472.117;46794 B17472\
    .96;46794 B17472.118;47109 B17472.97;46893 B17472.119;47444 B17472.100;47444 B17472.120;47558 \
    B17472.101;47613 B17472.121;47665 B17472.104;47665 B17472.122;47715 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15282 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2153337) 67108864, degreeTerms% "15282 1;1\
    5285 -1;31133 -1;34312 -2;36636 -1;39878 -1;42040 -2;42831 -1;44284 -1;45572 -2;46146 -1;4\
    6291 -1;46792 -2;47107 -1;40249 -1;42692 -2;43321 -1;46302 -1;46794 -2;47109 -1;46940 -1;4\
    7447 -2;47559 -1;47613 -1;47665 -2;47715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15285 B17472.131;31133 B17472.138;34312 B17472.78;34312 B17472.135;36636 B17472.79;39878 B1747\
    2.109;42040 B17472.80;42040 B17472.110;42831 B17472.81;44284 B17472.125;45572 B17472.86;45572 \
    B17472.126;46146 B17472.87;46291 B17472.113;46792 B17472.88;46792 B17472.114;47107 B17472.89;4\
    0249 B17472.139;42692 B17472.94;42692 B17472.137;43321 B17472.95;46302 B17472.117;46794 B17472\
    .96;46794 B17472.118;47109 B17472.97;46940 B17472.129;47447 B17472.102;47447 B17472.130;47559 \
    B17472.103;47613 B17472.121;47665 B17472.104;47665 B17472.122;47715 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15282 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-124827) 8388608, degreeTerms% "15282 1;15284 -\
    1;37957 -1;39722 -2;41872 -1;40228 -1;42688 -2;43320 -1;44284 -1;45572 -2;46146 -1;46291 -1;46\
    792 -2;47107 -1;44616 -1;46527 -2;47323 -1;46893 -1;47444 -2;47558 -1;46940 -1;47447 -2;47559 \
    -1;47613 -1;47665 -2;47715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15284 B17472.131;37957 B17472.123;39722 B17472.82;39722 B17472.124;41872 B17472.83;40228 B1747\
    2.111;42688 B17472.84;42688 B17472.112;43320 B17472.85;44284 B17472.125;45572 B17472.86;45572 \
    B17472.126;46146 B17472.87;46291 B17472.113;46792 B17472.88;46792 B17472.114;47107 B17472.89;4\
    4616 B17472.147;46527 B17472.145;46527 B17472.148;47323 B17472.146;46893 B17472.119;47444 B174\
    72.100;47444 B17472.120;47558 B17472.101;46940 B17472.129;47447 B17472.102;47447 B17472.130;47\
    559 B17472.103;47613 B17472.121;47665 B17472.104;47665 B17472.122;47715 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15282 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-921237) 33554432, degreeTerms% "15282 1;15283 \
    -1;37939 -1;39716 -2;41871 -1;44235 -1;45573 -2;46147 -1;40249 -1;42692 -2;43321 -1;46302 -1;4\
    6794 -2;47109 -1;44616 -1;46527 -2;47323 -1;46893 -1;47444 -2;47558 -1;46940 -1;47447 -2;4755\
    9 -1;47613 -1;47665 -2;47715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15283 B17472.131;37939 B17472.140;39716 B17472.90;39716 B17472.136;41871 B17472.142;4423\
      5 B17472.115;45573 B17472.92;45573 B17472.116;46147 B17472.93;40249 B17472.139;42692 B17\
      472.94;42692 B17472.137;43321 B17472.95;46302 B17472.117;46794 B17472.96;46794 B17472.11\
      8;47109 B17472.97;44616 B17472.147;46527 B17472.145;46527 B17472.148;47323 B17472.146;46\
      893 B17472.119;47444 B17472.100;47444 B17472.120;47558 B17472.101;46940 B17472.129;4744\
      7 B17472.102;47447 B17472.130;47559 B17472.103;47613 B17472.121;47665 B17472.104;47665 B\
      17472.122;47715 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15288 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-472045) 16777216, degreeTerms% "15288 1;15\
    294 -1;27247 -1;30272 -1;34286 -1;36637 -1;34313 -1;36648 -1;42032 -1;42832 -1;39723 -1;41\
    873 -1;42665 -1;43322 -1;45576 -1;46149 -1;46780 -1;47110 -1;39735 -1;41887 -1;45561 -1;46\
    161 -1;42707 -1;43342 -1;46796 -1;47122 -1;46531 -1;47324 -1;47432 -1;47560 -1;47462 -1;47\
    576 -1;47666 -1;47716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15294 B17472.131;27247 B17472.74;30272 B17472.75;34286 B17472.76;36637 B17472.77;34313 B1\
      7472.78;36648 B17472.79;42032 B17472.149;42832 B17472.81;39723 B17472.82;41873 B17472.83\
      \x3b42665 B17472.84;43322 B17472.85;45576 B17472.86;46149 B17472.87;46780 B17472.150;471\
      10 B17472.89;39735 B17472.90;41887 B17472.91;45561 B17472.151;46161 B17472.93;42707 B174\
      72.94;43342 B17472.95;46796 B17472.96;47122 B17472.97;46531 B17472.98;47324 B17472.132;4\
      7432 B17472.152;47560 B17472.101;47462 B17472.102;47576 B17472.133;47666 B17472.104;4771\
      6 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15288 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1964757) 67108864, degreeTerms% "15288 1;1\
    5293 -1;27274 -1;30272 -1;34355 -1;36637 -1;34381 -1;36648 -1;42048 -1;42832 -1;39786 -1;4\
    1873 -1;42740 -1;43322 -1;45600 -1;46149 -1;46825 -1;47110 -1;39791 -1;41887 -1;45609 -1;4\
    6161 -1;42775 -1;43342 -1;46831 -1;47122 -1;46570 -1;47324 -1;47474 -1;47560 -1;47489 -1;4\
    7576 -1;47686 -1;47716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15293 B17472.131;27274 B17472.134;30272 B17472.75;34355 B17472.108;36637 B17472.77;34381 B1747\
    2.135;36648 B17472.79;42048 B17472.110;42832 B17472.81;39786 B17472.124;41873 B17472.83;42740 \
    B17472.112;43322 B17472.85;45600 B17472.126;46149 B17472.87;46825 B17472.114;47110 B17472.89;3\
    9791 B17472.136;41887 B17472.91;45609 B17472.116;46161 B17472.93;42775 B17472.137;43342 B17472\
    .95;46831 B17472.118;47122 B17472.97;46570 B17472.128;47324 B17472.132;47474 B17472.120;47560 \
    B17472.101;47489 B17472.130;47576 B17472.133;47686 B17472.122;47716 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17520


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15288 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1726781) 67108864, degreeTerms% "15288 1;15\
    292 -1;31095 -1;34286 -1;34355 -1;36637 -1;39861 -1;42032 -1;42048 -1;42832 -1;40200 -1;42\
    665 -1;42740 -1;43322 -1;46256 -1;46780 -1;46825 -1;47110 -1;44239 -1;45561 -1;45609 -1;46\
    161 -1;46305 -1;46796 -1;46831 -1;47122 -1;46895 -1;47432 -1;47474 -1;47560 -1;47614 -1;47\
    666 -1;47686 -1;47716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15292 B17472.131;31095 B17472.107;34286 B17472.76;34355 B17472.108;36637 B17472.77;39861 B1747\
    2.109;42032 B17472.149;42048 B17472.110;42832 B17472.81;40200 B17472.111;42665 B17472.84;4274\
    0 B17472.112;43322 B17472.85;46256 B17472.113;46780 B17472.150;46825 B17472.114;47110 B17472.8\
    9;44239 B17472.115;45561 B17472.151;45609 B17472.116;46161 B17472.93;46305 B17472.117;46796 B1\
    7472.96;46831 B17472.118;47122 B17472.97;46895 B17472.119;47432 B17472.152;47474 B17472.120;47\
    560 B17472.101;47614 B17472.121;47666 B17472.104;47686 B17472.122;47716 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15288 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-733551) 33554432, degreeTerms% "15288 1;15291 -\
    1;31134 -1;34313 -1;34381 -1;36648 -1;39861 -1;42032 -1;42048 -1;42832 -1;44285 -1;45576 -1;45\
    600 -1;46149 -1;46256 -1;46780 -1;46825 -1;47110 -1;40259 -1;42707 -1;42775 -1;43342 -1;46305 \
    -1;46796 -1;46831 -1;47122 -1;46958 -1;47462 -1;47489 -1;47576 -1;47614 -1;47666 -1;47686 -1;4\
    7716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15291 B17472.131;31134 B17472.138;34313 B17472.78;34381 B17472.135;36648 B17472.79;39861 B1747\
    2.109;42032 B17472.149;42048 B17472.110;42832 B17472.81;44285 B17472.125;45576 B17472.86;4560\
    0 B17472.126;46149 B17472.87;46256 B17472.113;46780 B17472.150;46825 B17472.114;47110 B17472.8\
    9;40259 B17472.139;42707 B17472.94;42775 B17472.137;43342 B17472.95;46305 B17472.117;46796 B17\
    472.96;46831 B17472.118;47122 B17472.97;46958 B17472.129;47462 B17472.102;47489 B17472.130;475\
    76 B17472.133;47614 B17472.121;47666 B17472.104;47686 B17472.122;47716 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15288 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1264473) 67108864, degreeTerms% "15288 1;15\
    290 -1;37958 -1;39723 -1;39786 -1;41873 -1;40200 -1;42665 -1;42740 -1;43322 -1;44285 -1;45\
    576 -1;45600 -1;46149 -1;46256 -1;46780 -1;46825 -1;47110 -1;44629 -1;46531 -1;46570 -1;47\
    324 -1;46895 -1;47432 -1;47474 -1;47560 -1;46958 -1;47462 -1;47489 -1;47576 -1;47614 -1;47\
    666 -1;47686 -1;47716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15290 B17472.131;37958 B17472.123;39723 B17472.82;39786 B17472.124;41873 B17472.83;40200 B1747\
    2.111;42665 B17472.84;42740 B17472.112;43322 B17472.85;44285 B17472.125;45576 B17472.86;45600 \
    B17472.126;46149 B17472.87;46256 B17472.113;46780 B17472.150;46825 B17472.114;47110 B17472.89;\
    44629 B17472.127;46531 B17472.98;46570 B17472.128;47324 B17472.132;46895 B17472.119;47432 B174\
    72.152;47474 B17472.120;47560 B17472.101;46958 B17472.129;47462 B17472.102;47489 B17472.130;47\
    576 B17472.133;47614 B17472.121;47666 B17472.104;47686 B17472.122;47716 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15288 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1213863) 67108864, degreeTerms% "15288 1;15\
    289 -1;37966 -1;39735 -1;39791 -1;41887 -1;44239 -1;45561 -1;45609 -1;46161 -1;40259 -1;42\
    707 -1;42775 -1;43342 -1;46305 -1;46796 -1;46831 -1;47122 -1;44629 -1;46531 -1;46570 -1;47\
    324 -1;46895 -1;47432 -1;47474 -1;47560 -1;46958 -1;47462 -1;47489 -1;47576 -1;47614 -1;47\
    666 -1;47686 -1;47716 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15289 B17472.131;37966 B17472.140;39735 B17472.90;39791 B17472.136;41887 B17472.91;44239 \
      B17472.115;45561 B17472.151;45609 B17472.116;46161 B17472.93;40259 B17472.139;42707 B174\
      72.94;42775 B17472.137;43342 B17472.95;46305 B17472.117;46796 B17472.96;46831 B17472.118\
      \x3b47122 B17472.97;44629 B17472.127;46531 B17472.98;46570 B17472.128;47324 B17472.132;4\
      6895 B17472.119;47432 B17472.152;47474 B17472.120;47560 B17472.101;46958 B17472.129;4746\
      2 B17472.102;47489 B17472.130;47576 B17472.133;47614 B17472.121;47666 B17472.104;47686 B\
      17472.122;47716 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15295 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-892577) 67108864, degreeTerms% "15295 1;15299 -\
    1;27248 -1;30273 -1;34288 -2;36638 -2;42033 -1;42833 -1;39724 -2;41875 -2;42668 -2;43324 -2;45\
    564 -2;46150 -2;46782 -2;47111 -2;46532 -1;47326 -1;47437 -2;47563 -2;47667 -1;47717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15299 B17472.106;27248 B17472.74;30273 B17472.75;34288 B17472.76;36638 B17472.77;34288 B17472.\
    78;36638 B17472.79;42033 B17472.153;42833 B17472.81;39724 B17472.82;41875 B17472.83;42668 B174\
    72.84;43324 B17472.85;45564 B17472.154;46150 B17472.87;46782 B17472.150;47111 B17472.89;39724 \
    B17472.90;41875 B17472.91;45564 B17472.151;46150 B17472.93;42668 B17472.94;43324 B17472.95;467\
    82 B17472.155;47111 B17472.97;46532 B17472.98;47326 B17472.143;47437 B17472.152;47563 B17472.1\
    01;47437 B17472.156;47563 B17472.103;47667 B17472.104;47717 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15295 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1032809) 67108864, degreeTerms% "15295 1;15298 \
    -1;27275 -1;30273 -1;34359 -2;36638 -2;42049 -1;42833 -1;39787 -2;41875 -2;42745 -2;43324 -2;4\
    5601 -2;46150 -2;46826 -2;47111 -2;46571 -1;47326 -1;47476 -2;47563 -2;47687 -1;47717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15298 B17472.106;27275 B17472.134;30273 B17472.75;34359 B17472.108;36638 B17472.77;34359 B1747\
    2.135;36638 B17472.79;42049 B17472.110;42833 B17472.81;39787 B17472.124;41875 B17472.83;42745 \
    B17472.112;43324 B17472.85;45601 B17472.126;46150 B17472.87;46826 B17472.114;47111 B17472.89;3\
    9787 B17472.136;41875 B17472.91;45601 B17472.116;46150 B17472.93;42745 B17472.137;43324 B17472\
    .95;46826 B17472.118;47111 B17472.97;46571 B17472.128;47326 B17472.143;47476 B17472.120;47563 \
    B17472.101;47476 B17472.130;47563 B17472.103;47687 B17472.122;47717 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15295 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-868837) 33554432, degreeTerms% "15295 1;15297 -\
    1;31101 -1;34288 -1;34359 -1;36638 -1;39865 -1;42033 -1;42049 -1;42833 -1;40210 -1;42668 -1;42\
    745 -1;43324 -1;46262 -2;46782 -2;46826 -2;47111 -2;44247 -1;45564 -1;45601 -1;46150 -1;46907 \
    -1;47437 -1;47476 -1;47563 -1;47615 -1;47667 -1;47687 -1;47717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15297 B17472.106;31101 B17472.107;34288 B17472.76;34359 B17472.108;36638 B17472.77;39865 B1747\
    2.109;42033 B17472.153;42049 B17472.110;42833 B17472.81;40210 B17472.111;42668 B17472.84;4274\
    5 B17472.112;43324 B17472.85;46262 B17472.113;46782 B17472.150;46826 B17472.114;47111 B17472.8\
    9;44247 B17472.115;45564 B17472.151;45601 B17472.116;46150 B17472.93;46262 B17472.117;46782 B1\
    7472.155;46826 B17472.118;47111 B17472.97;46907 B17472.119;47437 B17472.152;47476 B17472.120;4\
    7563 B17472.101;47615 B17472.121;47667 B17472.104;47687 B17472.122;47717 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15295 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-868837) 33554432, degreeTerms% "15295 1;15297 -\
    1;31101 -1;34288 -1;34359 -1;36638 -1;39865 -1;42033 -1;42049 -1;42833 -1;44247 -1;45564 -1;45\
    601 -1;46150 -1;46262 -2;46782 -2;46826 -2;47111 -2;40210 -1;42668 -1;42745 -1;43324 -1;46907 \
    -1;47437 -1;47476 -1;47563 -1;47615 -1;47667 -1;47687 -1;47717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15297 B17472.106;31101 B17472.107;34288 B17472.76;34359 B17472.108;36638 B17472.77;39865 B1747\
    2.109;42033 B17472.153;42049 B17472.110;42833 B17472.81;40210 B17472.111;42668 B17472.84;4274\
    5 B17472.112;43324 B17472.85;46262 B17472.113;46782 B17472.150;46826 B17472.114;47111 B17472.8\
    9;44247 B17472.115;45564 B17472.151;45601 B17472.116;46150 B17472.93;46262 B17472.117;46782 B1\
    7472.155;46826 B17472.118;47111 B17472.97;46907 B17472.119;47437 B17472.152;47476 B17472.120;4\
    7563 B17472.101;47615 B17472.121;47667 B17472.104;47687 B17472.122;47717 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15295 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1011147) 67108864, degreeTerms% "15295 1;15296 \
    -1;37959 -1;39724 -1;39787 -1;41875 -1;40210 -1;42668 -1;42745 -1;43324 -1;44247 -1;45564 -1;4\
    5601 -1;46150 -1;46262 -1;46782 -1;46826 -1;47111 -1;44630 -1;46532 -1;46571 -1;47326 -1;4690\
    7 -2;47437 -2;47476 -2;47563 -2;47615 -1;47667 -1;47687 -1;47717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15296 B17472.106;37959 B17472.123;39724 B17472.82;39787 B17472.124;41875 B17472.83;40210 B1747\
    2.111;42668 B17472.84;42745 B17472.112;43324 B17472.85;44247 B17472.125;45564 B17472.154;4560\
    1 B17472.126;46150 B17472.87;46262 B17472.113;46782 B17472.150;46826 B17472.114;47111 B17472.8\
    9;44630 B17472.127;46532 B17472.98;46571 B17472.128;47326 B17472.143;46907 B17472.119;47437 B1\
    7472.152;47476 B17472.120;47563 B17472.101;46907 B17472.129;47437 B17472.156;47476 B17472.130;\
    47563 B17472.103;47615 B17472.121;47667 B17472.104;47687 B17472.122;47717 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15295 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1011147) 67108864, degreeTerms% "15295 1;15296 \
    -1;37959 -1;39724 -1;39787 -1;41875 -1;44247 -1;45564 -1;45601 -1;46150 -1;40210 -1;42668 -1;4\
    2745 -1;43324 -1;46262 -1;46782 -1;46826 -1;47111 -1;44630 -1;46532 -1;46571 -1;47326 -1;4690\
    7 -2;47437 -2;47476 -2;47563 -2;47615 -1;47667 -1;47687 -1;47717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15296 B17472.106;37959 B17472.123;39724 B17472.82;39787 B17472.124;41875 B17472.83;40210 B1747\
    2.111;42668 B17472.84;42745 B17472.112;43324 B17472.85;44247 B17472.125;45564 B17472.154;4560\
    1 B17472.126;46150 B17472.87;46262 B17472.113;46782 B17472.150;46826 B17472.114;47111 B17472.8\
    9;44630 B17472.127;46532 B17472.98;46571 B17472.128;47326 B17472.143;46907 B17472.119;47437 B1\
    7472.152;47476 B17472.120;47563 B17472.101;46907 B17472.129;47437 B17472.156;47476 B17472.130;\
    47563 B17472.103;47615 B17472.121;47667 B17472.104;47687 B17472.122;47717 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15300 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-793859) 33554432, degreeTerms% "15300 1;15\
    306 -1;27249 -1;30274 -1;34289 -1;36639 -1;34315 -1;36650 -1;42034 -1;42835 -1;39698 -1;41\
    874 -1;42667 -1;43323 -1;45577 -1;46151 -1;46783 -1;47112 -1;39736 -1;41888 -1;45565 -1;46\
    163 -1;42709 -1;43344 -1;46798 -1;47125 -1;46511 -1;47325 -1;47434 -1;47562 -1;47463 -1;47\
    578 -1;47668 -1;47718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15306 B17472.131;27249 B17472.74;30274 B17472.75;34289 B17472.76;36639 B17472.77;34315 B17472.\
    78;36650 B17472.79;42034 B17472.149;42835 B17472.81;39698 B17472.82;41874 B17472.83;42667 B174\
    72.84;43323 B17472.85;45577 B17472.86;46151 B17472.87;46783 B17472.150;47112 B17472.89;39736 B\
    17472.90;41888 B17472.142;45565 B17472.151;46163 B17472.93;42709 B17472.94;43344 B17472.95;467\
    98 B17472.96;47125 B17472.97;46511 B17472.98;47325 B17472.157;47434 B17472.152;47562 B17472.10\
    1;47463 B17472.102;47578 B17472.133;47668 B17472.104;47718 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15300 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-302911) 16777216, degreeTerms% "15300 1;15\
    305 -1;27276 -1;30274 -1;34360 -1;36639 -1;34383 -1;36650 -1;42050 -1;42835 -1;39768 -1;41\
    874 -1;42744 -1;43323 -1;45602 -1;46151 -1;46827 -1;47112 -1;39792 -1;41888 -1;45611 -1;46\
    163 -1;42776 -1;43344 -1;46833 -1;47125 -1;46555 -1;47325 -1;47475 -1;47562 -1;47490 -1;47\
    578 -1;47688 -1;47718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15305 B17472.131;27276 B17472.134;30274 B17472.75;34360 B17472.108;36639 B17472.77;34383 B1747\
    2.135;36650 B17472.79;42050 B17472.110;42835 B17472.81;39768 B17472.124;41874 B17472.83;42744 \
    B17472.112;43323 B17472.85;45602 B17472.126;46151 B17472.87;46827 B17472.114;47112 B17472.89;3\
    9792 B17472.136;41888 B17472.142;45611 B17472.116;46163 B17472.93;42776 B17472.137;43344 B1747\
    2.95;46833 B17472.118;47125 B17472.97;46555 B17472.128;47325 B17472.157;47475 B17472.120;4756\
    2 B17472.101;47490 B17472.130;47578 B17472.133;47688 B17472.122;47718 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15300 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1333059) 67108864, degreeTerms% "15300 1;1\
    5304 -1;31102 -1;34289 -1;34360 -1;36639 -1;39870 -1;42034 -1;42050 -1;42835 -1;40205 -1;4\
    2667 -1;42744 -1;43323 -1;46263 -1;46783 -1;46827 -1;47112 -1;44248 -1;45565 -1;45611 -1;4\
    6163 -1;46307 -1;46798 -1;46833 -1;47125 -1;46899 -1;47434 -1;47475 -1;47562 -1;47616 -1;4\
    7668 -1;47688 -1;47718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15304 B17472.131;31102 B17472.107;34289 B17472.76;34360 B17472.108;36639 B17472.77;39870 B1747\
    2.109;42034 B17472.149;42050 B17472.110;42835 B17472.81;40205 B17472.111;42667 B17472.84;4274\
    4 B17472.112;43323 B17472.85;46263 B17472.113;46783 B17472.150;46827 B17472.114;47112 B17472.8\
    9;44248 B17472.115;45565 B17472.151;45611 B17472.116;46163 B17472.93;46307 B17472.117;46798 B1\
    7472.96;46833 B17472.118;47125 B17472.97;46899 B17472.119;47434 B17472.152;47475 B17472.120;47\
    562 B17472.101;47616 B17472.121;47668 B17472.104;47688 B17472.122;47718 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15300 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-786777) 33554432, degreeTerms% "15300 1;15\
    303 -1;31136 -1;34315 -1;34383 -1;36650 -1;39870 -1;42034 -1;42050 -1;42835 -1;44271 -1;45\
    577 -1;45602 -1;46151 -1;46263 -1;46783 -1;46827 -1;47112 -1;40260 -1;42709 -1;42776 -1;43\
    344 -1;46307 -1;46798 -1;46833 -1;47125 -1;46951 -1;47463 -1;47490 -1;47578 -1;47616 -1;47\
    668 -1;47688 -1;47718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15303 B17472.131;31136 B17472.138;34315 B17472.78;34383 B17472.135;36650 B17472.79;39870 B1747\
    2.109;42034 B17472.149;42050 B17472.110;42835 B17472.81;44271 B17472.125;45577 B17472.86;4560\
    2 B17472.126;46151 B17472.87;46263 B17472.113;46783 B17472.150;46827 B17472.114;47112 B17472.8\
    9;40260 B17472.139;42709 B17472.94;42776 B17472.137;43344 B17472.95;46307 B17472.117;46798 B17\
    472.96;46833 B17472.118;47125 B17472.97;46951 B17472.129;47463 B17472.102;47490 B17472.130;475\
    78 B17472.133;47616 B17472.121;47668 B17472.104;47688 B17472.122;47718 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15300 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1424243) 67108864, degreeTerms% "15300 1;1\
    5302 -1;37929 -1;39698 -1;39768 -1;41874 -1;40205 -1;42667 -1;42744 -1;43323 -1;44271 -1;4\
    5577 -1;45602 -1;46151 -1;46263 -1;46783 -1;46827 -1;47112 -1;44607 -1;46511 -1;46555 -1;4\
    7325 -1;46899 -1;47434 -1;47475 -1;47562 -1;46951 -1;47463 -1;47490 -1;47578 -1;47616 -1;4\
    7668 -1;47688 -1;47718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15302 B17472.131;37929 B17472.123;39698 B17472.82;39768 B17472.124;41874 B17472.83;40205 B1747\
    2.111;42667 B17472.84;42744 B17472.112;43323 B17472.85;44271 B17472.125;45577 B17472.86;45602 \
    B17472.126;46151 B17472.87;46263 B17472.113;46783 B17472.150;46827 B17472.114;47112 B17472.89;\
    44607 B17472.127;46511 B17472.98;46555 B17472.128;47325 B17472.157;46899 B17472.119;47434 B174\
    72.152;47475 B17472.120;47562 B17472.101;46951 B17472.129;47463 B17472.102;47490 B17472.130;47\
    578 B17472.133;47616 B17472.121;47668 B17472.104;47688 B17472.122;47718 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15300 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1290691) 67108864, degreeTerms% "15300 1;1\
    5301 -1;37967 -1;39736 -1;39792 -1;41888 -1;44248 -1;45565 -1;45611 -1;46163 -1;40260 -1;4\
    2709 -1;42776 -1;43344 -1;46307 -1;46798 -1;46833 -1;47125 -1;44607 -1;46511 -1;46555 -1;4\
    7325 -1;46899 -1;47434 -1;47475 -1;47562 -1;46951 -1;47463 -1;47490 -1;47578 -1;47616 -1;4\
    7668 -1;47688 -1;47718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15301 B17472.131;37967 B17472.140;39736 B17472.90;39792 B17472.136;41888 B17472.142;4424\
      8 B17472.115;45565 B17472.151;45611 B17472.116;46163 B17472.93;40260 B17472.139;42709 B1\
      7472.94;42776 B17472.137;43344 B17472.95;46307 B17472.117;46798 B17472.96;46833 B17472.1\
      18;47125 B17472.97;44607 B17472.127;46511 B17472.98;46555 B17472.128;47325 B17472.157;46\
      899 B17472.119;47434 B17472.152;47475 B17472.120;47562 B17472.101;46951 B17472.129;4746\
      3 B17472.102;47490 B17472.130;47578 B17472.133;47616 B17472.121;47668 B17472.104;47688 B\
      17472.122;47718 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17520
end
end

/- ENReplay.Batches.Degree.B0274 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17536


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15307 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-268575) 16777216, degreeTerms% "15307 1;15313 -\
    1;27250 -1;30275 -1;34290 -1;36640 -1;34314 -1;36649 -1;42035 -1;42836 -1;39725 -1;41877 -1;42\
    670 -1;43325 -1;45579 -1;46152 -1;46785 -1;47113 -1;39699 -1;41875 -1;45562 -1;46162 -1;42695 \
    -1;43334 -1;46797 -1;47124 -1;46512 -1;47326 -1;47436 -1;47564 -1;47451 -1;47577 -1;47669 -1;4\
    7719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15313 B17472.131;27250 B17472.74;30275 B17472.75;34290 B17472.76;36640 B17472.77;34314 B17472.\
    78;36649 B17472.79;42035 B17472.158;42836 B17472.81;39725 B17472.82;41877 B17472.83;42670 B174\
    72.84;43325 B17472.85;45579 B17472.86;46152 B17472.87;46785 B17472.150;47113 B17472.89;39699 B\
    17472.90;41875 B17472.142;45562 B17472.151;46162 B17472.93;42695 B17472.94;43334 B17472.95;467\
    97 B17472.155;47124 B17472.97;46512 B17472.145;47326 B17472.146;47436 B17472.152;47564 B17472.\
    101;47451 B17472.156;47577 B17472.103;47669 B17472.104;47719 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15307 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-984151) 67108864, degreeTerms% "15307 1;15312 -\
    1;27277 -1;30275 -1;34361 -1;36640 -1;34382 -1;36649 -1;42051 -1;42836 -1;39788 -1;41877 -1;42\
    746 -1;43325 -1;45603 -1;46152 -1;46828 -1;47113 -1;39769 -1;41875 -1;45610 -1;46162 -1;42771 \
    -1;43334 -1;46832 -1;47124 -1;46556 -1;47326 -1;47477 -1;47564 -1;47481 -1;47577 -1;47689 -1;4\
    7719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15312 B17472.131;27277 B17472.134;30275 B17472.75;34361 B17472.108;36640 B17472.77;34382 B1747\
    2.135;36649 B17472.79;42051 B17472.110;42836 B17472.81;39788 B17472.124;41877 B17472.83;42746 \
    B17472.112;43325 B17472.85;45603 B17472.126;46152 B17472.87;46828 B17472.114;47113 B17472.89;3\
    9769 B17472.136;41875 B17472.142;45610 B17472.116;46162 B17472.93;42771 B17472.137;43334 B1747\
    2.95;46832 B17472.118;47124 B17472.97;46556 B17472.148;47326 B17472.146;47477 B17472.120;4756\
    4 B17472.101;47481 B17472.130;47577 B17472.103;47689 B17472.122;47719 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15307 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-987555) 67108864, degreeTerms% "15307 1;15311 -\
    1;31103 -1;34290 -1;34361 -1;36640 -1;39871 -1;42035 -1;42051 -1;42836 -1;40211 -1;42670 -1;42\
    746 -1;43325 -1;46264 -1;46785 -1;46828 -1;47113 -1;44243 -1;45562 -1;45610 -1;46162 -1;46306 \
    -1;46797 -1;46832 -1;47124 -1;46903 -1;47436 -1;47477 -1;47564 -1;47617 -1;47669 -1;47689 -1;4\
    7719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15311 B17472.131;31103 B17472.107;34290 B17472.76;34361 B17472.108;36640 B17472.77;39871 B1747\
    2.109;42035 B17472.158;42051 B17472.110;42836 B17472.81;40211 B17472.111;42670 B17472.84;4274\
    6 B17472.112;43325 B17472.85;46264 B17472.113;46785 B17472.150;46828 B17472.114;47113 B17472.8\
    9;44243 B17472.115;45562 B17472.151;45610 B17472.116;46162 B17472.93;46306 B17472.117;46797 B1\
    7472.155;46832 B17472.118;47124 B17472.97;46903 B17472.119;47436 B17472.152;47477 B17472.120;4\
    7564 B17472.101;47617 B17472.121;47669 B17472.104;47689 B17472.122;47719 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15307 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-105633) 8388608, degreeTerms% "15307 1;1531\
    0 -1;31135 -1;34314 -1;34382 -1;36649 -1;39871 -1;42035 -1;42051 -1;42836 -1;44286 -1;4557\
    9 -1;45603 -1;46152 -1;46264 -1;46785 -1;46828 -1;47113 -1;40243 -1;42695 -1;42771 -1;4333\
    4 -1;46306 -1;46797 -1;46832 -1;47124 -1;46934 -1;47451 -1;47481 -1;47577 -1;47617 -1;4766\
    9 -1;47689 -1;47719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15310 B17472.131;31135 B17472.138;34314 B17472.78;34382 B17472.135;36649 B17472.79;39871 B1747\
    2.109;42035 B17472.158;42051 B17472.110;42836 B17472.81;44286 B17472.125;45579 B17472.86;4560\
    3 B17472.126;46152 B17472.87;46264 B17472.113;46785 B17472.150;46828 B17472.114;47113 B17472.8\
    9;40243 B17472.139;42695 B17472.94;42771 B17472.137;43334 B17472.95;46306 B17472.117;46797 B17\
    472.155;46832 B17472.118;47124 B17472.97;46934 B17472.129;47451 B17472.156;47481 B17472.130;47\
    577 B17472.103;47617 B17472.121;47669 B17472.104;47689 B17472.122;47719 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15307 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1073415) 67108864, degreeTerms% "15307 1;15\
    309 -1;37960 -1;39725 -1;39788 -1;41877 -1;40211 -1;42670 -1;42746 -1;43325 -1;44286 -1;45\
    579 -1;45603 -1;46152 -1;46264 -1;46785 -1;46828 -1;47113 -1;44608 -1;46512 -1;46556 -1;47\
    326 -1;46903 -1;47436 -1;47477 -1;47564 -1;46934 -1;47451 -1;47481 -1;47577 -1;47617 -1;47\
    669 -1;47689 -1;47719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15309 B17472.131;37960 B17472.123;39725 B17472.82;39788 B17472.124;41877 B17472.83;40211 B1747\
    2.111;42670 B17472.84;42746 B17472.112;43325 B17472.85;44286 B17472.125;45579 B17472.86;45603 \
    B17472.126;46152 B17472.87;46264 B17472.113;46785 B17472.150;46828 B17472.114;47113 B17472.89;\
    44608 B17472.147;46512 B17472.145;46556 B17472.148;47326 B17472.146;46903 B17472.119;47436 B17\
    472.152;47477 B17472.120;47564 B17472.101;46934 B17472.129;47451 B17472.156;47481 B17472.130;4\
    7577 B17472.103;47617 B17472.121;47669 B17472.104;47689 B17472.122;47719 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15307 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-43599) 4194304, degreeTerms% "15307 1;1530\
    8 -1;37930 -1;39699 -1;39769 -1;41875 -1;44243 -1;45562 -1;45610 -1;46162 -1;40243 -1;4269\
    5 -1;42771 -1;43334 -1;46306 -1;46797 -1;46832 -1;47124 -1;44608 -1;46512 -1;46556 -1;4732\
    6 -1;46903 -1;47436 -1;47477 -1;47564 -1;46934 -1;47451 -1;47481 -1;47577 -1;47617 -1;4766\
    9 -1;47689 -1;47719 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15308 B17472.131;37930 B17472.140;39699 B17472.90;39769 B17472.136;41875 B17472.142;4424\
      3 B17472.115;45562 B17472.151;45610 B17472.116;46162 B17472.93;40243 B17472.139;42695 B1\
      7472.94;42771 B17472.137;43334 B17472.95;46306 B17472.117;46797 B17472.155;46832 B17472.\
      118;47124 B17472.97;44608 B17472.147;46512 B17472.145;46556 B17472.148;47326 B17472.146;\
      46903 B17472.119;47436 B17472.152;47477 B17472.120;47564 B17472.101;46934 B17472.129;474\
      51 B17472.156;47481 B17472.130;47577 B17472.103;47617 B17472.121;47669 B17472.104;47689 \
      B17472.122;47719 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15314 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1054461) 67108864, degreeTerms% "15314 1;15\
    319 -1;27252 -1;30277 -1;34292 -1;36641 -1;34321 -1;36651 -1;42036 -1;42837 -1;39730 -1;41\
    878 -1;42671 -1;43326 -1;45580 -1;46153 -1;46786 -1;47114 -1;39742 -1;41889 -1;45568 -1;46\
    164 -1;42715 -1;43345 -1;46800 -1;47126 -1;46540 -1;47327 -1;47438 -1;47565 -1;47466 -1;47\
    579 -1;47670 -1;47720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15319 B17472.144;27252 B17472.74;30277 B17472.75;34292 B17472.76;36641 B17472.77;34321 B1\
      7472.78;36651 B17472.79;42036 B17472.149;42837 B17472.81;39730 B17472.82;41878 B17472.83\
      \x3b42671 B17472.84;43326 B17472.85;45580 B17472.86;46153 B17472.87;46786 B17472.150;471\
      14 B17472.89;39742 B17472.90;41889 B17472.91;45568 B17472.151;46164 B17472.93;42715 B174\
      72.94;43345 B17472.95;46800 B17472.96;47126 B17472.97;46540 B17472.98;47327 B17472.132;4\
      7438 B17472.152;47565 B17472.101;47466 B17472.102;47579 B17472.133;47670 B17472.104;4772\
      0 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1054461) 67108864, degreeTerms% "15314 1;15\
    319 -1;27252 -1;30277 -1;34292 -1;36641 -1;34321 -1;36651 -1;42036 -1;42837 -1;39730 -1;41\
    878 -1;42671 -1;43326 -1;45580 -1;46153 -1;46786 -1;47114 -1;39742 -1;41889 -1;45568 -1;46\
    164 -1;42715 -1;43345 -1;46800 -1;47126 -1;46540 -1;47327 -1;47438 -1;47565 -1;47466 -1;47\
    579 -1;47670 -1;47720 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15314 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-167409) 8388608, degreeTerms% "15314 1;1531\
    8 -1;31096 -1;34292 -2;36641 -1;39862 -1;42036 -2;42837 -1;40201 -1;42671 -2;43326 -1;4625\
    7 -1;46786 -2;47114 -1;44240 -1;45568 -2;46164 -1;46308 -1;46800 -2;47126 -1;46896 -1;4743\
    8 -2;47565 -1;47618 -1;47670 -2;47720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15318 B17472.131;31096 B17472.107;34292 B17472.76;34292 B17472.108;36641 B17472.77;39862 B1747\
    2.109;42036 B17472.149;42036 B17472.159;42837 B17472.81;40201 B17472.111;42671 B17472.84;4267\
    1 B17472.112;43326 B17472.85;46257 B17472.113;46786 B17472.150;46786 B17472.160;47114 B17472.8\
    9;44240 B17472.115;45568 B17472.151;45568 B17472.161;46164 B17472.93;46308 B17472.117;46800 B1\
    7472.96;46800 B17472.118;47126 B17472.97;46896 B17472.119;47438 B17472.152;47438 B17472.162;47\
    565 B17472.101;47618 B17472.121;47670 B17472.104;47670 B17472.122;47720 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15314 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1455299) 67108864, degreeTerms% "15314 1;15317 \
    -1;31137 -1;34321 -2;36651 -1;39862 -1;42036 -2;42837 -1;44287 -1;45580 -2;46153 -1;46257 -1;4\
    6786 -2;47114 -1;40261 -1;42715 -2;43345 -1;46308 -1;46800 -2;47126 -1;46959 -1;47466 -2;4757\
    9 -1;47618 -1;47670 -2;47720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15317 B17472.131;31137 B17472.138;34321 B17472.78;34321 B17472.135;36651 B17472.79;39862 B1747\
    2.109;42036 B17472.149;42036 B17472.159;42837 B17472.81;44287 B17472.125;45580 B17472.86;4558\
    0 B17472.126;46153 B17472.87;46257 B17472.113;46786 B17472.150;46786 B17472.160;47114 B17472.8\
    9;40261 B17472.139;42715 B17472.94;42715 B17472.137;43345 B17472.95;46308 B17472.117;46800 B17\
    472.96;46800 B17472.118;47126 B17472.97;46959 B17472.129;47466 B17472.102;47466 B17472.130;475\
    79 B17472.133;47618 B17472.121;47670 B17472.104;47670 B17472.122;47720 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15314 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1411287) 67108864, degreeTerms% "15314 1;1\
    5316 -1;37961 -1;39730 -2;41878 -1;40201 -1;42671 -2;43326 -1;44287 -1;45580 -2;46153 -1;4\
    6257 -1;46786 -2;47114 -1;44631 -1;46540 -2;47327 -1;46896 -1;47438 -2;47565 -1;46959 -1;4\
    7466 -2;47579 -1;47618 -1;47670 -2;47720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15316 B17472.131;37961 B17472.123;39730 B17472.82;39730 B17472.124;41878 B17472.83;40201 B1747\
    2.111;42671 B17472.84;42671 B17472.112;43326 B17472.85;44287 B17472.125;45580 B17472.86;45580 \
    B17472.126;46153 B17472.87;46257 B17472.113;46786 B17472.150;46786 B17472.160;47114 B17472.89;\
    44631 B17472.127;46540 B17472.98;46540 B17472.128;47327 B17472.132;46896 B17472.119;47438 B174\
    72.152;47438 B17472.162;47565 B17472.101;46959 B17472.129;47466 B17472.102;47466 B17472.130;47\
    579 B17472.133;47618 B17472.121;47670 B17472.104;47670 B17472.122;47720 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15314 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-22491) 1048576, degreeTerms% "15314 1;1531\
    5 -1;37968 -1;39742 -2;41889 -1;44240 -1;45568 -2;46164 -1;40261 -1;42715 -2;43345 -1;4630\
    8 -1;46800 -2;47126 -1;44631 -1;46540 -2;47327 -1;46896 -1;47438 -2;47565 -1;46959 -1;4746\
    6 -2;47579 -1;47618 -1;47670 -2;47720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15315 B17472.131;37968 B17472.140;39742 B17472.90;39742 B17472.136;41889 B17472.91;44240 \
      B17472.115;45568 B17472.151;45568 B17472.161;46164 B17472.93;40261 B17472.139;42715 B174\
      72.94;42715 B17472.137;43345 B17472.95;46308 B17472.117;46800 B17472.96;46800 B17472.118\
      \x3b47126 B17472.97;44631 B17472.127;46540 B17472.98;46540 B17472.128;47327 B17472.132;4\
      6896 B17472.119;47438 B17472.152;47438 B17472.162;47565 B17472.101;46959 B17472.129;4746\
      6 B17472.102;47466 B17472.130;47579 B17472.133;47618 B17472.121;47670 B17472.104;47670 B\
      17472.122;47720 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15320 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-680729) 67108864, degreeTerms% "15320 1;15323 \
    -1;27253 -1;30278 -1;34296 -1;36642 -2;34317 -1;42038 -1;42838 -1;39731 -1;41880 -2;42676 -1;4\
    3328 -2;45581 -1;46154 -2;46790 -1;47115 -2;39741 -1;45573 -1;42710 -1;46799 -1;46541 -1;4732\
    9 -1;47444 -1;47568 -2;47464 -1;47671 -1;47721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15323 B17472.73;27253 B17472.74;30278 B17472.75;34296 B17472.76;36642 B17472.77;34317 B17472.7\
    8;36642 B17472.163;42038 B17472.149;42838 B17472.81;39731 B17472.82;41880 B17472.83;42676 B174\
    72.84;43328 B17472.85;45581 B17472.86;46154 B17472.87;46790 B17472.150;47115 B17472.89;39741 B\
    17472.90;41880 B17472.164;45573 B17472.151;46154 B17472.165;42710 B17472.94;43328 B17472.166;4\
    6799 B17472.96;47115 B17472.167;46541 B17472.98;47329 B17472.143;47444 B17472.152;47568 B17472\
    .101;47464 B17472.102;47568 B17472.168;47671 B17472.104;47721 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15320 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-680729) 67108864, degreeTerms% "15320 1;15323 \
    -1;27253 -1;30278 -1;34317 -1;36642 -2;34296 -1;42038 -1;42838 -1;39741 -1;41880 -2;42710 -1;4\
    3328 -2;45573 -1;46154 -2;46799 -1;47115 -2;39731 -1;45581 -1;42676 -1;46790 -1;46541 -1;4732\
    9 -1;47464 -1;47568 -2;47444 -1;47671 -1;47721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15323 B17472.73;27253 B17472.74;30278 B17472.75;34296 B17472.76;36642 B17472.77;34317 B17472.7\
    8;36642 B17472.163;42038 B17472.149;42838 B17472.81;39731 B17472.82;41880 B17472.83;42676 B174\
    72.84;43328 B17472.85;45581 B17472.86;46154 B17472.87;46790 B17472.150;47115 B17472.89;39741 B\
    17472.90;41880 B17472.164;45573 B17472.151;46154 B17472.165;42710 B17472.94;43328 B17472.166;4\
    6799 B17472.96;47115 B17472.167;46541 B17472.98;47329 B17472.143;47444 B17472.152;47568 B17472\
    .101;47464 B17472.102;47568 B17472.168;47671 B17472.104;47721 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15320 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-143551) 67108864, degreeTerms% "15320 1;15322 \
    -1;31104 -1;34296 -1;34317 -1;36642 -1;39866 -1;42038 -2;42838 -1;40212 -1;42676 -1;42710 -1;4\
    3328 -1;46265 -2;46790 -2;46799 -2;47115 -2;44249 -1;45573 -1;45581 -1;46154 -1;46908 -1;4744\
    4 -1;47464 -1;47568 -1;47619 -1;47671 -2;47721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15322 B17472.73;31104 B17472.107;34296 B17472.76;34317 B17472.108;36642 B17472.77;39866 B17472\
    .109;42038 B17472.149;42038 B17472.169;42838 B17472.81;40212 B17472.111;42676 B17472.84;42710 \
    B17472.112;43328 B17472.85;46265 B17472.113;46790 B17472.150;46799 B17472.114;47115 B17472.89;\
    44249 B17472.115;45573 B17472.151;45581 B17472.116;46154 B17472.165;46265 B17472.170;46799 B17\
    472.96;46790 B17472.171;47115 B17472.167;46908 B17472.119;47444 B17472.152;47464 B17472.120;47\
    568 B17472.101;47619 B17472.121;47671 B17472.104;47671 B17472.172;47721 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15320 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-143551) 67108864, degreeTerms% "15320 1;15322 \
    -1;31104 -1;34317 -1;34296 -1;36642 -1;39866 -1;42038 -2;42838 -1;44249 -1;45581 -1;45573 -1;4\
    6154 -1;46265 -2;46790 -2;46799 -2;47115 -2;40212 -1;42710 -1;42676 -1;43328 -1;46908 -1;4746\
    4 -1;47444 -1;47568 -1;47619 -1;47671 -2;47721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15322 B17472.73;31104 B17472.107;34296 B17472.76;34317 B17472.108;36642 B17472.77;39866 B17472\
    .109;42038 B17472.149;42038 B17472.169;42838 B17472.81;40212 B17472.111;42676 B17472.84;42710 \
    B17472.112;43328 B17472.85;46265 B17472.113;46790 B17472.150;46799 B17472.114;47115 B17472.89;\
    44249 B17472.115;45573 B17472.151;45581 B17472.116;46154 B17472.165;46265 B17472.170;46799 B17\
    472.96;46790 B17472.171;47115 B17472.167;46908 B17472.119;47444 B17472.152;47464 B17472.120;47\
    568 B17472.101;47619 B17472.121;47671 B17472.104;47671 B17472.172;47721 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17552


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15320 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-671107) 67108864, degreeTerms% "15320 1;15321 -\
    1;37962 -1;39731 -1;39741 -1;41880 -1;40212 -1;42676 -1;42710 -1;43328 -1;44249 -1;45581 -1;45\
    573 -1;46154 -1;46265 -1;46790 -1;46799 -1;47115 -1;44632 -1;46541 -2;47329 -1;46908 -2;47444 \
    -2;47464 -2;47568 -2;47619 -1;47671 -2;47721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15321 B17472.73;37962 B17472.123;39731 B17472.82;39741 B17472.124;41880 B17472.83;40212 B17472\
    .111;42676 B17472.84;42710 B17472.112;43328 B17472.85;44249 B17472.173;45581 B17472.86;45573 B\
    17472.174;46154 B17472.87;46265 B17472.113;46790 B17472.150;46799 B17472.114;47115 B17472.89;4\
    4632 B17472.127;46541 B17472.98;46541 B17472.148;47329 B17472.143;46908 B17472.119;47444 B1747\
    2.152;47464 B17472.120;47568 B17472.101;46908 B17472.175;47464 B17472.102;47444 B17472.176;475\
    68 B17472.168;47619 B17472.121;47671 B17472.104;47671 B17472.172;47721 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15320 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-671107) 67108864, degreeTerms% "15320 1;15321 -\
    1;37962 -1;39741 -1;39731 -1;41880 -1;44249 -1;45573 -1;45581 -1;46154 -1;40212 -1;42710 -1;42\
    676 -1;43328 -1;46265 -1;46799 -1;46790 -1;47115 -1;44632 -1;46541 -2;47329 -1;46908 -2;47444 \
    -2;47464 -2;47568 -2;47619 -1;47671 -2;47721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15321 B17472.73;37962 B17472.123;39731 B17472.82;39741 B17472.124;41880 B17472.83;40212 B17472\
    .111;42676 B17472.84;42710 B17472.112;43328 B17472.85;44249 B17472.173;45581 B17472.86;45573 B\
    17472.174;46154 B17472.87;46265 B17472.113;46790 B17472.150;46799 B17472.114;47115 B17472.89;4\
    4632 B17472.127;46541 B17472.98;46541 B17472.148;47329 B17472.143;46908 B17472.119;47444 B1747\
    2.152;47464 B17472.120;47568 B17472.101;46908 B17472.175;47464 B17472.102;47444 B17472.176;475\
    68 B17472.168;47619 B17472.121;47671 B17472.104;47671 B17472.172;47721 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15324 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1034823) 67108864, degreeTerms% "15324 1;15\
    330 -1;27254 -1;30279 -1;34297 -1;36643 -1;34323 -1;36653 -1;42039 -1;42840 -1;39727 -1;41\
    879 -1;42675 -1;43327 -1;45582 -1;46155 -1;46791 -1;47116 -1;39743 -1;41890 -1;45574 -1;46\
    166 -1;42716 -1;43347 -1;46802 -1;47129 -1;46534 -1;47328 -1;47442 -1;47567 -1;47467 -1;47\
    581 -1;47672 -1;47722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15330 B17472.131;27254 B17472.74;30279 B17472.75;34297 B17472.76;36643 B17472.77;34323 B17472.\
    78;36653 B17472.79;42039 B17472.149;42840 B17472.81;39727 B17472.82;41879 B17472.83;42675 B174\
    72.84;43327 B17472.85;45582 B17472.86;46155 B17472.87;46791 B17472.150;47116 B17472.89;39743 B\
    17472.90;41890 B17472.142;45574 B17472.151;46166 B17472.93;42716 B17472.94;43347 B17472.95;468\
    02 B17472.96;47129 B17472.97;46534 B17472.98;47328 B17472.132;47442 B17472.152;47567 B17472.10\
    1;47467 B17472.102;47581 B17472.133;47672 B17472.104;47722 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15324 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-711127) 33554432, degreeTerms% "15324 1;15329 -\
    1;27262 -1;30279 -1;34328 -1;36643 -1;34342 -1;36653 -1;42043 -1;42840 -1;39705 -1;41879 -1;42\
    698 -1;43327 -1;45586 -1;46155 -1;46808 -1;47116 -1;39752 -1;41890 -1;45592 -1;46166 -1;42736 \
    -1;43347 -1;46820 -1;47129 -1;46520 -1;47328 -1;47452 -1;47567 -1;47470 -1;47581 -1;47679 -1;4\
    7722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15329 B17472.131;27262 B17472.134;30279 B17472.75;34328 B17472.108;36643 B17472.77;34342 B1747\
    2.135;36653 B17472.79;42043 B17472.159;42840 B17472.81;39705 B17472.124;41879 B17472.83;42698 \
    B17472.112;43327 B17472.85;45586 B17472.174;46155 B17472.87;46808 B17472.160;47116 B17472.89;3\
    9752 B17472.136;41890 B17472.142;45592 B17472.161;46166 B17472.93;42736 B17472.137;43347 B1747\
    2.95;46820 B17472.118;47129 B17472.97;46520 B17472.128;47328 B17472.132;47452 B17472.162;4756\
    7 B17472.101;47470 B17472.176;47581 B17472.133;47679 B17472.122;47722 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15324 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-226531) 16777216, degreeTerms% "15324 1;15328 -\
    1;31105 -1;34297 -1;34328 -1;36643 -1;39872 -1;42039 -1;42043 -1;42840 -1;40206 -1;42675 -1;42\
    698 -1;43327 -1;46266 -1;46791 -1;46808 -1;47116 -1;44250 -1;45574 -1;45592 -1;46166 -1;46310 \
    -1;46802 -1;46820 -1;47129 -1;46900 -1;47442 -1;47452 -1;47567 -1;47620 -1;47672 -1;47679 -1;4\
    7722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15328 B17472.131;31105 B17472.107;34297 B17472.76;34328 B17472.108;36643 B17472.77;39872 B1747\
    2.109;42039 B17472.149;42043 B17472.159;42840 B17472.81;40206 B17472.111;42675 B17472.84;4269\
    8 B17472.112;43327 B17472.85;46266 B17472.113;46791 B17472.150;46808 B17472.160;47116 B17472.8\
    9;44250 B17472.115;45574 B17472.151;45592 B17472.161;46166 B17472.93;46310 B17472.117;46802 B1\
    7472.96;46820 B17472.118;47129 B17472.97;46900 B17472.119;47442 B17472.152;47452 B17472.162;47\
    567 B17472.101;47620 B17472.121;47672 B17472.104;47679 B17472.122;47722 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15324 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1086523) 33554432, degreeTerms% "15324 1;15\
    327 -1;31139 -1;34323 -1;34342 -1;36653 -1;39872 -1;42039 -1;42043 -1;42840 -1;44273 -1;45\
    582 -1;45586 -1;46155 -1;46266 -1;46791 -1;46808 -1;47116 -1;40262 -1;42716 -1;42736 -1;43\
    347 -1;46310 -1;46802 -1;46820 -1;47129 -1;46952 -1;47467 -1;47470 -1;47581 -1;47620 -1;47\
    672 -1;47679 -1;47722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15327 B17472.131;31139 B17472.138;34323 B17472.78;34342 B17472.135;36653 B17472.79;39872 B1747\
    2.109;42039 B17472.149;42043 B17472.159;42840 B17472.81;44273 B17472.173;45582 B17472.86;4558\
    6 B17472.174;46155 B17472.87;46266 B17472.113;46791 B17472.150;46808 B17472.160;47116 B17472.8\
    9;40262 B17472.139;42716 B17472.94;42736 B17472.137;43347 B17472.95;46310 B17472.117;46802 B17\
    472.96;46820 B17472.118;47129 B17472.97;46952 B17472.175;47467 B17472.102;47470 B17472.176;475\
    81 B17472.133;47620 B17472.121;47672 B17472.104;47679 B17472.122;47722 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15324 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-709171) 33554432, degreeTerms% "15324 1;15326 -\
    1;37932 -1;39727 -1;39705 -1;41879 -1;40206 -1;42675 -1;42698 -1;43327 -1;44273 -1;45582 -1;45\
    586 -1;46155 -1;46266 -1;46791 -1;46808 -1;47116 -1;44609 -1;46534 -1;46520 -1;47328 -1;46900 \
    -1;47442 -1;47452 -1;47567 -1;46952 -1;47467 -1;47470 -1;47581 -1;47620 -1;47672 -1;47679 -1;4\
    7722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15326 B17472.131;37932 B17472.177;39727 B17472.82;39705 B17472.124;41879 B17472.83;40206 B1747\
    2.111;42675 B17472.84;42698 B17472.112;43327 B17472.85;44273 B17472.173;45582 B17472.86;45586 \
    B17472.174;46155 B17472.87;46266 B17472.113;46791 B17472.150;46808 B17472.160;47116 B17472.89;\
    44609 B17472.178;46534 B17472.98;46520 B17472.128;47328 B17472.132;46900 B17472.119;47442 B174\
    72.152;47452 B17472.162;47567 B17472.101;46952 B17472.175;47467 B17472.102;47470 B17472.176;47\
    581 B17472.133;47620 B17472.121;47672 B17472.104;47679 B17472.122;47722 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15324 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-430157) 16777216, degreeTerms% "15324 1;15325 -\
    1;37969 -1;39743 -1;39752 -1;41890 -1;44250 -1;45574 -1;45592 -1;46166 -1;40262 -1;42716 -1;42\
    736 -1;43347 -1;46310 -1;46802 -1;46820 -1;47129 -1;44609 -1;46534 -1;46520 -1;47328 -1;46900 \
    -1;47442 -1;47452 -1;47567 -1;46952 -1;47467 -1;47470 -1;47581 -1;47620 -1;47672 -1;47679 -1;4\
    7722 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15325 B17472.131;37969 B17472.140;39743 B17472.90;39752 B17472.136;41890 B17472.142;4425\
      0 B17472.115;45574 B17472.151;45592 B17472.161;46166 B17472.93;40262 B17472.139;42716 B1\
      7472.94;42736 B17472.137;43347 B17472.95;46310 B17472.117;46802 B17472.96;46820 B17472.1\
      18;47129 B17472.97;44609 B17472.178;46534 B17472.98;46520 B17472.128;47328 B17472.132;46\
      900 B17472.119;47442 B17472.152;47452 B17472.162;47567 B17472.101;46952 B17472.175;4746\
      7 B17472.102;47470 B17472.176;47581 B17472.133;47620 B17472.121;47672 B17472.104;47679 B\
      17472.122;47722 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15331 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-406407) 33554432, degreeTerms% "15331 1;15337 -\
    1;27255 -1;30280 -1;34298 -1;36644 -1;34322 -1;36652 -1;42040 -1;42841 -1;39732 -1;41882 -1;42\
    677 -1;43329 -1;45583 -1;46156 -1;46792 -1;47117 -1;39738 -1;41880 -1;45571 -1;46165 -1;42714 \
    -1;43337 -1;46801 -1;47128 -1;46537 -1;47329 -1;47443 -1;47569 -1;47465 -1;47580 -1;47673 -1;4\
    7723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15337 B17472.131;27255 B17472.74;30280 B17472.75;34298 B17472.76;36644 B17472.77;34322 B17472.\
    78;36652 B17472.79;42040 B17472.149;42841 B17472.81;39732 B17472.82;41882 B17472.83;42677 B174\
    72.84;43329 B17472.85;45583 B17472.86;46156 B17472.87;46792 B17472.150;47117 B17472.89;39738 B\
    17472.90;41880 B17472.179;45571 B17472.151;46165 B17472.93;42714 B17472.94;43337 B17472.166;46\
    801 B17472.96;47128 B17472.97;46537 B17472.98;47329 B17472.132;47443 B17472.152;47569 B17472.1\
    01;47465 B17472.102;47580 B17472.133;47673 B17472.104;47723 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15331 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1616057) 67108864, degreeTerms% "15331 1;15\
    336 -1;27263 -1;30280 -1;34338 -1;36644 -1;34332 -1;36652 -1;42045 -1;42841 -1;39751 -1;41\
    882 -1;42731 -1;43329 -1;45597 -1;46156 -1;46819 -1;47117 -1;39706 -1;41880 -1;45581 -1;46\
    165 -1;42703 -1;43337 -1;46812 -1;47128 -1;46521 -1;47329 -1;47464 -1;47569 -1;47458 -1;47\
    580 -1;47680 -1;47723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15336 B17472.131;27263 B17472.180;30280 B17472.75;34338 B17472.108;36644 B17472.77;34332 B1747\
    2.135;36652 B17472.79;42045 B17472.169;42841 B17472.81;39751 B17472.124;41882 B17472.83;42731 \
    B17472.112;43329 B17472.85;45597 B17472.174;46156 B17472.87;46819 B17472.114;47117 B17472.89;3\
    9706 B17472.136;41880 B17472.179;45581 B17472.161;46165 B17472.93;42703 B17472.137;43337 B1747\
    2.166;46812 B17472.171;47128 B17472.97;46521 B17472.148;47329 B17472.132;47464 B17472.162;4756\
    9 B17472.101;47458 B17472.176;47580 B17472.133;47680 B17472.172;47723 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15331 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-874897) 67108864, degreeTerms% "15331 1;15\
    335 -1;31106 -1;34298 -1;34338 -1;36644 -1;39873 -1;42040 -1;42045 -1;42841 -1;40213 -1;42\
    677 -1;42731 -1;43329 -1;46267 -1;46792 -1;46819 -1;47117 -1;44244 -1;45571 -1;45581 -1;46\
    165 -1;46309 -1;46801 -1;46812 -1;47128 -1;46904 -1;47443 -1;47464 -1;47569 -1;47621 -1;47\
    673 -1;47680 -1;47723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15335 B17472.131;31106 B17472.107;34298 B17472.76;34338 B17472.108;36644 B17472.77;39873 B1747\
    2.109;42040 B17472.149;42045 B17472.169;42841 B17472.81;40213 B17472.111;42677 B17472.84;4273\
    1 B17472.112;43329 B17472.85;46267 B17472.113;46792 B17472.150;46819 B17472.114;47117 B17472.8\
    9;44244 B17472.115;45571 B17472.151;45581 B17472.161;46165 B17472.93;46309 B17472.117;46801 B1\
    7472.96;46812 B17472.171;47128 B17472.97;46904 B17472.119;47443 B17472.152;47464 B17472.162;47\
    569 B17472.101;47621 B17472.121;47673 B17472.104;47680 B17472.172;47723 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15331 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-726765) 33554432, degreeTerms% "15331 1;15\
    334 -1;31138 -1;34322 -1;34332 -1;36652 -1;39873 -1;42040 -1;42045 -1;42841 -1;44288 -1;45\
    583 -1;45597 -1;46156 -1;46267 -1;46792 -1;46819 -1;47117 -1;40245 -1;42714 -1;42703 -1;43\
    337 -1;46309 -1;46801 -1;46812 -1;47128 -1;46935 -1;47465 -1;47458 -1;47580 -1;47621 -1;47\
    673 -1;47680 -1;47723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15334 B17472.131;31138 B17472.138;34322 B17472.78;34332 B17472.135;36652 B17472.79;39873 B1747\
    2.109;42040 B17472.149;42045 B17472.169;42841 B17472.81;44288 B17472.125;45583 B17472.86;4559\
    7 B17472.174;46156 B17472.87;46267 B17472.113;46792 B17472.150;46819 B17472.114;47117 B17472.8\
    9;40245 B17472.181;42714 B17472.94;42703 B17472.137;43337 B17472.166;46309 B17472.117;46801 B1\
    7472.96;46812 B17472.171;47128 B17472.97;46935 B17472.175;47465 B17472.102;47458 B17472.176;47\
    580 B17472.133;47621 B17472.121;47673 B17472.104;47680 B17472.172;47723 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15331 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-399875) 33554432, degreeTerms% "15331 1;15\
    333 -1;37963 -1;39732 -1;39751 -1;41882 -1;40213 -1;42677 -1;42731 -1;43329 -1;44288 -1;45\
    583 -1;45597 -1;46156 -1;46267 -1;46792 -1;46819 -1;47117 -1;44610 -1;46537 -1;46521 -1;47\
    329 -1;46904 -1;47443 -1;47464 -1;47569 -1;46935 -1;47465 -1;47458 -1;47580 -1;47621 -1;47\
    673 -1;47680 -1;47723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15333 B17472.131;37963 B17472.123;39732 B17472.82;39751 B17472.124;41882 B17472.83;40213 B1747\
    2.111;42677 B17472.84;42731 B17472.112;43329 B17472.85;44288 B17472.125;45583 B17472.86;45597 \
    B17472.174;46156 B17472.87;46267 B17472.113;46792 B17472.150;46819 B17472.114;47117 B17472.89;\
    44610 B17472.182;46537 B17472.98;46521 B17472.148;47329 B17472.132;46904 B17472.119;47443 B174\
    72.152;47464 B17472.162;47569 B17472.101;46935 B17472.175;47465 B17472.102;47458 B17472.176;47\
    580 B17472.133;47621 B17472.121;47673 B17472.104;47680 B17472.172;47723 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15331 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-290295) 16777216, degreeTerms% "15331 1;15\
    332 -1;37933 -1;39738 -1;39706 -1;41880 -1;44244 -1;45571 -1;45581 -1;46165 -1;40245 -1;42\
    714 -1;42703 -1;43337 -1;46309 -1;46801 -1;46812 -1;47128 -1;44610 -1;46537 -1;46521 -1;47\
    329 -1;46904 -1;47443 -1;47464 -1;47569 -1;46935 -1;47465 -1;47458 -1;47580 -1;47621 -1;47\
    673 -1;47680 -1;47723 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15332 B17472.131;37933 B17472.183;39738 B17472.90;39706 B17472.136;41880 B17472.179;44244 B174\
    72.115;45571 B17472.151;45581 B17472.161;46165 B17472.93;40245 B17472.181;42714 B17472.94;4270\
    3 B17472.137;43337 B17472.166;46309 B17472.117;46801 B17472.96;46812 B17472.171;47128 B17472.9\
    7;44610 B17472.182;46537 B17472.98;46521 B17472.148;47329 B17472.132;46904 B17472.119;47443 B1\
    7472.152;47464 B17472.162;47569 B17472.101;46935 B17472.175;47465 B17472.102;47458 B17472.176;\
    47580 B17472.133;47621 B17472.121;47673 B17472.104;47680 B17472.172;47723 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15338 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1643875) 67108864, degreeTerms% "15338 1;1\
    5344 -1;27256 -1;30282 -1;34293 -1;36645 -1;34318 -1;36654 -1;42036 -1;42842 -1;39733 -1;4\
    1883 -1;42672 -1;43330 -1;45584 -1;46157 -1;46787 -1;47118 -1;39744 -1;41891 -1;45569 -1;4\
    6167 -1;42711 -1;43348 -1;46800 -1;47130 -1;46542 -1;47330 -1;47441 -1;47571 -1;47469 -1;4\
    7585 -1;47674 -1;47724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15344 B17472.131;27256 B17472.74;30282 B17472.75;34293 B17472.76;36645 B17472.77;34318 B17472.\
    78;36654 B17472.79;42036 B17472.158;42842 B17472.81;39733 B17472.82;41883 B17472.83;42672 B174\
    72.84;43330 B17472.85;45584 B17472.86;46157 B17472.87;46787 B17472.150;47118 B17472.89;39744 B\
    17472.90;41891 B17472.91;45569 B17472.151;46167 B17472.93;42711 B17472.94;43348 B17472.95;4680\
    0 B17472.155;47130 B17472.97;46542 B17472.98;47330 B17472.143;47441 B17472.152;47571 B17472.10\
    1;47469 B17472.102;47585 B17472.133;47674 B17472.104;47724 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15338 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-421535) 16777216, degreeTerms% "15338 1;15\
    343 -1;27278 -1;30282 -1;34356 -1;36645 -1;34366 -1;36654 -1;42049 -1;42842 -1;39789 -1;41\
    883 -1;42741 -1;43330 -1;45604 -1;46157 -1;46826 -1;47118 -1;39793 -1;41891 -1;45610 -1;46\
    167 -1;42753 -1;43348 -1;46834 -1;47130 -1;46572 -1;47330 -1;47477 -1;47571 -1;47491 -1;47\
    585 -1;47694 -1;47724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15343 B17472.131;27278 B17472.134;30282 B17472.75;34356 B17472.108;36645 B17472.77;34366 B1747\
    2.135;36654 B17472.79;42049 B17472.159;42842 B17472.81;39789 B17472.124;41883 B17472.83;42741 \
    B17472.112;43330 B17472.85;45604 B17472.126;46157 B17472.87;46826 B17472.160;47118 B17472.89;3\
    9793 B17472.136;41891 B17472.91;45610 B17472.161;46167 B17472.93;42753 B17472.137;43348 B17472\
    .95;46834 B17472.118;47130 B17472.97;46572 B17472.128;47330 B17472.143;47477 B17472.162;47571 \
    B17472.101;47491 B17472.130;47585 B17472.133;47694 B17472.122;47724 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17568


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15338 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1609071) 67108864, degreeTerms% "15338 1;15\
    342 -1;31097 -1;34293 -1;34356 -1;36645 -1;39856 -1;42036 -1;42049 -1;42842 -1;40202 -1;42\
    672 -1;42741 -1;43330 -1;46258 -1;46787 -1;46826 -1;47118 -1;44241 -1;45569 -1;45610 -1;46\
    167 -1;46275 -1;46800 -1;46834 -1;47130 -1;46897 -1;47441 -1;47477 -1;47571 -1;47626 -1;47\
    674 -1;47694 -1;47724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15342 B17472.131;31097 B17472.107;34293 B17472.76;34356 B17472.108;36645 B17472.77;39856 B1747\
    2.109;42036 B17472.158;42049 B17472.159;42842 B17472.81;40202 B17472.111;42672 B17472.84;4274\
    1 B17472.112;43330 B17472.85;46258 B17472.113;46787 B17472.150;46826 B17472.160;47118 B17472.8\
    9;44241 B17472.115;45569 B17472.151;45610 B17472.161;46167 B17472.93;46275 B17472.117;46800 B1\
    7472.155;46834 B17472.118;47130 B17472.97;46897 B17472.119;47441 B17472.152;47477 B17472.162;4\
    7571 B17472.101;47626 B17472.121;47674 B17472.104;47694 B17472.122;47724 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15338 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-786673) 33554432, degreeTerms% "15338 1;15341 -\
    1;31112 -1;34318 -1;34366 -1;36654 -1;39856 -1;42036 -1;42049 -1;42842 -1;44257 -1;45584 -1;45\
    604 -1;46157 -1;46258 -1;46787 -1;46826 -1;47118 -1;40221 -1;42711 -1;42753 -1;43348 -1;46275 \
    -1;46800 -1;46834 -1;47130 -1;46917 -1;47469 -1;47491 -1;47585 -1;47626 -1;47674 -1;47694 -1;4\
    7724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15341 B17472.131;31112 B17472.138;34318 B17472.78;34366 B17472.135;36654 B17472.79;39856 B1747\
    2.109;42036 B17472.158;42049 B17472.159;42842 B17472.81;44257 B17472.125;45584 B17472.86;4560\
    4 B17472.126;46157 B17472.87;46258 B17472.113;46787 B17472.150;46826 B17472.160;47118 B17472.8\
    9;40221 B17472.139;42711 B17472.94;42753 B17472.137;43348 B17472.95;46275 B17472.117;46800 B17\
    472.155;46834 B17472.118;47130 B17472.97;46917 B17472.129;47469 B17472.102;47491 B17472.130;47\
    585 B17472.133;47626 B17472.121;47674 B17472.104;47694 B17472.122;47724 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15338 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1741759) 67108864, degreeTerms% "15338 1;15\
    340 -1;37964 -1;39733 -1;39789 -1;41883 -1;40202 -1;42672 -1;42741 -1;43330 -1;44257 -1;45\
    584 -1;45604 -1;46157 -1;46258 -1;46787 -1;46826 -1;47118 -1;44633 -1;46542 -1;46572 -1;47\
    330 -1;46897 -1;47441 -1;47477 -1;47571 -1;46917 -1;47469 -1;47491 -1;47585 -1;47626 -1;47\
    674 -1;47694 -1;47724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15340 B17472.131;37964 B17472.123;39733 B17472.82;39789 B17472.124;41883 B17472.83;40202 B1747\
    2.111;42672 B17472.84;42741 B17472.112;43330 B17472.85;44257 B17472.125;45584 B17472.86;45604 \
    B17472.126;46157 B17472.87;46258 B17472.113;46787 B17472.150;46826 B17472.160;47118 B17472.89;\
    44633 B17472.127;46542 B17472.98;46572 B17472.128;47330 B17472.143;46897 B17472.119;47441 B174\
    72.152;47477 B17472.162;47571 B17472.101;46917 B17472.129;47469 B17472.102;47491 B17472.130;47\
    585 B17472.133;47626 B17472.121;47674 B17472.104;47694 B17472.122;47724 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15338 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-564571) 33554432, degreeTerms% "15338 1;15339 -\
    1;37970 -1;39744 -1;39793 -1;41891 -1;44241 -1;45569 -1;45610 -1;46167 -1;40221 -1;42711 -1;42\
    753 -1;43348 -1;46275 -1;46800 -1;46834 -1;47130 -1;44633 -1;46542 -1;46572 -1;47330 -1;46897 \
    -1;47441 -1;47477 -1;47571 -1;46917 -1;47469 -1;47491 -1;47585 -1;47626 -1;47674 -1;47694 -1;4\
    7724 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15339 B17472.131;37970 B17472.140;39744 B17472.90;39793 B17472.136;41891 B17472.91;44241 B1747\
    2.115;45569 B17472.151;45610 B17472.161;46167 B17472.93;40221 B17472.139;42711 B17472.94;4275\
    3 B17472.137;43348 B17472.95;46275 B17472.117;46800 B17472.155;46834 B17472.118;47130 B17472.9\
    7;44633 B17472.127;46542 B17472.98;46572 B17472.128;47330 B17472.143;46897 B17472.119;47441 B1\
    7472.152;47477 B17472.162;47571 B17472.101;46917 B17472.129;47469 B17472.102;47491 B17472.130;\
    47585 B17472.133;47626 B17472.121;47674 B17472.104;47694 B17472.122;47724 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15345 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-894929) 67108864, degreeTerms% "15345 1;15351 -\
    1;27257 -1;30283 -1;34294 -1;36646 -1;34324 -1;36656 -1;42037 -1;42844 -1;39734 -1;41884 -1;42\
    674 -1;43331 -1;45585 -1;46158 -1;46789 -1;47119 -1;39739 -1;41891 -1;45567 -1;46169 -1;42717 \
    -1;43351 -1;46803 -1;47134 -1;46538 -1;47330 -1;47440 -1;47572 -1;47473 -1;47587 -1;47675 -1;4\
    7725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15351 B17472.131;27257 B17472.74;30283 B17472.75;34294 B17472.76;36646 B17472.77;34324 B17472.\
    78;36656 B17472.79;42037 B17472.158;42844 B17472.81;39734 B17472.82;41884 B17472.83;42674 B174\
    72.84;43331 B17472.85;45585 B17472.86;46158 B17472.87;46789 B17472.150;47119 B17472.89;39739 B\
    17472.90;41891 B17472.142;45567 B17472.151;46169 B17472.93;42717 B17472.94;43351 B17472.95;468\
    03 B17472.155;47134 B17472.97;46538 B17472.98;47330 B17472.132;47440 B17472.152;47572 B17472.1\
    01;47473 B17472.102;47587 B17472.133;47675 B17472.104;47725 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15345 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-20807) 1048576, degreeTerms% "15345 1;1535\
    0 -1;27279 -1;30283 -1;34357 -1;36646 -1;34384 -1;36656 -1;42051 -1;42844 -1;39790 -1;4188\
    4 -1;42743 -1;43331 -1;45605 -1;46158 -1;46828 -1;47119 -1;39776 -1;41891 -1;45601 -1;4616\
    9 -1;42777 -1;43351 -1;46838 -1;47134 -1;46563 -1;47330 -1;47476 -1;47572 -1;47495 -1;4758\
    7 -1;47695 -1;47725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15350 B17472.131;27279 B17472.134;30283 B17472.75;34357 B17472.108;36646 B17472.77;34384 B1747\
    2.135;36656 B17472.79;42051 B17472.159;42844 B17472.81;39790 B17472.124;41884 B17472.83;42743 \
    B17472.112;43331 B17472.85;45605 B17472.126;46158 B17472.87;46828 B17472.160;47119 B17472.89;3\
    9776 B17472.136;41891 B17472.142;45601 B17472.161;46169 B17472.93;42777 B17472.137;43351 B1747\
    2.95;46838 B17472.118;47134 B17472.97;46563 B17472.148;47330 B17472.132;47476 B17472.162;4757\
    2 B17472.101;47495 B17472.130;47587 B17472.133;47695 B17472.122;47725 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15345 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-415185) 33554432, degreeTerms% "15345 1;15349 -\
    1;31098 -1;34294 -1;34357 -1;36646 -1;39863 -1;42037 -1;42051 -1;42844 -1;40203 -1;42674 -1;42\
    743 -1;43331 -1;46260 -1;46789 -1;46828 -1;47119 -1;44230 -1;45567 -1;45601 -1;46169 -1;46311 \
    -1;46803 -1;46838 -1;47134 -1;46885 -1;47440 -1;47476 -1;47572 -1;47627 -1;47675 -1;47695 -1;4\
    7725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15349 B17472.131;31098 B17472.107;34294 B17472.76;34357 B17472.108;36646 B17472.77;39863 B1747\
    2.109;42037 B17472.158;42051 B17472.159;42844 B17472.81;40203 B17472.111;42674 B17472.84;4274\
    3 B17472.112;43331 B17472.85;46260 B17472.113;46789 B17472.150;46828 B17472.160;47119 B17472.8\
    9;44230 B17472.115;45567 B17472.151;45601 B17472.161;46169 B17472.93;46311 B17472.117;46803 B1\
    7472.155;46838 B17472.118;47134 B17472.97;46885 B17472.119;47440 B17472.152;47476 B17472.162;4\
    7572 B17472.101;47627 B17472.121;47675 B17472.104;47695 B17472.122;47725 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15345 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1014653) 67108864, degreeTerms% "15345 1;15\
    348 -1;31140 -1;34324 -1;34384 -1;36656 -1;39863 -1;42037 -1;42051 -1;42844 -1;44289 -1;45\
    585 -1;45605 -1;46158 -1;46260 -1;46789 -1;46828 -1;47119 -1;40250 -1;42717 -1;42777 -1;43\
    351 -1;46311 -1;46803 -1;46838 -1;47134 -1;46941 -1;47473 -1;47495 -1;47587 -1;47627 -1;47\
    675 -1;47695 -1;47725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15348 B17472.131;31140 B17472.138;34324 B17472.78;34384 B17472.135;36656 B17472.79;39863 B1747\
    2.109;42037 B17472.158;42051 B17472.159;42844 B17472.81;44289 B17472.125;45585 B17472.86;4560\
    5 B17472.126;46158 B17472.87;46260 B17472.113;46789 B17472.150;46828 B17472.160;47119 B17472.8\
    9;40250 B17472.139;42717 B17472.94;42777 B17472.137;43351 B17472.95;46311 B17472.117;46803 B17\
    472.155;46838 B17472.118;47134 B17472.97;46941 B17472.129;47473 B17472.102;47495 B17472.130;47\
    587 B17472.133;47627 B17472.121;47675 B17472.104;47695 B17472.122;47725 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15345 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-17891) 1048576, degreeTerms% "15345 1;1534\
    7 -1;37965 -1;39734 -1;39790 -1;41884 -1;40203 -1;42674 -1;42743 -1;43331 -1;44289 -1;4558\
    5 -1;45605 -1;46158 -1;46260 -1;46789 -1;46828 -1;47119 -1;44618 -1;46538 -1;46563 -1;4733\
    0 -1;46885 -1;47440 -1;47476 -1;47572 -1;46941 -1;47473 -1;47495 -1;47587 -1;47627 -1;4767\
    5 -1;47695 -1;47725 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15347 B17472.131;37965 B17472.123;39734 B17472.82;39790 B17472.124;41884 B17472.83;40203 B1747\
    2.111;42674 B17472.84;42743 B17472.112;43331 B17472.85;44289 B17472.125;45585 B17472.86;45605 \
    B17472.126;46158 B17472.87;46260 B17472.113;46789 B17472.150;46828 B17472.160;47119 B17472.89;\
    44618 B17472.147;46538 B17472.98;46563 B17472.148;47330 B17472.132;46885 B17472.119;47440 B174\
    72.152;47476 B17472.162;47572 B17472.101;46941 B17472.129;47473 B17472.102;47495 B17472.130;47\
    587 B17472.133;47627 B17472.121;47675 B17472.104;47695 B17472.122;47725 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15345 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-9759) 524288, degreeTerms% "15345 1;15346 -1;37\
    941 -1;39739 -1;39776 -1;41891 -1;44230 -1;45567 -1;45601 -1;46169 -1;40250 -1;42717 -1;42777 \
    -1;43351 -1;46311 -1;46803 -1;46838 -1;47134 -1;44618 -1;46538 -1;46563 -1;47330 -1;46885 -1;4\
    7440 -1;47476 -1;47572 -1;46941 -1;47473 -1;47495 -1;47587 -1;47627 -1;47675 -1;47695 -1;4772\
    5 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15346 B17472.131;37941 B17472.140;39739 B17472.90;39776 B17472.136;41891 B17472.142;44230 B174\
    72.115;45567 B17472.151;45601 B17472.161;46169 B17472.93;40250 B17472.139;42717 B17472.94;4277\
    7 B17472.137;43351 B17472.95;46311 B17472.117;46803 B17472.155;46838 B17472.118;47134 B17472.9\
    7;44618 B17472.147;46538 B17472.98;46563 B17472.148;47330 B17472.132;46885 B17472.119;47440 B1\
    7472.152;47476 B17472.162;47572 B17472.101;46941 B17472.129;47473 B17472.102;47495 B17472.130;\
    47587 B17472.133;47627 B17472.121;47675 B17472.104;47695 B17472.122;47725 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15352 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-130349) 4194304, degreeTerms% "15352 1;15358 -\
    1;27258 -1;30284 -1;34299 -1;36647 -1;34319 -1;36655 -1;42039 -1;42846 -1;39728 -1;41885 -1;42\
    678 -1;43332 -1;45586 -1;46159 -1;46793 -1;47121 -1;39745 -1;41892 -1;45575 -1;46168 -1;42713 \
    -1;43350 -1;46802 -1;47132 -1;46535 -1;47332 -1;47446 -1;47575 -1;47470 -1;47586 -1;47676 -1;4\
    7726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15358 B17472.131;27258 B17472.74;30284 B17472.75;34299 B17472.76;36647 B17472.77;34319 B17472.\
    78;36655 B17472.79;42039 B17472.158;42846 B17472.81;39728 B17472.82;41885 B17472.83;42678 B174\
    72.84;43332 B17472.85;45586 B17472.86;46159 B17472.87;46793 B17472.150;47121 B17472.89;39745 B\
    17472.90;41892 B17472.91;45575 B17472.151;46168 B17472.93;42713 B17472.94;43350 B17472.95;4680\
    2 B17472.155;47132 B17472.97;46535 B17472.98;47332 B17472.132;47446 B17472.152;47575 B17472.10\
    1;47470 B17472.102;47586 B17472.133;47676 B17472.104;47726 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15352 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2538131) 67108864, degreeTerms% "15352 1;1\
    5357 -1;27280 -1;30284 -1;34362 -1;36647 -1;34372 -1;36655 -1;42052 -1;42846 -1;39775 -1;4\
    1885 -1;42747 -1;43332 -1;45606 -1;46159 -1;46829 -1;47121 -1;39794 -1;41892 -1;45612 -1;4\
    6168 -1;42766 -1;43350 -1;46836 -1;47132 -1;46562 -1;47332 -1;47479 -1;47575 -1;47492 -1;4\
    7586 -1;47696 -1;47726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15357 B17472.131;27280 B17472.134;30284 B17472.75;34362 B17472.108;36647 B17472.77;34372 B1747\
    2.135;36655 B17472.79;42052 B17472.159;42846 B17472.81;39775 B17472.124;41885 B17472.83;42747 \
    B17472.112;43332 B17472.85;45606 B17472.126;46159 B17472.87;46829 B17472.160;47121 B17472.89;3\
    9794 B17472.136;41892 B17472.91;45612 B17472.116;46168 B17472.93;42766 B17472.137;43350 B17472\
    .95;46836 B17472.118;47132 B17472.97;46562 B17472.128;47332 B17472.132;47479 B17472.162;47575 \
    B17472.101;47492 B17472.130;47586 B17472.133;47696 B17472.122;47726 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15352 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-535915) 16777216, degreeTerms% "15352 1;15\
    356 -1;31107 -1;34299 -1;34362 -1;36647 -1;39867 -1;42039 -1;42052 -1;42846 -1;40207 -1;42\
    678 -1;42747 -1;43332 -1;46268 -1;46793 -1;46829 -1;47121 -1;44251 -1;45575 -1;45612 -1;46\
    168 -1;46292 -1;46802 -1;46836 -1;47132 -1;46901 -1;47446 -1;47479 -1;47575 -1;47628 -1;47\
    676 -1;47696 -1;47726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15356 B17472.131;31107 B17472.107;34299 B17472.76;34362 B17472.108;36647 B17472.77;39867 B1747\
    2.109;42039 B17472.158;42052 B17472.159;42846 B17472.81;40207 B17472.111;42678 B17472.84;4274\
    7 B17472.112;43332 B17472.85;46268 B17472.113;46793 B17472.150;46829 B17472.160;47121 B17472.8\
    9;44251 B17472.115;45575 B17472.151;45612 B17472.116;46168 B17472.93;46292 B17472.117;46802 B1\
    7472.155;46836 B17472.118;47132 B17472.97;46901 B17472.119;47446 B17472.152;47479 B17472.162;4\
    7575 B17472.101;47628 B17472.121;47676 B17472.104;47696 B17472.122;47726 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15352 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1178337) 67108864, degreeTerms% "15352 1;1\
    5355 -1;31119 -1;34319 -1;34372 -1;36655 -1;39867 -1;42039 -1;42052 -1;42846 -1;44236 -1;4\
    5586 -1;45606 -1;46159 -1;46268 -1;46793 -1;46829 -1;47121 -1;40229 -1;42713 -1;42766 -1;4\
    3350 -1;46292 -1;46802 -1;46836 -1;47132 -1;46894 -1;47470 -1;47492 -1;47586 -1;47628 -1;4\
    7676 -1;47696 -1;47726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15355 B17472.131;31119 B17472.138;34319 B17472.78;34372 B17472.135;36655 B17472.79;39867 B1747\
    2.109;42039 B17472.158;42052 B17472.159;42846 B17472.81;44236 B17472.125;45586 B17472.86;4560\
    6 B17472.126;46159 B17472.87;46268 B17472.113;46793 B17472.150;46829 B17472.160;47121 B17472.8\
    9;40229 B17472.139;42713 B17472.94;42766 B17472.137;43350 B17472.95;46292 B17472.117;46802 B17\
    472.155;46836 B17472.118;47132 B17472.97;46894 B17472.129;47470 B17472.102;47492 B17472.130;47\
    586 B17472.133;47628 B17472.121;47676 B17472.104;47696 B17472.122;47726 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15352 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1926213) 67108864, degreeTerms% "15352 1;1\
    5354 -1;37940 -1;39728 -1;39775 -1;41885 -1;40207 -1;42678 -1;42747 -1;43332 -1;44236 -1;4\
    5586 -1;45606 -1;46159 -1;46268 -1;46793 -1;46829 -1;47121 -1;44617 -1;46535 -1;46562 -1;4\
    7332 -1;46901 -1;47446 -1;47479 -1;47575 -1;46894 -1;47470 -1;47492 -1;47586 -1;47628 -1;4\
    7676 -1;47696 -1;47726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15354 B17472.131;37940 B17472.123;39728 B17472.82;39775 B17472.124;41885 B17472.83;40207 B1747\
    2.111;42678 B17472.84;42747 B17472.112;43332 B17472.85;44236 B17472.125;45586 B17472.86;45606 \
    B17472.126;46159 B17472.87;46268 B17472.113;46793 B17472.150;46829 B17472.160;47121 B17472.89;\
    44617 B17472.127;46535 B17472.98;46562 B17472.128;47332 B17472.132;46901 B17472.119;47446 B174\
    72.152;47479 B17472.162;47575 B17472.101;46894 B17472.129;47470 B17472.102;47492 B17472.130;47\
    586 B17472.133;47628 B17472.121;47676 B17472.104;47696 B17472.122;47726 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15352 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1232937) 67108864, degreeTerms% "15352 1;1\
    5353 -1;37971 -1;39745 -1;39794 -1;41892 -1;44251 -1;45575 -1;45612 -1;46168 -1;40229 -1;4\
    2713 -1;42766 -1;43350 -1;46292 -1;46802 -1;46836 -1;47132 -1;44617 -1;46535 -1;46562 -1;4\
    7332 -1;46901 -1;47446 -1;47479 -1;47575 -1;46894 -1;47470 -1;47492 -1;47586 -1;47628 -1;4\
    7676 -1;47696 -1;47726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15353 B17472.131;37971 B17472.140;39745 B17472.90;39794 B17472.136;41892 B17472.91;44251 B1747\
    2.115;45575 B17472.151;45612 B17472.116;46168 B17472.93;40229 B17472.139;42713 B17472.94;4276\
    6 B17472.137;43350 B17472.95;46292 B17472.117;46802 B17472.155;46836 B17472.118;47132 B17472.9\
    7;44617 B17472.127;46535 B17472.98;46562 B17472.128;47332 B17472.132;46901 B17472.119;47446 B1\
    7472.152;47479 B17472.162;47575 B17472.101;46894 B17472.129;47470 B17472.102;47492 B17472.130;\
    47586 B17472.133;47628 B17472.121;47676 B17472.104;47696 B17472.122;47726 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17584


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15359 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1973573) 67108864, degreeTerms% "15359 1;15\
    365 -1;27259 -1;30285 -1;34325 -1;36657 -1;34336 -1;36664 -1;42041 -1;42854 -1;39696 -1;41\
    873 -1;42694 -1;43333 -1;45576 -1;46171 -1;46805 -1;47136 -1;39746 -1;41893 -1;45589 -1;46\
    182 -1;42730 -1;43353 -1;46818 -1;47144 -1;46508 -1;47324 -1;47448 -1;47576 -1;47462 -1;47\
    588 -1;47677 -1;47727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15365 B17472.131;27259 B17472.74;30285 B17472.75;34325 B17472.76;36657 B17472.77;34336 B17472.\
    78;36664 B17472.79;42041 B17472.149;42854 B17472.81;39696 B17472.82;41873 B17472.141;42694 B17\
    472.84;43333 B17472.85;45576 B17472.154;46171 B17472.87;46805 B17472.150;47136 B17472.89;3974\
    6 B17472.90;41893 B17472.142;45589 B17472.151;46182 B17472.93;42730 B17472.94;43353 B17472.95;\
    46818 B17472.96;47144 B17472.97;46508 B17472.98;47324 B17472.99;47448 B17472.152;47576 B17472.\
    101;47462 B17472.156;47588 B17472.103;47677 B17472.104;47727 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15359 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1473521) 67108864, degreeTerms% "15359 1;15\
    364 -1;27281 -1;30285 -1;34385 -1;36657 -1;34388 -1;36664 -1;42053 -1;42854 -1;39765 -1;41\
    873 -1;42770 -1;43333 -1;45613 -1;46171 -1;46840 -1;47136 -1;39795 -1;41893 -1;45619 -1;46\
    182 -1;42779 -1;43353 -1;46847 -1;47144 -1;46549 -1;47324 -1;47480 -1;47576 -1;47496 -1;47\
    588 -1;47697 -1;47727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15364 B17472.131;27281 B17472.134;30285 B17472.75;34385 B17472.108;36657 B17472.77;34388 \
      B17472.135;36664 B17472.79;42053 B17472.110;42854 B17472.81;39765 B17472.124;41873 B1747\
      2.141;42770 B17472.112;43333 B17472.85;45613 B17472.126;46171 B17472.87;46840 B17472.114\
      \x3b47136 B17472.89;39795 B17472.136;41893 B17472.142;45619 B17472.116;46182 B17472.93;4\
      2779 B17472.137;43353 B17472.95;46847 B17472.118;47144 B17472.97;46549 B17472.128;47324 \
      B17472.99;47480 B17472.120;47576 B17472.101;47496 B17472.130;47588 B17472.103;47697 B174\
      72.122;47727 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15359 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-859605) 33554432, degreeTerms% "15359 1;15363 -\
    1;31141 -1;34325 -1;34385 -1;36657 -1;39888 -1;42041 -1;42053 -1;42854 -1;40238 -1;42694 -1;42\
    770 -1;43333 -1;46314 -1;46805 -1;46840 -1;47136 -1;44290 -1;45589 -1;45619 -1;46182 -1;46321 \
    -1;46818 -1;46847 -1;47144 -1;46926 -1;47448 -1;47480 -1;47576 -1;47629 -1;47677 -1;47697 -1;4\
    7727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15363 B17472.131;31141 B17472.107;34325 B17472.76;34385 B17472.108;36657 B17472.77;39888 B1747\
    2.109;42041 B17472.149;42053 B17472.110;42854 B17472.81;40238 B17472.111;42694 B17472.84;4277\
    0 B17472.112;43333 B17472.85;46314 B17472.113;46805 B17472.150;46840 B17472.114;47136 B17472.8\
    9;44290 B17472.115;45589 B17472.151;45619 B17472.116;46182 B17472.93;46321 B17472.117;46818 B1\
    7472.96;46847 B17472.118;47144 B17472.97;46926 B17472.119;47448 B17472.152;47480 B17472.120;47\
    576 B17472.101;47629 B17472.121;47677 B17472.104;47697 B17472.122;47727 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15359 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-626529) 33554432, degreeTerms% "15359 1;15362 -\
    1;31146 -1;34336 -1;34388 -1;36664 -1;39888 -1;42041 -1;42053 -1;42854 -1;44267 -1;45576 -1;45\
    613 -1;46171 -1;46314 -1;46805 -1;46840 -1;47136 -1;40263 -1;42730 -1;42779 -1;43353 -1;46321 \
    -1;46818 -1;46847 -1;47144 -1;46947 -1;47462 -1;47496 -1;47588 -1;47629 -1;47677 -1;47697 -1;4\
    7727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15362 B17472.131;31146 B17472.138;34336 B17472.78;34388 B17472.135;36664 B17472.79;39888 B1747\
    2.109;42041 B17472.149;42053 B17472.110;42854 B17472.81;44267 B17472.125;45576 B17472.154;4561\
    3 B17472.126;46171 B17472.87;46314 B17472.113;46805 B17472.150;46840 B17472.114;47136 B17472.8\
    9;40263 B17472.139;42730 B17472.94;42779 B17472.137;43353 B17472.95;46321 B17472.117;46818 B17\
    472.96;46847 B17472.118;47144 B17472.97;46947 B17472.129;47462 B17472.156;47496 B17472.130;475\
    88 B17472.103;47629 B17472.121;47677 B17472.104;47697 B17472.122;47727 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15359 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1245365) 67108864, degreeTerms% "15359 1;15\
    361 -1;37924 -1;39696 -1;39765 -1;41873 -1;40238 -1;42694 -1;42770 -1;43333 -1;44267 -1;45\
    576 -1;45613 -1;46171 -1;46314 -1;46805 -1;46840 -1;47136 -1;44598 -1;46508 -1;46549 -1;47\
    324 -1;46926 -1;47448 -1;47480 -1;47576 -1;46947 -1;47462 -1;47496 -1;47588 -1;47629 -1;47\
    677 -1;47697 -1;47727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15361 B17472.131;37924 B17472.123;39696 B17472.82;39765 B17472.124;41873 B17472.141;40238 B174\
    72.111;42694 B17472.84;42770 B17472.112;43333 B17472.85;44267 B17472.125;45576 B17472.154;4561\
    3 B17472.126;46171 B17472.87;46314 B17472.113;46805 B17472.150;46840 B17472.114;47136 B17472.8\
    9;44598 B17472.127;46508 B17472.98;46549 B17472.128;47324 B17472.99;46926 B17472.119;47448 B17\
    472.152;47480 B17472.120;47576 B17472.101;46947 B17472.129;47462 B17472.156;47496 B17472.130;4\
    7588 B17472.103;47629 B17472.121;47677 B17472.104;47697 B17472.122;47727 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15359 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-692389) 33554432, degreeTerms% "15359 1;15360 -\
    1;37972 -1;39746 -1;39795 -1;41893 -1;44290 -1;45589 -1;45619 -1;46182 -1;40263 -1;42730 -1;42\
    779 -1;43353 -1;46321 -1;46818 -1;46847 -1;47144 -1;44598 -1;46508 -1;46549 -1;47324 -1;46926 \
    -1;47448 -1;47480 -1;47576 -1;46947 -1;47462 -1;47496 -1;47588 -1;47629 -1;47677 -1;47697 -1;4\
    7727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15360 B17472.131;37972 B17472.140;39746 B17472.90;39795 B17472.136;41893 B17472.142;4429\
      0 B17472.115;45589 B17472.151;45619 B17472.116;46182 B17472.93;40263 B17472.139;42730 B1\
      7472.94;42779 B17472.137;43353 B17472.95;46321 B17472.117;46818 B17472.96;46847 B17472.1\
      18;47144 B17472.97;44598 B17472.127;46508 B17472.98;46549 B17472.128;47324 B17472.99;469\
      26 B17472.119;47448 B17472.152;47480 B17472.120;47576 B17472.101;46947 B17472.129;47462 \
      B17472.156;47496 B17472.130;47588 B17472.103;47629 B17472.121;47677 B17472.104;47697 B17\
      472.122;47727 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15366 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1003427) 67108864, degreeTerms% "15366 1;15370 \
    -1;27260 -1;30286 -1;34326 -2;36658 -2;42042 -1;42855 -1;39700 -2;41876 -2;42697 -2;43335 -2;4\
    5578 -2;46173 -2;46807 -2;47137 -2;46509 -1;47325 -1;47450 -2;47578 -2;47678 -1;47728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15370 B17472.106;27260 B17472.74;30286 B17472.75;34326 B17472.76;36658 B17472.77;34326 B17472.\
    78;36658 B17472.79;42042 B17472.153;42855 B17472.81;39700 B17472.82;41876 B17472.141;42697 B17\
    472.84;43335 B17472.85;45578 B17472.154;46173 B17472.87;46807 B17472.150;47137 B17472.89;3970\
    0 B17472.90;41876 B17472.142;45578 B17472.151;46173 B17472.93;42697 B17472.94;43335 B17472.95;\
    46807 B17472.155;47137 B17472.97;46509 B17472.98;47325 B17472.99;47450 B17472.152;47578 B17472\
    .101;47450 B17472.156;47578 B17472.103;47678 B17472.104;47728 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15366 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-118519) 16777216, degreeTerms% "15366 1;15369 -\
    1;27282 -1;30286 -1;34386 -2;36658 -2;42054 -1;42855 -1;39770 -2;41876 -2;42772 -2;43335 -2;45\
    614 -2;46173 -2;46841 -2;47137 -2;46552 -1;47325 -1;47482 -2;47578 -2;47698 -1;47728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15369 B17472.106;27282 B17472.134;30286 B17472.75;34386 B17472.108;36658 B17472.77;34386 \
      B17472.135;36658 B17472.79;42054 B17472.110;42855 B17472.81;39770 B17472.124;41876 B1747\
      2.141;42772 B17472.112;43335 B17472.85;45614 B17472.126;46173 B17472.87;46841 B17472.114\
      \x3b47137 B17472.89;39770 B17472.136;41876 B17472.142;45614 B17472.116;46173 B17472.93;4\
      2772 B17472.137;43335 B17472.95;46841 B17472.118;47137 B17472.97;46552 B17472.128;47325 \
      B17472.99;47482 B17472.120;47578 B17472.101;47482 B17472.130;47578 B17472.103;47698 B174\
      72.122;47728 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15366 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-863977) 67108864, degreeTerms% "15366 1;15368 -\
    1;31142 -1;34326 -1;34386 -1;36658 -1;39889 -1;42042 -1;42054 -1;42855 -1;40244 -1;42697 -1;42\
    772 -1;43335 -1;46315 -2;46807 -2;46841 -2;47137 -2;44272 -1;45578 -1;45614 -1;46173 -1;46930 \
    -1;47450 -1;47482 -1;47578 -1;47630 -1;47678 -1;47698 -1;47728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15368 B17472.106;31142 B17472.107;34326 B17472.76;34386 B17472.108;36658 B17472.77;39889 B1747\
    2.109;42042 B17472.153;42054 B17472.110;42855 B17472.81;40244 B17472.111;42697 B17472.84;4277\
    2 B17472.112;43335 B17472.85;46315 B17472.113;46807 B17472.150;46841 B17472.114;47137 B17472.8\
    9;44272 B17472.115;45578 B17472.151;45614 B17472.116;46173 B17472.93;46315 B17472.117;46807 B1\
    7472.155;46841 B17472.118;47137 B17472.97;46930 B17472.119;47450 B17472.152;47482 B17472.120;4\
    7578 B17472.101;47630 B17472.121;47678 B17472.104;47698 B17472.122;47728 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15366 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-863977) 67108864, degreeTerms% "15366 1;15368 -\
    1;31142 -1;34326 -1;34386 -1;36658 -1;39889 -1;42042 -1;42054 -1;42855 -1;44272 -1;45578 -1;45\
    614 -1;46173 -1;46315 -2;46807 -2;46841 -2;47137 -2;40244 -1;42697 -1;42772 -1;43335 -1;46930 \
    -1;47450 -1;47482 -1;47578 -1;47630 -1;47678 -1;47698 -1;47728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15368 B17472.106;31142 B17472.107;34326 B17472.76;34386 B17472.108;36658 B17472.77;39889 B1747\
    2.109;42042 B17472.153;42054 B17472.110;42855 B17472.81;40244 B17472.111;42697 B17472.84;4277\
    2 B17472.112;43335 B17472.85;46315 B17472.113;46807 B17472.150;46841 B17472.114;47137 B17472.8\
    9;44272 B17472.115;45578 B17472.151;45614 B17472.116;46173 B17472.93;46315 B17472.117;46807 B1\
    7472.155;46841 B17472.118;47137 B17472.97;46930 B17472.119;47450 B17472.152;47482 B17472.120;4\
    7578 B17472.101;47630 B17472.121;47678 B17472.104;47698 B17472.122;47728 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15366 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-832381) 67108864, degreeTerms% "15366 1;15367 \
    -1;37931 -1;39700 -1;39770 -1;41876 -1;40244 -1;42697 -1;42772 -1;43335 -1;44272 -1;45578 -1;4\
    5614 -1;46173 -1;46315 -1;46807 -1;46841 -1;47137 -1;44602 -1;46509 -1;46552 -1;47325 -1;4693\
    0 -2;47450 -2;47482 -2;47578 -2;47630 -1;47678 -1;47698 -1;47728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15367 B17472.106;37931 B17472.123;39700 B17472.82;39770 B17472.124;41876 B17472.141;40244 B174\
    72.111;42697 B17472.84;42772 B17472.112;43335 B17472.85;44272 B17472.125;45578 B17472.154;4561\
    4 B17472.126;46173 B17472.87;46315 B17472.113;46807 B17472.150;46841 B17472.114;47137 B17472.8\
    9;44602 B17472.127;46509 B17472.98;46552 B17472.128;47325 B17472.99;46930 B17472.119;47450 B17\
    472.152;47482 B17472.120;47578 B17472.101;46930 B17472.129;47450 B17472.156;47482 B17472.130;4\
    7578 B17472.103;47630 B17472.121;47678 B17472.104;47698 B17472.122;47728 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15366 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-832381) 67108864, degreeTerms% "15366 1;15367 \
    -1;37931 -1;39700 -1;39770 -1;41876 -1;44272 -1;45578 -1;45614 -1;46173 -1;40244 -1;42697 -1;4\
    2772 -1;43335 -1;46315 -1;46807 -1;46841 -1;47137 -1;44602 -1;46509 -1;46552 -1;47325 -1;4693\
    0 -2;47450 -2;47482 -2;47578 -2;47630 -1;47678 -1;47698 -1;47728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15367 B17472.106;37931 B17472.123;39700 B17472.82;39770 B17472.124;41876 B17472.141;40244 B174\
    72.111;42697 B17472.84;42772 B17472.112;43335 B17472.85;44272 B17472.125;45578 B17472.154;4561\
    4 B17472.126;46173 B17472.87;46315 B17472.113;46807 B17472.150;46841 B17472.114;47137 B17472.8\
    9;44602 B17472.127;46509 B17472.98;46552 B17472.128;47325 B17472.99;46930 B17472.119;47450 B17\
    472.152;47482 B17472.120;47578 B17472.101;46930 B17472.129;47450 B17472.156;47482 B17472.130;4\
    7578 B17472.103;47630 B17472.121;47678 B17472.104;47698 B17472.122;47728 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15371 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-889439) 67108864, degreeTerms% "15371 1;15\
    376 -1;27264 -1;30288 -1;34333 -1;36659 -1;34344 -1;36666 -1;42046 -1;42856 -1;39702 -1;41\
    878 -1;42702 -1;43336 -1;45584 -1;46174 -1;46813 -1;47138 -1;39753 -1;41895 -1;45598 -1;46\
    183 -1;42737 -1;43354 -1;46822 -1;47145 -1;46514 -1;47327 -1;47456 -1;47579 -1;47469 -1;47\
    589 -1;47681 -1;47729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15376 B17472.144;27264 B17472.74;30288 B17472.75;34333 B17472.76;36659 B17472.77;34344 B17472.\
    78;36666 B17472.79;42046 B17472.149;42856 B17472.81;39702 B17472.82;41878 B17472.141;42702 B17\
    472.84;43336 B17472.85;45584 B17472.154;46174 B17472.87;46813 B17472.150;47138 B17472.89;3975\
    3 B17472.90;41895 B17472.142;45598 B17472.151;46183 B17472.93;42737 B17472.94;43354 B17472.95;\
    46822 B17472.96;47145 B17472.97;46514 B17472.98;47327 B17472.99;47456 B17472.152;47579 B17472.\
    101;47469 B17472.156;47589 B17472.103;47681 B17472.104;47729 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-889439) 67108864, degreeTerms% "15371 1;15\
    376 -1;27264 -1;30288 -1;34333 -1;36659 -1;34344 -1;36666 -1;42046 -1;42856 -1;39702 -1;41\
    878 -1;42702 -1;43336 -1;45584 -1;46174 -1;46813 -1;47138 -1;39753 -1;41895 -1;45598 -1;46\
    183 -1;42737 -1;43354 -1;46822 -1;47145 -1;46514 -1;47327 -1;47456 -1;47579 -1;47469 -1;47\
    589 -1;47681 -1;47729 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15371 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-372427) 33554432, degreeTerms% "15371 1;15375 \
    -1;31143 -1;34333 -2;36659 -1;39890 -1;42046 -2;42856 -1;40239 -1;42702 -2;43336 -1;46316 -1;4\
    6813 -2;47138 -1;44291 -1;45598 -2;46183 -1;46322 -1;46822 -2;47145 -1;46927 -1;47456 -2;4757\
    9 -1;47631 -1;47681 -2;47729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15375 B17472.131;31143 B17472.107;34333 B17472.76;34333 B17472.108;36659 B17472.77;39890 B1747\
    2.109;42046 B17472.149;42046 B17472.159;42856 B17472.81;40239 B17472.111;42702 B17472.84;4270\
    2 B17472.112;43336 B17472.85;46316 B17472.113;46813 B17472.150;46813 B17472.160;47138 B17472.8\
    9;44291 B17472.115;45598 B17472.151;45598 B17472.161;46183 B17472.93;46322 B17472.117;46822 B1\
    7472.96;46822 B17472.118;47145 B17472.97;46927 B17472.119;47456 B17472.152;47456 B17472.162;47\
    579 B17472.101;47631 B17472.121;47681 B17472.104;47681 B17472.122;47729 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15371 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1213513) 67108864, degreeTerms% "15371 1;1\
    5374 -1;31147 -1;34344 -2;36666 -1;39890 -1;42046 -2;42856 -1;44268 -1;45584 -2;46174 -1;4\
    6316 -1;46813 -2;47138 -1;40264 -1;42737 -2;43354 -1;46322 -1;46822 -2;47145 -1;46948 -1;4\
    7469 -2;47589 -1;47631 -1;47681 -2;47729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15374 B17472.131;31147 B17472.138;34344 B17472.78;34344 B17472.135;36666 B17472.79;39890 B1747\
    2.109;42046 B17472.149;42046 B17472.159;42856 B17472.81;44268 B17472.125;45584 B17472.154;4558\
    4 B17472.174;46174 B17472.87;46316 B17472.113;46813 B17472.150;46813 B17472.160;47138 B17472.8\
    9;40264 B17472.139;42737 B17472.94;42737 B17472.137;43354 B17472.95;46322 B17472.117;46822 B17\
    472.96;46822 B17472.118;47145 B17472.97;46948 B17472.129;47469 B17472.156;47469 B17472.176;475\
    89 B17472.103;47631 B17472.121;47681 B17472.104;47681 B17472.122;47729 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17584
end
end

/- ENReplay.Batches.Degree.B0275 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows17600


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15371 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1602469) 67108864, degreeTerms% "15371 1;15373 \
    -1;37925 -1;39702 -2;41878 -1;40239 -1;42702 -2;43336 -1;44268 -1;45584 -2;46174 -1;46316 -1;4\
    6813 -2;47138 -1;44599 -1;46514 -2;47327 -1;46927 -1;47456 -2;47579 -1;46948 -1;47469 -2;4758\
    9 -1;47631 -1;47681 -2;47729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15373 B17472.131;37925 B17472.123;39702 B17472.82;39702 B17472.124;41878 B17472.141;40239 B174\
    72.111;42702 B17472.84;42702 B17472.112;43336 B17472.85;44268 B17472.125;45584 B17472.154;4558\
    4 B17472.174;46174 B17472.87;46316 B17472.113;46813 B17472.150;46813 B17472.160;47138 B17472.8\
    9;44599 B17472.127;46514 B17472.98;46514 B17472.128;47327 B17472.99;46927 B17472.119;47456 B17\
    472.152;47456 B17472.162;47579 B17472.101;46948 B17472.129;47469 B17472.156;47469 B17472.176;4\
    7589 B17472.103;47631 B17472.121;47681 B17472.104;47681 B17472.122;47729 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15371 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1839345) 67108864, degreeTerms% "15371 1;15372 \
    -1;37973 -1;39753 -2;41895 -1;44291 -1;45598 -2;46183 -1;40264 -1;42737 -2;43354 -1;46322 -1;4\
    6822 -2;47145 -1;44599 -1;46514 -2;47327 -1;46927 -1;47456 -2;47579 -1;46948 -1;47469 -2;4758\
    9 -1;47631 -1;47681 -2;47729 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15372 B17472.131;37973 B17472.140;39753 B17472.90;39753 B17472.136;41895 B17472.142;4429\
      1 B17472.115;45598 B17472.151;45598 B17472.161;46183 B17472.93;40264 B17472.139;42737 B1\
      7472.94;42737 B17472.137;43354 B17472.95;46322 B17472.117;46822 B17472.96;46822 B17472.1\
      18;47145 B17472.97;44599 B17472.127;46514 B17472.98;46514 B17472.128;47327 B17472.99;469\
      27 B17472.119;47456 B17472.152;47456 B17472.162;47579 B17472.101;46948 B17472.129;47469 \
      B17472.156;47469 B17472.176;47589 B17472.103;47631 B17472.121;47681 B17472.104;47681 B17\
      472.122;47729 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15377 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-325209) 16777216, degreeTerms% "15377 1;15380 -\
    1;27265 -1;30289 -1;34334 -1;36660 -2;34343 -1;42047 -1;42857 -1;39707 -1;41881 -2;42704 -1;43\
    338 -2;45587 -1;46176 -2;46814 -1;47139 -2;39748 -1;45595 -1;42735 -1;46821 -1;46517 -1;47328 \
    -1;47457 -1;47581 -2;47468 -1;47682 -1;47730 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15380 B17472.73;27265 B17472.74;30289 B17472.75;34334 B17472.76;36660 B17472.77;34343 B17472.7\
    8;36660 B17472.163;42047 B17472.149;42857 B17472.81;39707 B17472.82;41881 B17472.141;42704 B17\
    472.84;43338 B17472.85;45587 B17472.154;46176 B17472.87;46814 B17472.150;47139 B17472.89;3974\
    8 B17472.90;41881 B17472.179;45595 B17472.151;46176 B17472.165;42735 B17472.94;43338 B17472.16\
    6;46821 B17472.96;47139 B17472.167;46517 B17472.98;47328 B17472.99;47457 B17472.152;47581 B174\
    72.101;47468 B17472.156;47581 B17472.168;47682 B17472.104;47730 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15377 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-325209) 16777216, degreeTerms% "15377 1;15380 -\
    1;27265 -1;30289 -1;34343 -1;36660 -2;34334 -1;42047 -1;42857 -1;39748 -1;41881 -2;42735 -1;43\
    338 -2;45595 -1;46176 -2;46821 -1;47139 -2;39707 -1;45587 -1;42704 -1;46814 -1;46517 -1;47328 \
    -1;47468 -1;47581 -2;47457 -1;47682 -1;47730 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15380 B17472.73;27265 B17472.74;30289 B17472.75;34334 B17472.76;36660 B17472.77;34343 B17472.7\
    8;36660 B17472.163;42047 B17472.149;42857 B17472.81;39707 B17472.82;41881 B17472.141;42704 B17\
    472.84;43338 B17472.85;45587 B17472.154;46176 B17472.87;46814 B17472.150;47139 B17472.89;3974\
    8 B17472.90;41881 B17472.179;45595 B17472.151;46176 B17472.165;42735 B17472.94;43338 B17472.16\
    6;46821 B17472.96;47139 B17472.167;46517 B17472.98;47328 B17472.99;47457 B17472.152;47581 B174\
    72.101;47468 B17472.156;47581 B17472.168;47682 B17472.104;47730 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15377 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-797435) 67108864, degreeTerms% "15377 1;15379 -\
    1;31144 -1;34334 -1;34343 -1;36660 -1;39891 -1;42047 -2;42857 -1;40246 -1;42704 -1;42735 -1;43\
    338 -1;46317 -2;46814 -2;46821 -2;47139 -2;44274 -1;45595 -1;45587 -1;46176 -1;46931 -1;47457 \
    -1;47468 -1;47581 -1;47632 -1;47682 -2;47730 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15379 B17472.73;31144 B17472.107;34334 B17472.76;34343 B17472.108;36660 B17472.77;39891 B17472\
    .109;42047 B17472.149;42047 B17472.169;42857 B17472.81;40246 B17472.111;42704 B17472.84;42735 \
    B17472.112;43338 B17472.85;46317 B17472.113;46814 B17472.150;46821 B17472.114;47139 B17472.89;\
    44274 B17472.184;45595 B17472.151;45587 B17472.161;46176 B17472.165;46317 B17472.170;46821 B17\
    472.96;46814 B17472.171;47139 B17472.167;46931 B17472.119;47457 B17472.152;47468 B17472.162;47\
    581 B17472.101;47632 B17472.121;47682 B17472.104;47682 B17472.172;47730 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15377 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-797435) 67108864, degreeTerms% "15377 1;15379 -\
    1;31144 -1;34343 -1;34334 -1;36660 -1;39891 -1;42047 -2;42857 -1;44274 -1;45587 -1;45595 -1;46\
    176 -1;46317 -2;46814 -2;46821 -2;47139 -2;40246 -1;42735 -1;42704 -1;43338 -1;46931 -1;47468 \
    -1;47457 -1;47581 -1;47632 -1;47682 -2;47730 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15379 B17472.73;31144 B17472.107;34334 B17472.76;34343 B17472.108;36660 B17472.77;39891 B17472\
    .109;42047 B17472.149;42047 B17472.169;42857 B17472.81;40246 B17472.111;42704 B17472.84;42735 \
    B17472.112;43338 B17472.85;46317 B17472.113;46814 B17472.150;46821 B17472.114;47139 B17472.89;\
    44274 B17472.184;45595 B17472.151;45587 B17472.161;46176 B17472.165;46317 B17472.170;46821 B17\
    472.96;46814 B17472.171;47139 B17472.167;46931 B17472.119;47457 B17472.152;47468 B17472.162;47\
    581 B17472.101;47632 B17472.121;47682 B17472.104;47682 B17472.172;47730 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15377 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1121991) 67108864, degreeTerms% "15377 1;15378 \
    -1;37934 -1;39707 -1;39748 -1;41881 -1;40246 -1;42704 -1;42735 -1;43338 -1;44274 -1;45587 -1;4\
    5595 -1;46176 -1;46317 -1;46814 -1;46821 -1;47139 -1;44603 -1;46517 -2;47328 -1;46931 -2;4745\
    7 -2;47468 -2;47581 -2;47632 -1;47682 -2;47730 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15378 B17472.73;37934 B17472.123;39707 B17472.82;39748 B17472.124;41881 B17472.141;40246 B1747\
    2.111;42704 B17472.84;42735 B17472.112;43338 B17472.85;44274 B17472.125;45587 B17472.154;4559\
    5 B17472.174;46176 B17472.87;46317 B17472.113;46814 B17472.150;46821 B17472.114;47139 B17472.8\
    9;44603 B17472.127;46517 B17472.98;46517 B17472.148;47328 B17472.99;46931 B17472.119;47457 B17\
    472.152;47468 B17472.162;47581 B17472.101;46931 B17472.175;47468 B17472.156;47457 B17472.176;4\
    7581 B17472.168;47632 B17472.121;47682 B17472.104;47682 B17472.172;47730 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15377 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1121991) 67108864, degreeTerms% "15377 1;15378 \
    -1;37934 -1;39748 -1;39707 -1;41881 -1;44274 -1;45595 -1;45587 -1;46176 -1;40246 -1;42735 -1;4\
    2704 -1;43338 -1;46317 -1;46821 -1;46814 -1;47139 -1;44603 -1;46517 -2;47328 -1;46931 -2;4745\
    7 -2;47468 -2;47581 -2;47632 -1;47682 -2;47730 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15378 B17472.73;37934 B17472.123;39707 B17472.82;39748 B17472.124;41881 B17472.141;40246 B1747\
    2.111;42704 B17472.84;42735 B17472.112;43338 B17472.85;44274 B17472.125;45587 B17472.154;4559\
    5 B17472.174;46176 B17472.87;46317 B17472.113;46814 B17472.150;46821 B17472.114;47139 B17472.8\
    9;44603 B17472.127;46517 B17472.98;46517 B17472.148;47328 B17472.99;46931 B17472.119;47457 B17\
    472.152;47468 B17472.162;47581 B17472.101;46931 B17472.175;47468 B17472.156;47457 B17472.176;4\
    7581 B17472.168;47632 B17472.121;47682 B17472.104;47682 B17472.172;47730 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15381 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-775317) 67108864, degreeTerms% "15381 1;15387 -\
    1;27266 -1;30291 -1;34329 -1;36661 -1;34339 -1;36668 -1;42043 -1;42858 -1;39708 -1;41885 -1;42\
    699 -1;43339 -1;45582 -1;46177 -1;46809 -1;47140 -1;39754 -1;41899 -1;45593 -1;46184 -1;42732 \
    -1;43355 -1;46820 -1;47146 -1;46522 -1;47332 -1;47455 -1;47583 -1;47467 -1;47591 -1;47683 -1;4\
    7731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15387 B17472.131;27266 B17472.74;30291 B17472.75;34329 B17472.76;36661 B17472.77;34339 B17472.\
    78;36668 B17472.79;42043 B17472.158;42858 B17472.81;39708 B17472.82;41885 B17472.141;42699 B17\
    472.84;43339 B17472.85;45582 B17472.154;46177 B17472.87;46809 B17472.150;47140 B17472.89;3975\
    4 B17472.90;41899 B17472.142;45593 B17472.151;46184 B17472.93;42732 B17472.94;43355 B17472.95;\
    46820 B17472.155;47146 B17472.97;46522 B17472.98;47332 B17472.157;47455 B17472.152;47583 B1747\
    2.101;47467 B17472.156;47591 B17472.103;47683 B17472.104;47731 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15381 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-947945) 67108864, degreeTerms% "15381 1;15386 -\
    1;27283 -1;30291 -1;34367 -1;36661 -1;34368 -1;36668 -1;42052 -1;42858 -1;39771 -1;41885 -1;42\
    752 -1;43339 -1;45615 -1;46177 -1;46835 -1;47140 -1;39796 -1;41899 -1;45617 -1;46184 -1;42754 \
    -1;43355 -1;46836 -1;47146 -1;46557 -1;47332 -1;47484 -1;47583 -1;47497 -1;47591 -1;47701 -1;4\
    7731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15386 B17472.131;27283 B17472.134;30291 B17472.75;34367 B17472.108;36661 B17472.77;34368 \
      B17472.135;36668 B17472.79;42052 B17472.185;42858 B17472.81;39771 B17472.124;41885 B1747\
      2.141;42752 B17472.112;43339 B17472.85;45615 B17472.126;46177 B17472.87;46835 B17472.160\
      \x3b47140 B17472.89;39796 B17472.136;41899 B17472.142;45617 B17472.161;46184 B17472.93;4\
      2754 B17472.137;43355 B17472.95;46836 B17472.171;47146 B17472.97;46557 B17472.128;47332 \
      B17472.157;47484 B17472.120;47583 B17472.101;47497 B17472.130;47591 B17472.103;47701 B17\
      472.122;47731 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15381 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-155447) 16777216, degreeTerms% "15381 1;15\
    385 -1;31113 -1;34329 -1;34367 -1;36661 -1;39860 -1;42043 -1;42052 -1;42858 -1;40217 -1;42\
    699 -1;42752 -1;43339 -1;46276 -1;46809 -1;46835 -1;47140 -1;44258 -1;45593 -1;45617 -1;46\
    184 -1;46277 -1;46820 -1;46836 -1;47146 -1;46911 -1;47455 -1;47484 -1;47583 -1;47637 -1;47\
    683 -1;47701 -1;47731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15385 B17472.131;31113 B17472.107;34329 B17472.76;34367 B17472.108;36661 B17472.77;39860 B1747\
    2.109;42043 B17472.158;42052 B17472.185;42858 B17472.81;40217 B17472.111;42699 B17472.84;4275\
    2 B17472.112;43339 B17472.85;46276 B17472.113;46809 B17472.150;46835 B17472.160;47140 B17472.8\
    9;44258 B17472.115;45593 B17472.151;45617 B17472.161;46184 B17472.93;46277 B17472.117;46820 B1\
    7472.155;46836 B17472.171;47146 B17472.97;46911 B17472.119;47455 B17472.152;47484 B17472.120;4\
    7583 B17472.101;47637 B17472.121;47683 B17472.104;47701 B17472.122;47731 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15381 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-84053) 8388608, degreeTerms% "15381 1;1538\
    4 -1;31114 -1;34339 -1;34368 -1;36668 -1;39860 -1;42043 -1;42052 -1;42858 -1;44254 -1;4558\
    2 -1;45615 -1;46177 -1;46276 -1;46809 -1;46835 -1;47140 -1;40222 -1;42732 -1;42754 -1;4335\
    5 -1;46277 -1;46820 -1;46836 -1;47146 -1;46914 -1;47467 -1;47497 -1;47591 -1;47637 -1;4768\
    3 -1;47701 -1;47731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15384 B17472.131;31114 B17472.138;34339 B17472.78;34368 B17472.135;36668 B17472.79;39860 B1747\
    2.109;42043 B17472.158;42052 B17472.185;42858 B17472.81;44254 B17472.125;45582 B17472.154;4561\
    5 B17472.126;46177 B17472.87;46276 B17472.113;46809 B17472.150;46835 B17472.160;47140 B17472.8\
    9;40222 B17472.139;42732 B17472.94;42754 B17472.137;43355 B17472.95;46277 B17472.117;46820 B17\
    472.155;46836 B17472.171;47146 B17472.97;46914 B17472.129;47467 B17472.156;47497 B17472.130;47\
    591 B17472.103;47637 B17472.121;47683 B17472.104;47701 B17472.122;47731 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15381 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-213787) 33554432, degreeTerms% "15381 1;15\
    383 -1;37935 -1;39708 -1;39771 -1;41885 -1;40217 -1;42699 -1;42752 -1;43339 -1;44254 -1;45\
    582 -1;45615 -1;46177 -1;46276 -1;46809 -1;46835 -1;47140 -1;44611 -1;46522 -1;46557 -1;47\
    332 -1;46911 -1;47455 -1;47484 -1;47583 -1;46914 -1;47467 -1;47497 -1;47591 -1;47637 -1;47\
    683 -1;47701 -1;47731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15383 B17472.131;37935 B17472.123;39708 B17472.82;39771 B17472.124;41885 B17472.141;40217 B174\
    72.111;42699 B17472.84;42752 B17472.112;43339 B17472.85;44254 B17472.125;45582 B17472.154;4561\
    5 B17472.126;46177 B17472.87;46276 B17472.113;46809 B17472.150;46835 B17472.160;47140 B17472.8\
    9;44611 B17472.127;46522 B17472.98;46557 B17472.128;47332 B17472.157;46911 B17472.119;47455 B1\
    7472.152;47484 B17472.120;47583 B17472.101;46914 B17472.129;47467 B17472.156;47497 B17472.130;\
    47591 B17472.103;47637 B17472.121;47683 B17472.104;47701 B17472.122;47731 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15381 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1230643) 67108864, degreeTerms% "15381 1;1\
    5382 -1;37974 -1;39754 -1;39796 -1;41899 -1;44258 -1;45593 -1;45617 -1;46184 -1;40222 -1;4\
    2732 -1;42754 -1;43355 -1;46277 -1;46820 -1;46836 -1;47146 -1;44611 -1;46522 -1;46557 -1;4\
    7332 -1;46911 -1;47455 -1;47484 -1;47583 -1;46914 -1;47467 -1;47497 -1;47591 -1;47637 -1;4\
    7683 -1;47701 -1;47731 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15382 B17472.131;37974 B17472.140;39754 B17472.90;39796 B17472.136;41899 B17472.142;44258 B174\
    72.115;45593 B17472.151;45617 B17472.161;46184 B17472.93;40222 B17472.139;42732 B17472.94;4275\
    4 B17472.137;43355 B17472.95;46277 B17472.117;46820 B17472.155;46836 B17472.171;47146 B17472.9\
    7;44611 B17472.127;46522 B17472.98;46557 B17472.128;47332 B17472.157;46911 B17472.119;47455 B1\
    7472.152;47484 B17472.120;47583 B17472.101;46914 B17472.129;47467 B17472.156;47497 B17472.130;\
    47591 B17472.103;47637 B17472.121;47683 B17472.104;47701 B17472.122;47731 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15388 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-784721) 67108864, degreeTerms% "15388 1;15\
    394 -1;27267 -1;30292 -1;34330 -1;36662 -1;34345 -1;36671 -1;42044 -1;42860 -1;39709 -1;41\
    886 -1;42701 -1;43340 -1;45588 -1;46178 -1;46811 -1;47141 -1;39749 -1;41897 -1;45591 -1;46\
    186 -1;42738 -1;43357 -1;46823 -1;47149 -1;46518 -1;47331 -1;47454 -1;47584 -1;47472 -1;47\
    593 -1;47684 -1;47732 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15394 B17472.131;27267 B17472.74;30292 B17472.75;34330 B17472.76;36662 B17472.77;34345 B17472.\
    78;36671 B17472.79;42044 B17472.158;42860 B17472.81;39709 B17472.82;41886 B17472.141;42701 B17\
    472.84;43340 B17472.85;45588 B17472.154;46178 B17472.87;46811 B17472.150;47141 B17472.89;3974\
    9 B17472.90;41897 B17472.142;45591 B17472.151;46186 B17472.93;42738 B17472.94;43357 B17472.95;\
    46823 B17472.155;47149 B17472.97;46518 B17472.98;47331 B17472.99;47454 B17472.152;47584 B17472\
    .101;47472 B17472.156;47593 B17472.103;47684 B17472.104;47732 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15388 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-614203) 33554432, degreeTerms% "15388 1;15\
    393 -1;27284 -1;30292 -1;34373 -1;36662 -1;34389 -1;36671 -1;42056 -1;42860 -1;39772 -1;41\
    886 -1;42765 -1;43340 -1;45616 -1;46178 -1;46843 -1;47141 -1;39777 -1;41897 -1;45607 -1;46\
    186 -1;42780 -1;43357 -1;46850 -1;47149 -1;46553 -1;47331 -1;47485 -1;47584 -1;47500 -1;47\
    593 -1;47702 -1;47732 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15393 B17472.131;27284 B17472.134;30292 B17472.75;34373 B17472.108;36662 B17472.77;34389 \
      B17472.135;36671 B17472.79;42056 B17472.110;42860 B17472.81;39772 B17472.124;41886 B1747\
      2.141;42765 B17472.112;43340 B17472.85;45616 B17472.126;46178 B17472.87;46843 B17472.114\
      \x3b47141 B17472.89;39777 B17472.136;41897 B17472.142;45607 B17472.161;46186 B17472.93;4\
      2780 B17472.137;43357 B17472.95;46850 B17472.118;47149 B17472.97;46553 B17472.128;47331 \
      B17472.99;47485 B17472.120;47584 B17472.101;47500 B17472.130;47593 B17472.103;47702 B174\
      72.122;47732 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17616


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15388 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-385145) 33554432, degreeTerms% "15388 1;15392 -\
    1;31120 -1;34330 -1;34373 -1;36662 -1;39879 -1;42044 -1;42056 -1;42860 -1;40225 -1;42701 -1;42\
    765 -1;43340 -1;46293 -1;46811 -1;46843 -1;47141 -1;44237 -1;45591 -1;45607 -1;46186 -1;46323 \
    -1;46823 -1;46850 -1;47149 -1;46888 -1;47454 -1;47485 -1;47584 -1;47638 -1;47684 -1;47702 -1;4\
    7732 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15392 B17472.131;31120 B17472.107;34330 B17472.76;34373 B17472.108;36662 B17472.77;39879 B1747\
    2.109;42044 B17472.158;42056 B17472.110;42860 B17472.81;40225 B17472.111;42701 B17472.84;4276\
    5 B17472.112;43340 B17472.85;46293 B17472.113;46811 B17472.150;46843 B17472.114;47141 B17472.8\
    9;44237 B17472.115;45591 B17472.151;45607 B17472.161;46186 B17472.93;46323 B17472.117;46823 B1\
    7472.155;46850 B17472.118;47149 B17472.97;46888 B17472.119;47454 B17472.152;47485 B17472.120;4\
    7584 B17472.101;47638 B17472.121;47684 B17472.104;47702 B17472.122;47732 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15388 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-872181) 67108864, degreeTerms% "15388 1;15391 -\
    1;31148 -1;34345 -1;34389 -1;36671 -1;39879 -1;42044 -1;42056 -1;42860 -1;44275 -1;45588 -1;45\
    616 -1;46178 -1;46293 -1;46811 -1;46843 -1;47141 -1;40251 -1;42738 -1;42780 -1;43357 -1;46323 \
    -1;46823 -1;46850 -1;47149 -1;46938 -1;47472 -1;47500 -1;47593 -1;47638 -1;47684 -1;47702 -1;4\
    7732 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15391 B17472.131;31148 B17472.138;34345 B17472.78;34389 B17472.135;36671 B17472.79;39879 B1747\
    2.109;42044 B17472.158;42056 B17472.110;42860 B17472.81;44275 B17472.125;45588 B17472.154;4561\
    6 B17472.126;46178 B17472.87;46293 B17472.113;46811 B17472.150;46843 B17472.114;47141 B17472.8\
    9;40251 B17472.139;42738 B17472.94;42780 B17472.137;43357 B17472.95;46323 B17472.117;46823 B17\
    472.155;46850 B17472.118;47149 B17472.97;46938 B17472.129;47472 B17472.156;47500 B17472.130;47\
    593 B17472.103;47638 B17472.121;47684 B17472.104;47702 B17472.122;47732 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15388 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-349159) 67108864, degreeTerms% "15388 1;15390 -\
    1;37936 -1;39709 -1;39772 -1;41886 -1;40225 -1;42701 -1;42765 -1;43340 -1;44275 -1;45588 -1;45\
    616 -1;46178 -1;46293 -1;46811 -1;46843 -1;47141 -1;44604 -1;46518 -1;46553 -1;47331 -1;46888 \
    -1;47454 -1;47485 -1;47584 -1;46938 -1;47472 -1;47500 -1;47593 -1;47638 -1;47684 -1;47702 -1;4\
    7732 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15390 B17472.131;37936 B17472.123;39709 B17472.82;39772 B17472.124;41886 B17472.141;40225 B174\
    72.111;42701 B17472.84;42765 B17472.112;43340 B17472.85;44275 B17472.125;45588 B17472.154;4561\
    6 B17472.126;46178 B17472.87;46293 B17472.113;46811 B17472.150;46843 B17472.114;47141 B17472.8\
    9;44604 B17472.127;46518 B17472.98;46553 B17472.128;47331 B17472.99;46888 B17472.119;47454 B17\
    472.152;47485 B17472.120;47584 B17472.101;46938 B17472.129;47472 B17472.156;47500 B17472.130;4\
    7593 B17472.103;47638 B17472.121;47684 B17472.104;47702 B17472.122;47732 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15388 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-32211) 4194304, degreeTerms% "15388 1;1538\
    9 -1;37942 -1;39749 -1;39777 -1;41897 -1;44237 -1;45591 -1;45607 -1;46186 -1;40251 -1;4273\
    8 -1;42780 -1;43357 -1;46323 -1;46823 -1;46850 -1;47149 -1;44604 -1;46518 -1;46553 -1;4733\
    1 -1;46888 -1;47454 -1;47485 -1;47584 -1;46938 -1;47472 -1;47500 -1;47593 -1;47638 -1;4768\
    4 -1;47702 -1;47732 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15389 B17472.131;37942 B17472.140;39749 B17472.90;39777 B17472.136;41897 B17472.142;44237 B174\
    72.115;45591 B17472.151;45607 B17472.161;46186 B17472.93;40251 B17472.139;42738 B17472.94;4278\
    0 B17472.137;43357 B17472.95;46323 B17472.117;46823 B17472.155;46850 B17472.118;47149 B17472.9\
    7;44604 B17472.127;46518 B17472.98;46553 B17472.128;47331 B17472.99;46888 B17472.119;47454 B17\
    472.152;47485 B17472.120;47584 B17472.101;46938 B17472.129;47472 B17472.156;47500 B17472.130;4\
    7593 B17472.103;47638 B17472.121;47684 B17472.104;47702 B17472.122;47732 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15395 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1622083) 67108864, degreeTerms% "15395 1;15\
    401 -1;27268 -1;30293 -1;34335 -1;36663 -1;34340 -1;36669 -1;42046 -1;42862 -1;39703 -1;41\
    883 -1;42705 -1;43341 -1;45580 -1;46179 -1;46815 -1;47143 -1;39755 -1;41900 -1;45599 -1;46\
    185 -1;42734 -1;43356 -1;46822 -1;47147 -1;46515 -1;47330 -1;47460 -1;47587 -1;47466 -1;47\
    592 -1;47685 -1;47733 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15401 B17472.131;27268 B17472.74;30293 B17472.75;34335 B17472.76;36663 B17472.77;34340 B17472.\
    78;36669 B17472.79;42046 B17472.158;42862 B17472.81;39703 B17472.82;41883 B17472.141;42705 B17\
    472.84;43341 B17472.85;45580 B17472.154;46179 B17472.87;46815 B17472.150;47143 B17472.89;3975\
    5 B17472.90;41900 B17472.142;45599 B17472.151;46185 B17472.93;42734 B17472.94;43356 B17472.95;\
    46822 B17472.155;47147 B17472.97;46515 B17472.98;47330 B17472.99;47460 B17472.152;47587 B17472\
    .101;47466 B17472.156;47592 B17472.103;47685 B17472.104;47733 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15395 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-430725) 16777216, degreeTerms% "15395 1;15400 -\
    1;27285 -1;30293 -1;34387 -1;36663 -1;34374 -1;36669 -1;42057 -1;42862 -1;39766 -1;41883 -1;42\
    773 -1;43341 -1;45604 -1;46179 -1;46845 -1;47143 -1;39797 -1;41900 -1;45620 -1;46185 -1;42767 \
    -1;43356 -1;46848 -1;47147 -1;46550 -1;47330 -1;47488 -1;47587 -1;47491 -1;47592 -1;47703 -1;4\
    7733 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15400 B17472.131;27285 B17472.134;30293 B17472.75;34387 B17472.108;36663 B17472.77;34374 \
      B17472.135;36669 B17472.79;42057 B17472.110;42862 B17472.81;39766 B17472.124;41883 B1747\
      2.141;42773 B17472.112;43341 B17472.85;45604 B17472.174;46179 B17472.87;46845 B17472.114\
      \x3b47143 B17472.89;39797 B17472.136;41900 B17472.142;45620 B17472.116;46185 B17472.93;4\
      2767 B17472.137;43356 B17472.95;46848 B17472.118;47147 B17472.97;46550 B17472.128;47330 \
      B17472.99;47488 B17472.120;47587 B17472.101;47491 B17472.176;47592 B17472.103;47703 B174\
      72.122;47733 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15395 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-309667) 16777216, degreeTerms% "15395 1;15399 -\
    1;31145 -1;34335 -1;34387 -1;36663 -1;39880 -1;42046 -1;42057 -1;42862 -1;40240 -1;42705 -1;42\
    773 -1;43341 -1;46318 -1;46815 -1;46845 -1;47143 -1;44292 -1;45599 -1;45620 -1;46185 -1;46294 \
    -1;46822 -1;46848 -1;47147 -1;46928 -1;47460 -1;47488 -1;47587 -1;47639 -1;47685 -1;47703 -1;4\
    7733 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15399 B17472.131;31145 B17472.107;34335 B17472.76;34387 B17472.108;36663 B17472.77;39880 B1747\
    2.186;42046 B17472.158;42057 B17472.110;42862 B17472.81;40240 B17472.111;42705 B17472.84;4277\
    3 B17472.112;43341 B17472.85;46318 B17472.113;46815 B17472.150;46845 B17472.114;47143 B17472.8\
    9;44292 B17472.115;45599 B17472.151;45620 B17472.116;46185 B17472.93;46294 B17472.117;46822 B1\
    7472.155;46848 B17472.118;47147 B17472.97;46928 B17472.119;47460 B17472.152;47488 B17472.120;4\
    7587 B17472.101;47639 B17472.121;47685 B17472.104;47703 B17472.122;47733 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15395 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5597) 262144, degreeTerms% "15395 1;15398 -1;31\
    121 -1;34340 -1;34374 -1;36669 -1;39880 -1;42046 -1;42057 -1;42862 -1;44233 -1;45580 -1;45604 \
    -1;46179 -1;46318 -1;46815 -1;46845 -1;47143 -1;40230 -1;42734 -1;42767 -1;43356 -1;46294 -1;4\
    6822 -1;46848 -1;47147 -1;46891 -1;47466 -1;47491 -1;47592 -1;47639 -1;47685 -1;47703 -1;4773\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15398 B17472.131;31121 B17472.138;34340 B17472.78;34374 B17472.135;36669 B17472.79;39880 B1747\
    2.186;42046 B17472.158;42057 B17472.110;42862 B17472.81;44233 B17472.125;45580 B17472.154;4560\
    4 B17472.174;46179 B17472.87;46318 B17472.113;46815 B17472.150;46845 B17472.114;47143 B17472.8\
    9;40230 B17472.139;42734 B17472.94;42767 B17472.137;43356 B17472.95;46294 B17472.117;46822 B17\
    472.155;46848 B17472.118;47147 B17472.97;46891 B17472.129;47466 B17472.156;47491 B17472.176;47\
    592 B17472.103;47639 B17472.121;47685 B17472.104;47703 B17472.122;47733 B17472.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15395 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-412929) 16777216, degreeTerms% "15395 1;15397 -\
    1;37926 -1;39703 -1;39766 -1;41883 -1;40240 -1;42705 -1;42773 -1;43341 -1;44233 -1;45580 -1;45\
    604 -1;46179 -1;46318 -1;46815 -1;46845 -1;47143 -1;44600 -1;46515 -1;46550 -1;47330 -1;46928 \
    -1;47460 -1;47488 -1;47587 -1;46891 -1;47466 -1;47491 -1;47592 -1;47639 -1;47685 -1;47703 -1;4\
    7733 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15397 B17472.131;37926 B17472.123;39703 B17472.82;39766 B17472.124;41883 B17472.141;40240 B174\
    72.111;42705 B17472.84;42773 B17472.112;43341 B17472.85;44233 B17472.125;45580 B17472.154;4560\
    4 B17472.174;46179 B17472.87;46318 B17472.113;46815 B17472.150;46845 B17472.114;47143 B17472.8\
    9;44600 B17472.127;46515 B17472.98;46550 B17472.128;47330 B17472.99;46928 B17472.119;47460 B17\
    472.152;47488 B17472.120;47587 B17472.101;46891 B17472.129;47466 B17472.156;47491 B17472.176;4\
    7592 B17472.103;47639 B17472.121;47685 B17472.104;47703 B17472.122;47733 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15395 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-693175) 33554432, degreeTerms% "15395 1;15396 -\
    1;37975 -1;39755 -1;39797 -1;41900 -1;44292 -1;45599 -1;45620 -1;46185 -1;40230 -1;42734 -1;42\
    767 -1;43356 -1;46294 -1;46822 -1;46848 -1;47147 -1;44600 -1;46515 -1;46550 -1;47330 -1;46928 \
    -1;47460 -1;47488 -1;47587 -1;46891 -1;47466 -1;47491 -1;47592 -1;47639 -1;47685 -1;47703 -1;4\
    7733 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15396 B17472.131;37975 B17472.140;39755 B17472.90;39797 B17472.136;41900 B17472.142;44292 B174\
    72.115;45599 B17472.151;45620 B17472.116;46185 B17472.93;40230 B17472.139;42734 B17472.94;4276\
    7 B17472.137;43356 B17472.95;46294 B17472.117;46822 B17472.155;46848 B17472.118;47147 B17472.9\
    7;44600 B17472.127;46515 B17472.98;46550 B17472.128;47330 B17472.99;46928 B17472.119;47460 B17\
    472.152;47488 B17472.120;47587 B17472.101;46891 B17472.129;47466 B17472.156;47491 B17472.176;4\
    7592 B17472.103;47639 B17472.121;47685 B17472.104;47703 B17472.122;47733 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15402 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-488987) 33554432, degreeTerms% "15402 1;15405 \
    -1;27286 -1;30298 -1;34363 -2;36672 -2;42048 -1;42863 -1;39798 -2;41901 -2;42749 -2;43358 -2;4\
    5613 -2;46188 -2;46831 -2;47150 -2;46573 -1;47333 -1;47496 -2;47598 -2;47704 -1;47734 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15405 B17472.73;27286 B17472.74;30298 B17472.75;34363 B17472.76;36672 B17472.77;34363 B17472.7\
    8;36672 B17472.79;42048 B17472.153;42863 B17472.81;39798 B17472.82;41901 B17472.83;42749 B1747\
    2.84;43358 B17472.85;45613 B17472.154;46188 B17472.87;46831 B17472.150;47150 B17472.89;39798 B\
    17472.90;41901 B17472.91;45613 B17472.151;46188 B17472.93;42749 B17472.94;43358 B17472.95;4683\
    1 B17472.155;47150 B17472.97;46573 B17472.98;47333 B17472.143;47496 B17472.152;47598 B17472.10\
    1;47496 B17472.156;47598 B17472.103;47704 B17472.104;47734 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-488987) 33554432, degreeTerms% "15402 1;15405 \
    -1;27286 -1;30298 -1;34363 -2;36672 -2;42048 -1;42863 -1;39798 -2;41901 -2;42749 -2;43358 -2;4\
    5613 -2;46188 -2;46831 -2;47150 -2;46573 -1;47333 -1;47496 -2;47598 -2;47704 -1;47734 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15402 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-170669) 16777216, degreeTerms% "15402 1;15404 \
    -1;31108 -1;34363 -2;36672 -1;39855 -1;42048 -2;42863 -1;40214 -1;42749 -2;43358 -1;46271 -2;4\
    6831 -4;47150 -2;44252 -1;45613 -2;46188 -1;46909 -1;47496 -2;47598 -1;47652 -1;47704 -2;4773\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15404 B17472.106;31108 B17472.107;34363 B17472.76;34363 B17472.108;36672 B17472.77;39855 B1747\
    2.109;42048 B17472.153;42048 B17472.187;42863 B17472.81;40214 B17472.111;42749 B17472.84;4274\
    9 B17472.112;43358 B17472.85;46271 B17472.113;46831 B17472.150;46831 B17472.160;47150 B17472.8\
    9;44252 B17472.115;45613 B17472.151;45613 B17472.161;46188 B17472.93;46271 B17472.117;46831 B1\
    7472.155;46831 B17472.171;47150 B17472.97;46909 B17472.119;47496 B17472.152;47496 B17472.162;4\
    7598 B17472.101;47652 B17472.121;47704 B17472.104;47704 B17472.122;47734 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15402 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-170669) 16777216, degreeTerms% "15402 1;15404 \
    -1;31108 -1;34363 -2;36672 -1;39855 -1;42048 -2;42863 -1;44252 -1;45613 -2;46188 -1;46271 -2;4\
    6831 -4;47150 -2;40214 -1;42749 -2;43358 -1;46909 -1;47496 -2;47598 -1;47652 -1;47704 -2;4773\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15404 B17472.106;31108 B17472.107;34363 B17472.76;34363 B17472.108;36672 B17472.77;39855 B1747\
    2.109;42048 B17472.153;42048 B17472.187;42863 B17472.81;40214 B17472.111;42749 B17472.84;4274\
    9 B17472.112;43358 B17472.85;46271 B17472.113;46831 B17472.150;46831 B17472.160;47150 B17472.8\
    9;44252 B17472.115;45613 B17472.151;45613 B17472.161;46188 B17472.93;46271 B17472.117;46831 B1\
    7472.155;46831 B17472.171;47150 B17472.97;46909 B17472.119;47496 B17472.152;47496 B17472.162;4\
    7598 B17472.101;47652 B17472.121;47704 B17472.104;47704 B17472.122;47734 B17472.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15402 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-213825) 16777216, degreeTerms% "15402 1;15403 \
    -1;37976 -1;39798 -2;41901 -1;40214 -1;42749 -2;43358 -1;44252 -1;45613 -2;46188 -1;46271 -1;4\
    6831 -2;47150 -1;44634 -1;46573 -2;47333 -1;46909 -2;47496 -4;47598 -2;47652 -1;47704 -2;4773\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15403 B17472.106;37976 B17472.123;39798 B17472.82;39798 B17472.124;41901 B17472.83;40214 B1747\
    2.111;42749 B17472.84;42749 B17472.112;43358 B17472.85;44252 B17472.125;45613 B17472.154;4561\
    3 B17472.174;46188 B17472.87;46271 B17472.113;46831 B17472.150;46831 B17472.160;47150 B17472.8\
    9;44634 B17472.127;46573 B17472.98;46573 B17472.128;47333 B17472.143;46909 B17472.119;47496 B1\
    7472.152;47496 B17472.162;47598 B17472.101;46909 B17472.129;47496 B17472.156;47496 B17472.176;\
    47598 B17472.103;47652 B17472.121;47704 B17472.104;47704 B17472.122;47734 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15402 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-213825) 16777216, degreeTerms% "15402 1;15403 \
    -1;37976 -1;39798 -2;41901 -1;44252 -1;45613 -2;46188 -1;40214 -1;42749 -2;43358 -1;46271 -1;4\
    6831 -2;47150 -1;44634 -1;46573 -2;47333 -1;46909 -2;47496 -4;47598 -2;47652 -1;47704 -2;4773\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15403 B17472.106;37976 B17472.123;39798 B17472.82;39798 B17472.124;41901 B17472.83;40214 B1747\
    2.111;42749 B17472.84;42749 B17472.112;43358 B17472.85;44252 B17472.125;45613 B17472.154;4561\
    3 B17472.174;46188 B17472.87;46271 B17472.113;46831 B17472.150;46831 B17472.160;47150 B17472.8\
    9;44634 B17472.127;46573 B17472.98;46573 B17472.128;47333 B17472.143;46909 B17472.119;47496 B1\
    7472.152;47496 B17472.162;47598 B17472.101;46909 B17472.129;47496 B17472.156;47496 B17472.176;\
    47598 B17472.103;47652 B17472.121;47704 B17472.104;47704 B17472.122;47734 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17632


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15406 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-345225) 33554432, degreeTerms% "15406 1;15411 -\
    1;27287 -1;30299 -1;34364 -1;36673 -1;34369 -1;36674 -1;42050 -1;42865 -1;39799 -1;41902 -1;42\
    751 -1;43360 -1;45618 -1;46189 -1;46833 -1;47152 -1;39778 -1;41903 -1;45602 -1;46190 -1;42755 \
    -1;43361 -1;46837 -1;47154 -1;46564 -1;47334 -1;47490 -1;47599 -1;47499 -1;47602 -1;47705 -1;4\
    7735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15411 B17472.144;27287 B17472.74;30299 B17472.75;34364 B17472.76;36673 B17472.77;34369 B17472.\
    78;36674 B17472.79;42050 B17472.158;42865 B17472.81;39799 B17472.82;41902 B17472.83;42751 B174\
    72.84;43360 B17472.85;45618 B17472.154;46189 B17472.87;46833 B17472.150;47152 B17472.89;39778 \
    B17472.90;41903 B17472.91;45602 B17472.151;46190 B17472.93;42755 B17472.94;43361 B17472.95;468\
    37 B17472.155;47154 B17472.97;46564 B17472.145;47334 B17472.132;47490 B17472.152;47599 B17472.\
    101;47499 B17472.156;47602 B17472.103;47705 B17472.104;47735 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-345225) 33554432, degreeTerms% "15406 1;15411 -\
    1;27287 -1;30299 -1;34364 -1;36673 -1;34369 -1;36674 -1;42050 -1;42865 -1;39799 -1;41902 -1;42\
    751 -1;43360 -1;45618 -1;46189 -1;46833 -1;47152 -1;39778 -1;41903 -1;45602 -1;46190 -1;42755 \
    -1;43361 -1;46837 -1;47154 -1;46564 -1;47334 -1;47490 -1;47599 -1;47499 -1;47602 -1;47705 -1;4\
    7735 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15406 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-580821) 67108864, degreeTerms% "15406 1;15410 -\
    1;31109 -1;34364 -2;36673 -1;39857 -1;42050 -2;42865 -1;40215 -1;42751 -2;43360 -1;46273 -1;46\
    833 -2;47152 -1;44231 -1;45602 -2;46190 -1;46278 -1;46837 -2;47154 -1;46886 -1;47490 -2;47599 \
    -1;47653 -1;47705 -2;47735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15410 B17472.131;31109 B17472.107;34364 B17472.76;34364 B17472.108;36673 B17472.77;39857 B1747\
    2.109;42050 B17472.158;42050 B17472.185;42865 B17472.81;40215 B17472.111;42751 B17472.84;4275\
    1 B17472.112;43360 B17472.85;46273 B17472.113;46833 B17472.150;46833 B17472.160;47152 B17472.8\
    9;44231 B17472.115;45602 B17472.151;45602 B17472.161;46190 B17472.93;46278 B17472.117;46837 B1\
    7472.155;46837 B17472.171;47154 B17472.97;46886 B17472.119;47490 B17472.152;47490 B17472.162;4\
    7599 B17472.101;47653 B17472.121;47705 B17472.104;47705 B17472.122;47735 B17472.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15406 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-223713) 33554432, degreeTerms% "15406 1;15409 -\
    1;31115 -1;34369 -2;36674 -1;39857 -1;42050 -2;42865 -1;44259 -1;45618 -2;46189 -1;46273 -1;46\
    833 -2;47152 -1;40218 -1;42755 -2;43361 -1;46278 -1;46837 -2;47154 -1;46912 -1;47499 -2;47602 \
    -1;47653 -1;47705 -2;47735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15409 B17472.131;31115 B17472.138;34369 B17472.78;34369 B17472.135;36674 B17472.79;39857 B1747\
    2.109;42050 B17472.158;42050 B17472.185;42865 B17472.81;44259 B17472.125;45618 B17472.154;4561\
    8 B17472.174;46189 B17472.87;46273 B17472.113;46833 B17472.150;46833 B17472.160;47152 B17472.8\
    9;40218 B17472.139;42755 B17472.94;42755 B17472.137;43361 B17472.95;46278 B17472.117;46837 B17\
    472.155;46837 B17472.171;47154 B17472.97;46912 B17472.129;47499 B17472.156;47499 B17472.176;47\
    602 B17472.103;47653 B17472.121;47705 B17472.104;47705 B17472.122;47735 B17472.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15406 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-501553) 33554432, degreeTerms% "15406 1;15408 -\
    1;37977 -1;39799 -2;41902 -1;40215 -1;42751 -2;43360 -1;44259 -1;45618 -2;46189 -1;46273 -1;46\
    833 -2;47152 -1;44619 -1;46564 -2;47334 -1;46886 -1;47490 -2;47599 -1;46912 -1;47499 -2;47602 \
    -1;47653 -1;47705 -2;47735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15408 B17472.131;37977 B17472.123;39799 B17472.82;39799 B17472.124;41902 B17472.83;40215 \
      B17472.111;42751 B17472.84;42751 B17472.112;43360 B17472.85;44259 B17472.125;45618 B1747\
      2.154;45618 B17472.174;46189 B17472.87;46273 B17472.113;46833 B17472.150;46833 B17472.16\
      0;47152 B17472.89;44619 B17472.147;46564 B17472.145;46564 B17472.148;47334 B17472.132;46\
      886 B17472.119;47490 B17472.152;47490 B17472.162;47599 B17472.101;46912 B17472.129;4749\
      9 B17472.156;47499 B17472.176;47602 B17472.103;47653 B17472.121;47705 B17472.104;47705 B\
      17472.122;47735 B17472.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15406 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-758009) 67108864, degreeTerms% "15406 1;15407 -\
    1;37943 -1;39778 -2;41903 -1;44231 -1;45602 -2;46190 -1;40218 -1;42755 -2;43361 -1;46278 -1;46\
    837 -2;47154 -1;44619 -1;46564 -2;47334 -1;46886 -1;47490 -2;47599 -1;46912 -1;47499 -2;47602 \
    -1;47653 -1;47705 -2;47735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15407 B17472.131;37943 B17472.140;39778 B17472.90;39778 B17472.136;41903 B17472.91;44231 \
      B17472.115;45602 B17472.151;45602 B17472.161;46190 B17472.93;40218 B17472.139;42755 B174\
      72.94;42755 B17472.137;43361 B17472.95;46278 B17472.117;46837 B17472.155;46837 B17472.17\
      1;47154 B17472.97;44619 B17472.147;46564 B17472.145;46564 B17472.148;47334 B17472.132;46\
      886 B17472.119;47490 B17472.152;47490 B17472.162;47599 B17472.101;46912 B17472.129;4749\
      9 B17472.156;47499 B17472.176;47602 B17472.103;47653 B17472.121;47705 B17472.104;47705 B\
      17472.122;47735 B17472.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15412 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-668189) 33554432, degreeTerms% "15412 1;15417 -\
    1;27288 -1;30300 -1;34370 -1;36675 -1;34390 -1;36678 -1;42053 -1;42870 -1;39800 -1;41905 -1;42\
    764 -1;43363 -1;45623 -1;46192 -1;46847 -1;47156 -1;39773 -1;41901 -1;45600 -1;46195 -1;42782 \
    -1;43365 -1;46852 -1;47161 -1;46558 -1;47333 -1;47489 -1;47603 -1;47503 -1;47606 -1;47706 -1;4\
    7736 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15417 B17472.144;27288 B17472.74;30300 B17472.75;34370 B17472.76;36675 B17472.77;34390 B17472.\
    78;36678 B17472.79;42053 B17472.158;42870 B17472.81;39800 B17472.82;41905 B17472.83;42764 B174\
    72.84;43363 B17472.85;45623 B17472.86;46192 B17472.87;46847 B17472.150;47156 B17472.89;39773 B\
    17472.90;41901 B17472.142;45600 B17472.151;46195 B17472.93;42782 B17472.94;43365 B17472.95;468\
    52 B17472.155;47161 B17472.97;46558 B17472.145;47333 B17472.146;47489 B17472.152;47603 B17472.\
    101;47503 B17472.156;47606 B17472.103;47706 B17472.104;47736 B17472.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-668189) 33554432, degreeTerms% "15412 1;15417 -\
    1;27288 -1;30300 -1;34370 -1;36675 -1;34390 -1;36678 -1;42053 -1;42870 -1;39800 -1;41905 -1;42\
    764 -1;43363 -1;45623 -1;46192 -1;46847 -1;47156 -1;39773 -1;41901 -1;45600 -1;46195 -1;42782 \
    -1;43365 -1;46852 -1;47161 -1;46558 -1;47333 -1;47489 -1;47603 -1;47503 -1;47606 -1;47706 -1;4\
    7736 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15412 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-256779) 16777216, degreeTerms% "15412 1;15416 -\
    1;31116 -1;34370 -2;36675 -1;39874 -1;42053 -2;42870 -1;40223 -1;42764 -2;43363 -1;46290 -1;46\
    847 -2;47156 -1;44229 -1;45600 -2;46195 -1;46326 -1;46852 -2;47161 -1;46884 -1;47489 -2;47603 \
    -1;47654 -1;47706 -2;47736 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15416 B17472.131;31116 B17472.107;34370 B17472.76;34370 B17472.108;36675 B17472.77;39874 B1747\
    2.109;42053 B17472.158;42053 B17472.185;42870 B17472.81;40223 B17472.111;42764 B17472.84;4276\
    4 B17472.112;43363 B17472.85;46290 B17472.113;46847 B17472.150;46847 B17472.160;47156 B17472.8\
    9;44229 B17472.115;45600 B17472.151;45600 B17472.161;46195 B17472.93;46326 B17472.117;46852 B1\
    7472.155;46852 B17472.171;47161 B17472.97;46884 B17472.119;47489 B17472.152;47489 B17472.162;4\
    7603 B17472.101;47654 B17472.121;47706 B17472.104;47706 B17472.122;47736 B17472.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15412 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-224329) 16777216, degreeTerms% "15412 1;15415 -\
    1;31149 -1;34390 -2;36678 -1;39874 -1;42053 -2;42870 -1;44293 -1;45623 -2;46192 -1;46290 -1;46\
    847 -2;47156 -1;40247 -1;42782 -2;43365 -1;46326 -1;46852 -2;47161 -1;46936 -1;47503 -2;47606 \
    -1;47654 -1;47706 -2;47736 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15415 B17472.131;31149 B17472.138;34390 B17472.78;34390 B17472.135;36678 B17472.79;39874 B1747\
    2.109;42053 B17472.158;42053 B17472.185;42870 B17472.81;44293 B17472.125;45623 B17472.86;4562\
    3 B17472.126;46192 B17472.87;46290 B17472.113;46847 B17472.150;46847 B17472.160;47156 B17472.8\
    9;40247 B17472.139;42782 B17472.94;42782 B17472.137;43365 B17472.95;46326 B17472.117;46852 B17\
    472.155;46852 B17472.171;47161 B17472.97;46936 B17472.129;47503 B17472.156;47503 B17472.176;47\
    606 B17472.103;47654 B17472.121;47706 B17472.104;47706 B17472.122;47736 B17472.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15412 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-282681) 16777216, degreeTerms% "15412 1;15414 \
    -1;37978 -1;39800 -2;41905 -1;40223 -1;42764 -2;43363 -1;44293 -1;45623 -2;46192 -1;46290 -1;4\
    6847 -2;47156 -1;44612 -1;46558 -2;47333 -1;46884 -1;47489 -2;47603 -1;46936 -1;47503 -2;4760\
    6 -1;47654 -1;47706 -2;47736 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15414 B17472.131;37978 B17472.123;39800 B17472.82;39800 B17472.124;41905 B17472.83;40223 B1747\
    2.111;42764 B17472.84;42764 B17472.112;43363 B17472.85;44293 B17472.125;45623 B17472.86;45623 \
    B17472.126;46192 B17472.87;46290 B17472.113;46847 B17472.150;46847 B17472.160;47156 B17472.89;\
    44612 B17472.147;46558 B17472.145;46558 B17472.148;47333 B17472.146;46884 B17472.119;47489 B17\
    472.152;47489 B17472.162;47603 B17472.101;46936 B17472.129;47503 B17472.156;47503 B17472.176;4\
    7606 B17472.103;47654 B17472.121;47706 B17472.104;47706 B17472.122;47736 B17472.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15412 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-86173) 4194304, degreeTerms% "15412 1;1541\
    3 -1;37937 -1;39773 -2;41901 -1;44229 -1;45600 -2;46195 -1;40247 -1;42782 -2;43365 -1;4632\
    6 -1;46852 -2;47161 -1;44612 -1;46558 -2;47333 -1;46884 -1;47489 -2;47603 -1;46936 -1;4750\
    3 -2;47606 -1;47654 -1;47706 -2;47736 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15413 B17472.131;37937 B17472.140;39773 B17472.90;39773 B17472.136;41901 B17472.142;4422\
      9 B17472.115;45600 B17472.151;45600 B17472.161;46195 B17472.93;40247 B17472.139;42782 B1\
      7472.94;42782 B17472.137;43365 B17472.95;46326 B17472.117;46852 B17472.155;46852 B17472.\
      171;47161 B17472.97;44612 B17472.147;46558 B17472.145;46558 B17472.148;47333 B17472.146;\
      46884 B17472.119;47489 B17472.152;47489 B17472.162;47603 B17472.101;46936 B17472.129;475\
      03 B17472.156;47503 B17472.176;47606 B17472.103;47654 B17472.121;47706 B17472.104;47706 \
      B17472.122;47736 B17472.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15418 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-31831) 2097152, degreeTerms% "15418 1;1542\
    1 -1;27289 -1;30301 -1;34375 -2;36677 -2;42055 -1;42871 -1;39779 -2;41904 -2;42768 -2;4336\
    4 -2;45608 -2;46193 -2;46849 -2;47158 -2;46560 -1;47335 -1;47494 -2;47605 -2;47707 -1;4773\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15421 B17472.73;27289 B17472.74;30301 B17472.75;34375 B17472.76;36677 B17472.77;34375 B17472.7\
    8;36677 B17472.79;42055 B17472.153;42871 B17472.81;39779 B17472.82;41904 B17472.141;42768 B174\
    72.84;43364 B17472.85;45608 B17472.154;46193 B17472.87;46849 B17472.150;47158 B17472.89;39779 \
    B17472.90;41904 B17472.142;45608 B17472.151;46193 B17472.93;42768 B17472.94;43364 B17472.95;46\
    849 B17472.155;47158 B17472.97;46560 B17472.98;47335 B17472.99;47494 B17472.152;47605 B17472.1\
    01;47494 B17472.156;47605 B17472.103;47707 B17472.104;47737 B17472.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-31831) 2097152, degreeTerms% "15418 1;1542\
    1 -1;27289 -1;30301 -1;34375 -2;36677 -2;42055 -1;42871 -1;39779 -2;41904 -2;42768 -2;4336\
    4 -2;45608 -2;46193 -2;46849 -2;47158 -2;46560 -1;47335 -1;47494 -2;47605 -2;47707 -1;4773\
    7 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15418 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-51557) 8388608, degreeTerms% "15418 1;1542\
    0 -1;31122 -1;34375 -2;36677 -1;39876 -1;42055 -2;42871 -1;40226 -1;42768 -2;43364 -1;4629\
    5 -2;46849 -4;47158 -2;44238 -1;45608 -2;46193 -1;46889 -1;47494 -2;47605 -1;47655 -1;4770\
    7 -2;47737 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15420 B17472.106;31122 B17472.107;34375 B17472.76;34375 B17472.108;36677 B17472.77;39876 B1747\
    2.109;42055 B17472.153;42055 B17472.187;42871 B17472.81;40226 B17472.111;42768 B17472.84;4276\
    8 B17472.112;43364 B17472.85;46295 B17472.113;46849 B17472.150;46849 B17472.160;47158 B17472.8\
    9;44238 B17472.115;45608 B17472.151;45608 B17472.161;46193 B17472.93;46295 B17472.117;46849 B1\
    7472.155;46849 B17472.171;47158 B17472.97;46889 B17472.119;47494 B17472.152;47494 B17472.162;4\
    7605 B17472.101;47655 B17472.121;47707 B17472.104;47707 B17472.122;47737 B17472.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15418 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-51557) 8388608, degreeTerms% "15418 1;1542\
    0 -1;31122 -1;34375 -2;36677 -1;39876 -1;42055 -2;42871 -1;44238 -1;45608 -2;46193 -1;4629\
    5 -2;46849 -4;47158 -2;40226 -1;42768 -2;43364 -1;46889 -1;47494 -2;47605 -1;47655 -1;4770\
    7 -2;47737 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15420 B17472.106;31122 B17472.107;34375 B17472.76;34375 B17472.108;36677 B17472.77;39876 B1747\
    2.109;42055 B17472.153;42055 B17472.187;42871 B17472.81;40226 B17472.111;42768 B17472.84;4276\
    8 B17472.112;43364 B17472.85;46295 B17472.113;46849 B17472.150;46849 B17472.160;47158 B17472.8\
    9;44238 B17472.115;45608 B17472.151;45608 B17472.161;46193 B17472.93;46295 B17472.117;46849 B1\
    7472.155;46849 B17472.171;47158 B17472.97;46889 B17472.119;47494 B17472.152;47494 B17472.162;4\
    7605 B17472.101;47655 B17472.121;47707 B17472.104;47707 B17472.122;47737 B17472.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17648


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15418 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-443711) 67108864, degreeTerms% "15418 1;15419 -\
    1;37944 -1;39779 -2;41904 -1;40226 -1;42768 -2;43364 -1;44238 -1;45608 -2;46193 -1;46295 -1;46\
    849 -2;47158 -1;44614 -1;46560 -2;47335 -1;46889 -2;47494 -4;47605 -2;47655 -1;47707 -2;47737 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15419 B17472.106;37944 B17472.123;39779 B17472.82;39779 B17472.124;41904 B17472.141;40226 B174\
    72.111;42768 B17472.84;42768 B17472.112;43364 B17472.85;44238 B17472.125;45608 B17472.154;4560\
    8 B17472.174;46193 B17472.87;46295 B17472.113;46849 B17472.150;46849 B17472.160;47158 B17472.8\
    9;44614 B17472.127;46560 B17472.98;46560 B17472.128;47335 B17472.99;46889 B17472.119;47494 B17\
    472.152;47494 B17472.162;47605 B17472.101;46889 B17472.129;47494 B17472.156;47494 B17472.176;4\
    7605 B17472.103;47655 B17472.121;47707 B17472.104;47707 B17472.122;47737 B17472.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7167, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15418 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-443711) 67108864, degreeTerms% "15418 1;15419 -\
    1;37944 -1;39779 -2;41904 -1;44238 -1;45608 -2;46193 -1;40226 -1;42768 -2;43364 -1;46295 -1;46\
    849 -2;47158 -1;44614 -1;46560 -2;47335 -1;46889 -2;47494 -4;47605 -2;47655 -1;47707 -2;47737 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15419 B17472.106;37944 B17472.123;39779 B17472.82;39779 B17472.124;41904 B17472.141;40226 B174\
    72.111;42768 B17472.84;42768 B17472.112;43364 B17472.85;44238 B17472.125;45608 B17472.154;4560\
    8 B17472.174;46193 B17472.87;46295 B17472.113;46849 B17472.150;46849 B17472.160;47158 B17472.8\
    9;44614 B17472.127;46560 B17472.98;46560 B17472.128;47335 B17472.99;46889 B17472.119;47494 B17\
    472.152;47494 B17472.162;47605 B17472.101;46889 B17472.129;47494 B17472.156;47494 B17472.176;4\
    7605 B17472.103;47655 B17472.121;47707 B17472.104;47707 B17472.122;47737 B17472.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07167.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15422 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-86877) 4194304, degreeTerms% "15422 1;1542\
    6 -1;30659 -1;34422 -1;34460 -1;36692 -1;37653 -2;42389 -2;42574 -2;43387 -2;42444 -1;4685\
    6 -1;46884 -1;47163 -1;39986 -1;45728 -1;45895 -1;47248 -1;42655 -2;46956 -2;47389 -2;4760\
    7 -2;43434 -1;47192 -1;47654 -1;47759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15426 B17472.188;30659 B17472.189;34422 B17472.190;34460 B17472.191;36692 B17472.192;37653 B17\
    472.193;42389 B17472.194;42574 B17472.195;43387 B17472.196;37653 B17472.197;42389 B17472.198;4\
    2574 B17472.199;43387 B17472.200;42444 B17472.201;46856 B17472.202;46884 B17472.203;47163 B174\
    72.204;39986 B17472.205;45728 B17472.206;45895 B17472.207;47248 B17472.208;42655 B17472.209;46\
    956 B17472.210;47389 B17472.211;47607 B17472.212;42655 B17472.213;46956 B17472.214;47389 B1747\
    2.215;47607 B17472.216;43434 B17472.217;47192 B17472.218;47654 B17472.219;47759 B17472.220"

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
noncomputable def row3 : WeightedRow := ⟨mkRat (-86877) 4194304, degreeTerms% "15422 1;1542\
    6 -1;30659 -1;34422 -1;34460 -1;36692 -1;37653 -2;42389 -2;42574 -2;43387 -2;42444 -1;4685\
    6 -1;46884 -1;47163 -1;39986 -1;45728 -1;45895 -1;47248 -1;42655 -2;46956 -2;47389 -2;4760\
    7 -2;43434 -1;47192 -1;47654 -1;47759 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15422 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1606925) 67108864, degreeTerms% "15422 1;15425 \
    -1;31170 -1;34460 -2;36692 -1;39995 -2;42574 -4;43387 -2;45773 -1;46884 -2;47163 -1;44333 -1;4\
    5895 -2;47248 -1;45955 -2;47389 -4;47607 -2;47268 -1;47654 -2;47759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15425 B17472.221;31170 B17472.222;34460 B17472.191;34460 B17472.223;36692 B17472.192;39995 B17\
    472.224;42574 B17472.195;42574 B17472.225;43387 B17472.196;39995 B17472.226;42574 B17472.199;4\
    2574 B17472.227;43387 B17472.200;45773 B17472.228;46884 B17472.203;46884 B17472.229;47163 B174\
    72.204;44333 B17472.230;45895 B17472.207;45895 B17472.231;47248 B17472.208;45955 B17472.232;47\
    389 B17472.211;47389 B17472.233;47607 B17472.212;45955 B17472.234;47389 B17472.215;47389 B1747\
    2.235;47607 B17472.216;47268 B17472.236;47654 B17472.219;47654 B17472.237;47759 B17472.220"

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
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15422 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1227189) 67108864, degreeTerms% "15422 1;15424 \
    -1;30709 -1;37653 -2;42389 -1;39995 -1;42574 -2;43387 -1;34459 -1;42444 -2;46856 -1;45773 -1;4\
    6884 -2;47163 -1;34520 -1;42655 -2;46956 -1;45955 -1;47389 -2;47607 -1;36723 -1;43434 -2;4719\
    2 -1;47268 -1;47654 -2;47759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15424 B17472.238;30709 B17472.239;37653 B17472.193;37653 B17472.240;42389 B17472.194;39995 B17\
    472.224;42574 B17472.195;42574 B17472.225;43387 B17472.196;34459 B17472.241;42444 B17472.201;4\
    2444 B17472.242;46856 B17472.202;45773 B17472.228;46884 B17472.203;46884 B17472.229;47163 B174\
    72.204;34520 B17472.243;42655 B17472.209;42655 B17472.244;46956 B17472.210;45955 B17472.232;47\
    389 B17472.211;47389 B17472.233;47607 B17472.212;36723 B17472.245;43434 B17472.217;43434 B1747\
    2.246;47192 B17472.218;47268 B17472.236;47654 B17472.219;47654 B17472.237;47759 B17472.220"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1227189) 67108864, degreeTerms% "15422 1;15424 \
    -1;30709 -1;37653 -2;42389 -1;39995 -1;42574 -2;43387 -1;34459 -1;42444 -2;46856 -1;45773 -1;4\
    6884 -2;47163 -1;34520 -1;42655 -2;46956 -1;45955 -1;47389 -2;47607 -1;36723 -1;43434 -2;4719\
    2 -1;47268 -1;47654 -2;47759 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15422 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-410569) 16777216, degreeTerms% "15422 1;15423 -\
    1;31184 -1;39986 -2;45728 -1;44333 -1;45895 -2;47248 -1;34520 -2;42655 -4;46956 -2;45955 -2;47\
    389 -4;47607 -2;36723 -1;43434 -2;47192 -1;47268 -1;47654 -2;47759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15423 B17472.221;31184 B17472.247;39986 B17472.205;39986 B17472.248;45728 B17472.206;44333 B17\
    472.230;45895 B17472.207;45895 B17472.231;47248 B17472.208;34520 B17472.243;42655 B17472.209;4\
    2655 B17472.244;46956 B17472.210;45955 B17472.232;47389 B17472.211;47389 B17472.233;47607 B174\
    72.212;34520 B17472.249;42655 B17472.213;42655 B17472.250;46956 B17472.214;45955 B17472.234;47\
    389 B17472.215;47389 B17472.235;47607 B17472.216;36723 B17472.245;43434 B17472.217;43434 B1747\
    2.246;47192 B17472.218;47268 B17472.236;47654 B17472.219;47654 B17472.237;47759 B17472.220"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15427 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1397845) 67108864, degreeTerms% "15427 1;15\
    433 -1;30660 -1;34423 -1;34461 -1;36693 -1;37646 -1;42390 -1;42561 -1;43388 -1;37654 -1;42\
    391 -1;42575 -1;43389 -1;42408 -1;46857 -1;46885 -1;47164 -1;39979 -1;45730 -1;45896 -1;47\
    249 -1;42570 -1;46906 -1;47368 -1;47608 -1;42651 -1;46950 -1;47390 -1;47609 -1;43404 -1;47\
    178 -1;47627 -1;47760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15433 B17472.221;30660 B17472.189;34423 B17472.190;34461 B17472.191;36693 B17472.192;37646 B17\
    472.193;42390 B17472.194;42561 B17472.195;43388 B17472.196;37654 B17472.197;42391 B17472.198;4\
    2575 B17472.199;43389 B17472.200;42408 B17472.201;46857 B17472.202;46885 B17472.203;47164 B174\
    72.204;39979 B17472.205;45730 B17472.206;45896 B17472.207;47249 B17472.251;42570 B17472.209;46\
    906 B17472.210;47368 B17472.211;47608 B17472.212;42651 B17472.213;46950 B17472.214;47390 B1747\
    2.215;47609 B17472.252;43404 B17472.217;47178 B17472.218;47627 B17472.219;47760 B17472.220"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15427 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-69155) 8388608, degreeTerms% "15427 1;1543\
    2 -1;30663 -1;34423 -1;34467 -1;36693 -1;37657 -1;42390 -1;42582 -1;43388 -1;37661 -1;4239\
    1 -1;42585 -1;43389 -1;42419 -1;46857 -1;46891 -1;47164 -1;39989 -1;45730 -1;45903 -1;4724\
    9 -1;42595 -1;46906 -1;47392 -1;47608 -1;42657 -1;46950 -1;47400 -1;47609 -1;43415 -1;4717\
    8 -1;47639 -1;47760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15432 B17472.221;30663 B17472.253;34423 B17472.190;34467 B17472.223;36693 B17472.192;37657 B17\
    472.240;42390 B17472.194;42582 B17472.225;43388 B17472.196;37661 B17472.254;42391 B17472.198;4\
    2585 B17472.227;43389 B17472.200;42419 B17472.242;46857 B17472.202;46891 B17472.229;47164 B174\
    72.204;39989 B17472.248;45730 B17472.206;45903 B17472.231;47249 B17472.251;42595 B17472.244;46\
    906 B17472.210;47392 B17472.233;47608 B17472.212;42657 B17472.250;46950 B17472.214;47400 B1747\
    2.235;47609 B17472.252;43415 B17472.246;47178 B17472.218;47639 B17472.255;47760 B17472.220"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15427 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-197379) 16777216, degreeTerms% "15427 1;15\
    431 -1;31171 -1;34461 -1;34467 -1;36693 -1;39981 -1;42561 -1;42582 -1;43388 -1;39996 -1;42\
    575 -1;42585 -1;43389 -1;45756 -1;46885 -1;46891 -1;47164 -1;44334 -1;45896 -1;45903 -1;47\
    249 -1;45916 -1;47368 -1;47392 -1;47608 -1;45954 -1;47390 -1;47400 -1;47609 -1;47261 -1;47\
    627 -1;47639 -1;47760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15431 B17472.221;31171 B17472.222;34461 B17472.191;34467 B17472.223;36693 B17472.192;39981 B17\
    472.224;42561 B17472.195;42582 B17472.225;43388 B17472.196;39996 B17472.226;42575 B17472.199;4\
    2585 B17472.227;43389 B17472.200;45756 B17472.228;46885 B17472.203;46891 B17472.229;47164 B174\
    72.204;44334 B17472.230;45896 B17472.207;45903 B17472.231;47249 B17472.251;45916 B17472.232;47\
    368 B17472.211;47392 B17472.233;47608 B17472.212;45954 B17472.234;47390 B17472.215;47400 B1747\
    2.235;47609 B17472.252;47261 B17472.236;47627 B17472.219;47639 B17472.255;47760 B17472.220"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15427 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-797719) 67108864, degreeTerms% "15427 1;15\
    430 -1;30678 -1;37646 -1;37657 -1;42390 -1;39981 -1;42561 -1;42582 -1;43388 -1;34440 -1;42\
    408 -1;42419 -1;46857 -1;45756 -1;46885 -1;46891 -1;47164 -1;34481 -1;42570 -1;42595 -1;46\
    906 -1;45916 -1;47368 -1;47392 -1;47608 -1;36707 -1;43404 -1;43415 -1;47178 -1;47261 -1;47\
    627 -1;47639 -1;47760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15430 B17472.221;30678 B17472.239;37646 B17472.193;37657 B17472.240;42390 B17472.194;39981 B17\
    472.224;42561 B17472.195;42582 B17472.225;43388 B17472.196;34440 B17472.241;42408 B17472.201;4\
    2419 B17472.242;46857 B17472.202;45756 B17472.228;46885 B17472.203;46891 B17472.229;47164 B174\
    72.204;34481 B17472.243;42570 B17472.209;42595 B17472.244;46906 B17472.210;45916 B17472.232;47\
    368 B17472.211;47392 B17472.233;47608 B17472.212;36707 B17472.245;43404 B17472.217;43415 B1747\
    2.246;47178 B17472.218;47261 B17472.236;47627 B17472.219;47639 B17472.255;47760 B17472.220"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15427 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-754235) 67108864, degreeTerms% "15427 1;15\
    429 -1;30698 -1;37654 -1;37661 -1;42391 -1;39996 -1;42575 -1;42585 -1;43389 -1;34440 -1;42\
    408 -1;42419 -1;46857 -1;45756 -1;46885 -1;46891 -1;47164 -1;34517 -1;42651 -1;42657 -1;46\
    950 -1;45954 -1;47390 -1;47400 -1;47609 -1;36707 -1;43404 -1;43415 -1;47178 -1;47261 -1;47\
    627 -1;47639 -1;47760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15429 B17472.221;30698 B17472.256;37654 B17472.197;37661 B17472.254;42391 B17472.198;39996 B17\
    472.226;42575 B17472.199;42585 B17472.227;43389 B17472.200;34440 B17472.241;42408 B17472.201;4\
    2419 B17472.242;46857 B17472.202;45756 B17472.228;46885 B17472.203;46891 B17472.229;47164 B174\
    72.204;34517 B17472.249;42651 B17472.213;42657 B17472.250;46950 B17472.214;45954 B17472.234;47\
    390 B17472.215;47400 B17472.235;47609 B17472.252;36707 B17472.245;43404 B17472.217;43415 B1747\
    2.246;47178 B17472.218;47261 B17472.236;47627 B17472.219;47639 B17472.255;47760 B17472.220"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15427 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1336949) 67108864, degreeTerms% "15427 1;1\
    5428 -1;31180 -1;39979 -1;39989 -1;45730 -1;44334 -1;45896 -1;45903 -1;47249 -1;34481 -1;4\
    2570 -1;42595 -1;46906 -1;45916 -1;47368 -1;47392 -1;47608 -1;34517 -1;42651 -1;42657 -1;4\
    6950 -1;45954 -1;47390 -1;47400 -1;47609 -1;36707 -1;43404 -1;43415 -1;47178 -1;47261 -1;4\
    7627 -1;47639 -1;47760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15428 B17472.221;31180 B17472.247;39979 B17472.205;39989 B17472.248;45730 B17472.206;44334 B17\
    472.230;45896 B17472.207;45903 B17472.231;47249 B17472.251;34481 B17472.243;42570 B17472.209;4\
    2595 B17472.244;46906 B17472.210;45916 B17472.232;47368 B17472.211;47392 B17472.233;47608 B174\
    72.212;34517 B17472.249;42651 B17472.213;42657 B17472.250;46950 B17472.214;45954 B17472.234;47\
    390 B17472.215;47400 B17472.235;47609 B17472.252;36707 B17472.245;43404 B17472.217;43415 B1747\
    2.246;47178 B17472.218;47261 B17472.236;47627 B17472.219;47639 B17472.255;47760 B17472.220"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15434 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-176773) 67108864, degreeTerms% "15434 1;15439 \
    -1;30661 -1;34424 -1;34462 -1;36694 -1;37655 -2;42392 -2;42576 -2;43390 -2;42440 -1;46859 -1;4\
    6887 -1;47165 -1;39948 -1;45729 -1;45885 -1;47249 -1;42625 -2;46933 -2;47376 -2;47609 -2;4342\
    6 -1;47188 -1;47645 -1;47761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15439 B17472.221;30661 B17472.189;34424 B17472.190;34462 B17472.191;36694 B17472.192;37655 B17\
    472.193;42392 B17472.194;42576 B17472.195;43390 B17472.196;37655 B17472.197;42392 B17472.198;4\
    2576 B17472.199;43390 B17472.200;42440 B17472.201;46859 B17472.202;46887 B17472.203;47165 B174\
    72.204;39948 B17472.205;45729 B17472.206;45885 B17472.207;47249 B17472.208;42625 B17472.209;46\
    933 B17472.210;47376 B17472.211;47609 B17472.212;42625 B17472.213;46933 B17472.214;47376 B1747\
    2.215;47609 B17472.216;43426 B17472.217;47188 B17472.218;47645 B17472.219;47761 B17472.220"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15434 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-45277) 16777216, degreeTerms% "15434 1;15438 -\
    1;30664 -1;34424 -1;34468 -1;36694 -1;37662 -2;42392 -2;42586 -2;43390 -2;42446 -1;46859 -1;46\
    892 -1;47165 -1;39957 -1;45729 -1;45901 -1;47249 -1;42633 -2;46933 -2;47398 -2;47609 -2;43430 \
    -1;47188 -1;47651 -1;47761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15438 B17472.221;30664 B17472.253;34424 B17472.190;34468 B17472.223;36694 B17472.192;37662 B17\
    472.240;42392 B17472.194;42586 B17472.225;43390 B17472.196;37662 B17472.254;42392 B17472.198;4\
    2586 B17472.227;43390 B17472.200;42446 B17472.242;46859 B17472.202;46892 B17472.229;47165 B174\
    72.204;39957 B17472.248;45729 B17472.206;45901 B17472.231;47249 B17472.208;42633 B17472.244;46\
    933 B17472.210;47398 B17472.233;47609 B17472.212;42633 B17472.250;46933 B17472.214;47398 B1747\
    2.235;47609 B17472.216;43430 B17472.246;47188 B17472.218;47651 B17472.255;47761 B17472.220"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17648
end
end
