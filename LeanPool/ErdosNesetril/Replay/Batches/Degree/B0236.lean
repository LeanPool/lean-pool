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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows14400
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows15168
public import LeanPool.ErdosNesetril.Replay.Keys.P060

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0236 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15104


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12822 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-945911) 33554432, degreeTerms% "12822 1;12824 -\
    1;25681 -1;28521 -2;29095 -2;33427 -2;35217 -1;38898 -2;39498 -2;29680 -1;38383 -2;35883 -2;39\
    913 -2;44047 -1;44305 -2;44386 -2;40957 -1;45165 -2;45342 -1;42061 -1;45681 -2;45726 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12824 B14976.141;25681 B14976.133;28521 B14976.81;29095 B14976.111;33427 B14976.82;28521 B1497\
    6.126;35217 B14976.83;38898 B14976.168;39498 B14976.84;29680 B14976.134;38383 B14976.89;35883 \
    B14976.115;39913 B14976.90;38383 B14976.128;44047 B14976.91;44305 B14976.169;44386 B14976.92;2\
    9095 B14976.135;38898 B14976.143;40957 B14976.119;45165 B14976.170;33427 B14976.130;39498 B149\
    76.99;45165 B14976.160;45342 B14976.100;35883 B14976.136;44305 B14976.145;42061 B14976.123;456\
    81 B14976.106;39913 B14976.132;44386 B14976.107;45681 B14976.124;45726 B14976.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12822 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-464967) 67108864, degreeTerms% "12822 1;12823 -\
    1;22896 -1;31324 -1;38236 -1;44818 -2;23798 -1;32892 -1;44921 -1;29095 -2;38898 -2;40957 -2;45\
    165 -4;33427 -2;39498 -2;45342 -2;35883 -1;44305 -1;42061 -1;45681 -2;39913 -1;44386 -1;45726 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12823 B14976.152;22896 B14976.109;23798 B14976.78;31324 B14976.110;32892 B14976.80;29095 B1497\
    6.111;33427 B14976.82;38898 B14976.168;39498 B14976.84;29095 B14976.113;33427 B14976.86;38898 \
    B14976.150;39498 B14976.88;35883 B14976.115;39913 B14976.90;44305 B14976.169;44386 B14976.92;3\
    8236 B14976.117;44818 B14976.142;44818 B14976.151;44921 B14976.96;40957 B14976.119;45165 B1497\
    6.170;45165 B14976.160;45342 B14976.100;40957 B14976.121;45165 B14976.102;45165 B14976.153;453\
    42 B14976.104;42061 B14976.123;45681 B14976.106;45681 B14976.124;45726 B14976.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12826 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-395933) 33554432, degreeTerms% "12826 1;12829 -\
    1;22356 -1;23802 -1;25450 -1;32899 -2;28518 -2;33434 -2;35215 -2;39513 -4;38386 -1;39934 -1;44\
    048 -1;44399 -2;31348 -1;44821 -1;44919 -1;38905 -2;45169 -2;45340 -2;44308 -1;45685 -1;45727 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12829 B14976.152;22356 B14976.77;23802 B14976.78;25450 B14976.79;32899 B14976.80;28518 B1\
      4976.81;33434 B14976.82;35215 B14976.83;39513 B14976.84;28518 B14976.85;33434 B14976.86;\
      35215 B14976.87;39513 B14976.88;38386 B14976.89;39934 B14976.90;44048 B14976.91;44399 B1\
      4976.92;31348 B14976.93;44821 B14976.94;32899 B14976.95;44919 B14976.96;38905 B14976.143\
      \x3b45169 B14976.98;39513 B14976.99;45340 B14976.100;38905 B14976.144;45169 B14976.140;3\
      9513 B14976.103;45340 B14976.104;44308 B14976.145;45685 B14976.106;44399 B14976.107;4572\
      7 B14976.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12826 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (235605) 67108864, degreeTerms% "12826 1;1282\
    7 -1;22912 -1;23802 -1;31348 -1;32899 -1;29116 -2;33434 -2;38905 -2;39513 -2;35894 -1;3993\
    4 -1;44308 -1;44399 -1;38250 -1;44821 -2;44919 -1;40954 -2;45169 -4;45340 -2;42058 -1;4568\
    5 -2;45727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12827 B14976.152;22912 B14976.109;23802 B14976.78;31348 B14976.110;32899 B14976.80;29116 B1497\
    6.111;33434 B14976.82;38905 B14976.168;39513 B14976.84;29116 B14976.113;33434 B14976.86;38905 \
    B14976.150;39513 B14976.88;35894 B14976.115;39934 B14976.90;44308 B14976.169;44399 B14976.92;3\
    8250 B14976.117;44821 B14976.94;44821 B14976.118;44919 B14976.96;40954 B14976.119;45169 B14976\
    .98;45169 B14976.120;45340 B14976.100;40954 B14976.121;45169 B14976.140;45169 B14976.122;4534\
    0 B14976.104;42058 B14976.123;45685 B14976.106;45685 B14976.124;45727 B14976.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12826 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-395933) 33554432, degreeTerms% "12826 1;12829 -\
    1;22356 -1;25450 -1;31348 -1;32899 -2;28518 -2;35215 -2;38905 -2;39513 -4;38386 -1;44048 -1;44\
    308 -1;44399 -2;23802 -1;44821 -1;44919 -1;33434 -2;45169 -2;45340 -2;39934 -1;45685 -1;45727 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12829 B14976.152;22356 B14976.77;23802 B14976.78;25450 B14976.79;32899 B14976.80;28518 B1\
      4976.81;33434 B14976.82;35215 B14976.83;39513 B14976.84;28518 B14976.85;33434 B14976.86;\
      35215 B14976.87;39513 B14976.88;38386 B14976.89;39934 B14976.90;44048 B14976.91;44399 B1\
      4976.92;31348 B14976.93;44821 B14976.94;32899 B14976.95;44919 B14976.96;38905 B14976.143\
      \x3b45169 B14976.98;39513 B14976.99;45340 B14976.100;38905 B14976.144;45169 B14976.140;3\
      9513 B14976.103;45340 B14976.104;44308 B14976.145;45685 B14976.106;44399 B14976.107;4572\
      7 B14976.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12826 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-430351) 67108864, degreeTerms% "12826 1;12828 -\
    1;25677 -1;28518 -2;29116 -2;33434 -2;35215 -1;38905 -2;39513 -2;29677 -1;38386 -2;35894 -2;39\
    934 -2;44048 -1;44308 -2;44399 -2;40954 -1;45169 -2;45340 -1;42058 -1;45685 -2;45727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12828 B14976.141;25677 B14976.133;28518 B14976.81;29116 B14976.111;33434 B14976.82;28518 B1497\
    6.126;35215 B14976.83;38905 B14976.168;39513 B14976.84;29677 B14976.134;38386 B14976.89;35894 \
    B14976.115;39934 B14976.90;38386 B14976.128;44048 B14976.91;44308 B14976.169;44399 B14976.92;2\
    9116 B14976.135;38905 B14976.143;40954 B14976.119;45169 B14976.98;33434 B14976.130;39513 B1497\
    6.99;45169 B14976.120;45340 B14976.100;35894 B14976.136;44308 B14976.145;42058 B14976.123;4568\
    5 B14976.106;39934 B14976.132;44399 B14976.107;45685 B14976.124;45727 B14976.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-430351) 67108864, degreeTerms% "12826 1;12828 -\
    1;25677 -1;28518 -2;29116 -2;33434 -2;35215 -1;38905 -2;39513 -2;29677 -1;38386 -2;35894 -2;39\
    934 -2;44048 -1;44308 -2;44399 -2;40954 -1;45169 -2;45340 -1;42058 -1;45685 -2;45727 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12826 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (235605) 67108864, degreeTerms% "12826 1;1282\
    7 -1;22912 -1;31348 -1;38250 -1;44821 -2;23802 -1;32899 -1;44919 -1;29116 -2;38905 -2;4095\
    4 -2;45169 -4;33434 -2;39513 -2;45340 -2;35894 -1;44308 -1;42058 -1;45685 -2;39934 -1;4439\
    9 -1;45727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12827 B14976.152;22912 B14976.109;23802 B14976.78;31348 B14976.110;32899 B14976.80;29116 B1497\
    6.111;33434 B14976.82;38905 B14976.168;39513 B14976.84;29116 B14976.113;33434 B14976.86;38905 \
    B14976.150;39513 B14976.88;35894 B14976.115;39934 B14976.90;44308 B14976.169;44399 B14976.92;3\
    8250 B14976.117;44821 B14976.94;44821 B14976.118;44919 B14976.96;40954 B14976.119;45169 B14976\
    .98;45169 B14976.120;45340 B14976.100;40954 B14976.121;45169 B14976.140;45169 B14976.122;4534\
    0 B14976.104;42058 B14976.123;45685 B14976.106;45685 B14976.124;45727 B14976.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12830 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-697089) 67108864, degreeTerms% "12830 1;12835 -\
    1;22357 -1;23803 -1;25480 -1;32900 -1;28599 -2;33440 -2;35352 -2;39514 -2;38395 -1;39943 -1;44\
    050 -1;44400 -1;32389 -1;44823 -1;35513 -1;44976 -1;41015 -2;45171 -2;41673 -2;45470 -2;45635 \
    -1;45736 -1;45853 -1;46009 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12835 B14976.171;22357 B14976.172;23803 B14976.173;25480 B14976.174;32900 B14976.175;28599 B14\
    976.176;33440 B14976.177;35352 B14976.178;39514 B14976.179;28599 B14976.180;33440 B14976.181;3\
    5352 B14976.182;39514 B14976.183;38395 B14976.184;39943 B14976.185;44050 B14976.186;44400 B149\
    76.187;32389 B14976.188;44823 B14976.189;35513 B14976.190;44976 B14976.191;41015 B14976.192;45\
    171 B14976.193;41673 B14976.194;45470 B14976.195;41015 B14976.196;45171 B14976.197;41673 B1497\
    6.198;45470 B14976.199;45635 B14976.200;45736 B14976.201;45853 B14976.202;46009 B14976.203"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12830 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-229667) 8388608, degreeTerms% "12830 1;1283\
    4 -1;22916 -1;23803 -1;31349 -1;32900 -1;29203 -2;33440 -2;38911 -2;39514 -2;35998 -1;3994\
    3 -1;44314 -1;44400 -1;38455 -1;44823 -1;44905 -1;44976 -1;41558 -2;45171 -2;45407 -2;4547\
    0 -2;42922 -1;45736 -1;45925 -1;46009 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12834 B14976.171;22916 B14976.204;23803 B14976.173;31349 B14976.205;32900 B14976.175;29203 B14\
    976.206;33440 B14976.177;38911 B14976.207;39514 B14976.179;29203 B14976.208;33440 B14976.181;3\
    8911 B14976.209;39514 B14976.183;35998 B14976.210;39943 B14976.185;44314 B14976.211;44400 B149\
    76.187;38455 B14976.212;44823 B14976.189;44905 B14976.213;44976 B14976.191;41558 B14976.214;45\
    171 B14976.193;45407 B14976.215;45470 B14976.195;41558 B14976.216;45171 B14976.197;45407 B1497\
    6.217;45470 B14976.199;42922 B14976.218;45736 B14976.201;45925 B14976.219;46009 B14976.203"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12830 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-901615) 33554432, degreeTerms% "12830 1;12833 \
    -1;24348 -1;25480 -1;31349 -1;32900 -1;32698 -2;35352 -2;38911 -2;39514 -2;43921 -1;44050 -1;4\
    4314 -1;44400 -1;32897 -1;35513 -1;44905 -1;44976 -1;41243 -2;41673 -2;45407 -2;45470 -2;4580\
    0 -1;45853 -1;45925 -1;46009 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12833 B14976.171;24348 B14976.220;25480 B14976.174;31349 B14976.205;32900 B14976.175;32698 B14\
    976.221;35352 B14976.178;38911 B14976.207;39514 B14976.179;32698 B14976.222;35352 B14976.182;3\
    8911 B14976.209;39514 B14976.183;43921 B14976.223;44050 B14976.186;44314 B14976.211;44400 B149\
    76.187;32897 B14976.224;35513 B14976.190;44905 B14976.213;44976 B14976.191;41243 B14976.225;41\
    673 B14976.194;45407 B14976.215;45470 B14976.195;41243 B14976.226;41673 B14976.198;45407 B1497\
    6.217;45470 B14976.199;45800 B14976.227;45853 B14976.202;45925 B14976.219;46009 B14976.203"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12830 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-989871) 33554432, degreeTerms% "12830 1;12\
    832 -1;25899 -1;28599 -1;29203 -1;33440 -1;32698 -1;35352 -1;38911 -1;39514 -1;33151 -1;38\
    395 -1;35998 -1;39943 -1;43921 -1;44050 -1;44314 -1;44400 -1;37306 -1;41015 -1;41558 -1;45\
    171 -1;41243 -1;41673 -1;45407 -1;45470 -1;42083 -1;45635 -1;42922 -1;45736 -1;45800 -1;45\
    853 -1;45925 -1;46009 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12832 B14976.228;25899 B14976.229;28599 B14976.176;29203 B14976.206;33440 B14976.177;32698 B14\
    976.221;35352 B14976.178;38911 B14976.207;39514 B14976.179;33151 B14976.230;38395 B14976.184;3\
    5998 B14976.210;39943 B14976.185;43921 B14976.223;44050 B14976.186;44314 B14976.211;44400 B149\
    76.187;37306 B14976.231;41015 B14976.192;41558 B14976.214;45171 B14976.193;41243 B14976.225;41\
    673 B14976.194;45407 B14976.215;45470 B14976.195;42083 B14976.232;45635 B14976.200;42922 B1497\
    6.218;45736 B14976.201;45800 B14976.227;45853 B14976.202;45925 B14976.219;46009 B14976.203"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-989871) 33554432, degreeTerms% "12830 1;12\
    832 -1;25899 -1;28599 -1;29203 -1;33440 -1;32698 -1;35352 -1;38911 -1;39514 -1;33151 -1;38\
    395 -1;35998 -1;39943 -1;43921 -1;44050 -1;44314 -1;44400 -1;37306 -1;41015 -1;41558 -1;45\
    171 -1;41243 -1;41673 -1;45407 -1;45470 -1;42083 -1;45635 -1;42922 -1;45736 -1;45800 -1;45\
    853 -1;45925 -1;46009 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12830 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-846691) 33554432, degreeTerms% "12830 1;12831 \
    -1;30445 -1;32389 -1;38455 -1;44823 -1;32897 -1;35513 -1;44905 -1;44976 -1;37306 -2;41015 -2;4\
    1558 -2;45171 -2;41243 -2;41673 -2;45407 -2;45470 -2;42083 -1;45635 -1;42922 -1;45736 -1;4580\
    0 -1;45853 -1;45925 -1;46009 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12831 B14976.171;30445 B14976.233;32389 B14976.188;38455 B14976.212;44823 B14976.189;32897 B14\
    976.224;35513 B14976.190;44905 B14976.213;44976 B14976.191;37306 B14976.231;41015 B14976.192;4\
    1558 B14976.214;45171 B14976.193;41243 B14976.225;41673 B14976.194;45407 B14976.215;45470 B149\
    76.195;37306 B14976.234;41015 B14976.196;41558 B14976.216;45171 B14976.197;41243 B14976.226;41\
    673 B14976.198;45407 B14976.217;45470 B14976.199;42083 B14976.232;45635 B14976.200;42922 B1497\
    6.218;45736 B14976.201;45800 B14976.227;45853 B14976.202;45925 B14976.219;46009 B14976.203"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12836 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1045989) 67108864, degreeTerms% "12836 1;1\
    2842 -1;22358 -1;23804 -1;25481 -1;32901 -1;28589 -1;33441 -1;35344 -1;39515 -1;28600 -1;3\
    3442 -1;35354 -1;39517 -1;38396 -1;39947 -1;44051 -1;44402 -1;32381 -1;44825 -1;35507 -1;4\
    4967 -1;40994 -1;45173 -1;41640 -1;45471 -1;41017 -1;45174 -1;41674 -1;45472 -1;45636 -1;4\
    5737 -1;45854 -1;46010 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12842 B14976.171;22358 B14976.172;23804 B14976.173;25481 B14976.174;32901 B14976.175;28589 B14\
    976.176;33441 B14976.177;35344 B14976.178;39515 B14976.179;28600 B14976.180;33442 B14976.181;3\
    5354 B14976.182;39517 B14976.183;38396 B14976.184;39947 B14976.185;44051 B14976.186;44402 B149\
    76.187;32381 B14976.188;44825 B14976.189;35507 B14976.190;44967 B14976.191;40994 B14976.192;45\
    173 B14976.193;41640 B14976.194;45471 B14976.195;41017 B14976.196;45174 B14976.197;41674 B1497\
    6.198;45472 B14976.199;45636 B14976.200;45737 B14976.201;45854 B14976.202;46010 B14976.203"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12836 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-108291) 8388608, degreeTerms% "12836 1;12841 -\
    1;22920 -1;23804 -1;31353 -1;32901 -1;29207 -1;33441 -1;38912 -1;39515 -1;29211 -1;33442 -1;38\
    913 -1;39517 -1;36002 -1;39947 -1;44315 -1;44402 -1;38461 -1;44825 -1;44894 -1;44967 -1;41561 \
    -1;45173 -1;45408 -1;45471 -1;41564 -1;45174 -1;45409 -1;45472 -1;42926 -1;45737 -1;45926 -1;4\
    6010 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12841 B14976.171;22920 B14976.204;23804 B14976.173;31353 B14976.205;32901 B14976.175;29207 B14\
    976.206;33441 B14976.177;38912 B14976.207;39515 B14976.179;29211 B14976.208;33442 B14976.181;3\
    8913 B14976.209;39517 B14976.183;36002 B14976.210;39947 B14976.185;44315 B14976.211;44402 B149\
    76.187;38461 B14976.212;44825 B14976.189;44894 B14976.213;44967 B14976.191;41561 B14976.214;45\
    173 B14976.193;45408 B14976.235;45471 B14976.195;41564 B14976.216;45174 B14976.197;45409 B1497\
    6.217;45472 B14976.199;42926 B14976.218;45737 B14976.201;45926 B14976.219;46010 B14976.203"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15120


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12836 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-633471) 67108864, degreeTerms% "12836 1;12840 -\
    1;24349 -1;25481 -1;31353 -1;32901 -1;32683 -1;35344 -1;38912 -1;39515 -1;32700 -1;35354 -1;38\
    913 -1;39517 -1;43922 -1;44051 -1;44315 -1;44402 -1;32895 -1;35507 -1;44894 -1;44967 -1;41230 \
    -1;41640 -1;45408 -1;45471 -1;41244 -1;41674 -1;45409 -1;45472 -1;45801 -1;45854 -1;45926 -1;4\
    6010 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12840 B14976.171;24349 B14976.220;25481 B14976.174;31353 B14976.205;32901 B14976.175;32683 B14\
    976.221;35344 B14976.178;38912 B14976.207;39515 B14976.179;32700 B14976.222;35354 B14976.182;3\
    8913 B14976.209;39517 B14976.183;43922 B14976.223;44051 B14976.186;44315 B14976.211;44402 B149\
    76.187;32895 B14976.224;35507 B14976.190;44894 B14976.213;44967 B14976.191;41230 B14976.225;41\
    640 B14976.194;45408 B14976.235;45471 B14976.195;41244 B14976.226;41674 B14976.198;45409 B1497\
    6.217;45472 B14976.199;45801 B14976.227;45854 B14976.202;45926 B14976.219;46010 B14976.203"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12836 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-975219) 67108864, degreeTerms% "12836 1;12839 -\
    1;25869 -1;28589 -1;29207 -1;33441 -1;32683 -1;35344 -1;38912 -1;39515 -1;33133 -1;38396 -1;36\
    002 -1;39947 -1;43922 -1;44051 -1;44315 -1;44402 -1;37257 -1;40994 -1;41561 -1;45173 -1;41230 \
    -1;41640 -1;45408 -1;45471 -1;42069 -1;45636 -1;42926 -1;45737 -1;45801 -1;45854 -1;45926 -1;4\
    6010 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12839 B14976.171;25869 B14976.229;28589 B14976.176;29207 B14976.206;33441 B14976.177;32683 B14\
    976.221;35344 B14976.178;38912 B14976.207;39515 B14976.179;33133 B14976.230;38396 B14976.184;3\
    6002 B14976.210;39947 B14976.185;43922 B14976.223;44051 B14976.186;44315 B14976.211;44402 B149\
    76.187;37257 B14976.231;40994 B14976.192;41561 B14976.214;45173 B14976.193;41230 B14976.225;41\
    640 B14976.194;45408 B14976.235;45471 B14976.195;42069 B14976.232;45636 B14976.200;42926 B1497\
    6.218;45737 B14976.201;45801 B14976.227;45854 B14976.202;45926 B14976.219;46010 B14976.203"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12836 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-209481) 16777216, degreeTerms% "12836 1;12838 -\
    1;25900 -1;28600 -1;29211 -1;33442 -1;32700 -1;35354 -1;38913 -1;39517 -1;33133 -1;38396 -1;36\
    002 -1;39947 -1;43922 -1;44051 -1;44315 -1;44402 -1;37307 -1;41017 -1;41564 -1;45174 -1;41244 \
    -1;41674 -1;45409 -1;45472 -1;42069 -1;45636 -1;42926 -1;45737 -1;45801 -1;45854 -1;45926 -1;4\
    6010 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12838 B14976.171;25900 B14976.236;28600 B14976.180;29211 B14976.208;33442 B14976.181;32700 B14\
    976.222;35354 B14976.182;38913 B14976.209;39517 B14976.183;33133 B14976.230;38396 B14976.184;3\
    6002 B14976.210;39947 B14976.185;43922 B14976.223;44051 B14976.186;44315 B14976.211;44402 B149\
    76.187;37307 B14976.234;41017 B14976.196;41564 B14976.216;45174 B14976.197;41244 B14976.226;41\
    674 B14976.198;45409 B14976.217;45472 B14976.199;42069 B14976.232;45636 B14976.200;42926 B1497\
    6.218;45737 B14976.201;45801 B14976.227;45854 B14976.202;45926 B14976.219;46010 B14976.203"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12836 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-865291) 67108864, degreeTerms% "12836 1;12837 -\
    1;30440 -1;32381 -1;38461 -1;44825 -1;32895 -1;35507 -1;44894 -1;44967 -1;37257 -1;40994 -1;41\
    561 -1;45173 -1;41230 -1;41640 -1;45408 -1;45471 -1;37307 -1;41017 -1;41564 -1;45174 -1;41244 \
    -1;41674 -1;45409 -1;45472 -1;42069 -1;45636 -1;42926 -1;45737 -1;45801 -1;45854 -1;45926 -1;4\
    6010 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12837 B14976.171;30440 B14976.233;32381 B14976.188;38461 B14976.212;44825 B14976.189;32895 B14\
    976.224;35507 B14976.190;44894 B14976.213;44967 B14976.191;37257 B14976.231;40994 B14976.192;4\
    1561 B14976.214;45173 B14976.193;41230 B14976.225;41640 B14976.194;45408 B14976.235;45471 B149\
    76.195;37307 B14976.234;41017 B14976.196;41564 B14976.216;45174 B14976.197;41244 B14976.226;41\
    674 B14976.198;45409 B14976.217;45472 B14976.199;42069 B14976.232;45636 B14976.200;42926 B1497\
    6.218;45737 B14976.201;45801 B14976.227;45854 B14976.202;45926 B14976.219;46010 B14976.203"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12843 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-193623) 16777216, degreeTerms% "12843 1;12848 -\
    1;22359 -1;23805 -1;25482 -1;32903 -1;28601 -2;33444 -2;35353 -2;39518 -2;38398 -1;39949 -1;44\
    052 -1;44403 -1;32372 -1;44824 -1;35500 -1;44978 -1;41005 -2;45175 -2;41652 -2;45473 -2;45637 \
    -1;45738 -1;45855 -1;46011 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12848 B14976.171;22359 B14976.172;23805 B14976.173;25482 B14976.174;32903 B14976.175;28601 B14\
    976.176;33444 B14976.177;35353 B14976.178;39518 B14976.179;28601 B14976.180;33444 B14976.181;3\
    5353 B14976.182;39518 B14976.183;38398 B14976.184;39949 B14976.185;44052 B14976.186;44403 B149\
    76.187;32372 B14976.188;44824 B14976.189;35500 B14976.190;44978 B14976.191;41005 B14976.192;45\
    175 B14976.193;41652 B14976.194;45473 B14976.195;41005 B14976.196;45175 B14976.197;41652 B1497\
    6.198;45473 B14976.199;45637 B14976.200;45738 B14976.201;45855 B14976.202;46011 B14976.203"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12843 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (250261) 67108864, degreeTerms% "12843 1;1284\
    7 -1;22921 -1;23805 -1;31354 -1;32903 -1;29212 -2;33444 -2;38914 -2;39518 -2;36004 -1;3994\
    9 -1;44316 -1;44403 -1;38458 -1;44824 -1;44906 -1;44978 -1;41566 -2;45175 -2;45410 -2;4547\
    3 -2;42929 -1;45738 -1;45927 -1;46011 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12847 B14976.171;22921 B14976.204;23805 B14976.173;31354 B14976.205;32903 B14976.175;29212 B14\
    976.206;33444 B14976.177;38914 B14976.207;39518 B14976.179;29212 B14976.208;33444 B14976.181;3\
    8914 B14976.209;39518 B14976.183;36004 B14976.210;39949 B14976.185;44316 B14976.211;44403 B149\
    76.187;38458 B14976.212;44824 B14976.189;44906 B14976.213;44978 B14976.191;41566 B14976.214;45\
    175 B14976.193;45410 B14976.215;45473 B14976.195;41566 B14976.216;45175 B14976.197;45410 B1497\
    6.217;45473 B14976.199;42929 B14976.218;45738 B14976.201;45927 B14976.219;46011 B14976.203"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12843 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-211331) 33554432, degreeTerms% "12843 1;12846 -\
    1;24350 -1;25482 -1;31354 -1;32903 -1;32699 -2;35353 -2;38914 -2;39518 -2;43923 -1;44052 -1;44\
    316 -1;44403 -1;32882 -1;35500 -1;44906 -1;44978 -1;41237 -2;41652 -2;45410 -2;45473 -2;45802 \
    -1;45855 -1;45927 -1;46011 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12846 B14976.171;24350 B14976.220;25482 B14976.174;31354 B14976.205;32903 B14976.175;32699 B14\
    976.221;35353 B14976.178;38914 B14976.207;39518 B14976.179;32699 B14976.222;35353 B14976.182;3\
    8914 B14976.209;39518 B14976.183;43923 B14976.223;44052 B14976.186;44316 B14976.211;44403 B149\
    76.187;32882 B14976.224;35500 B14976.190;44906 B14976.213;44978 B14976.191;41237 B14976.225;41\
    652 B14976.194;45410 B14976.215;45473 B14976.195;41237 B14976.226;41652 B14976.198;45410 B1497\
    6.217;45473 B14976.199;45802 B14976.227;45855 B14976.202;45927 B14976.219;46011 B14976.203"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12843 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (133511) 33554432, degreeTerms% "12843 1;1284\
    5 -1;25901 -1;28601 -1;29212 -1;33444 -1;32699 -1;35353 -1;38914 -1;39518 -1;33154 -1;3839\
    8 -1;36004 -1;39949 -1;43923 -1;44052 -1;44316 -1;44403 -1;37291 -1;41005 -1;41566 -1;4517\
    5 -1;41237 -1;41652 -1;45410 -1;45473 -1;42085 -1;45637 -1;42929 -1;45738 -1;45802 -1;4585\
    5 -1;45927 -1;46011 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12845 B14976.228;25901 B14976.229;28601 B14976.176;29212 B14976.206;33444 B14976.177;32699 B14\
    976.221;35353 B14976.178;38914 B14976.207;39518 B14976.179;33154 B14976.230;38398 B14976.184;3\
    6004 B14976.210;39949 B14976.185;43923 B14976.223;44052 B14976.186;44316 B14976.211;44403 B149\
    76.187;37291 B14976.231;41005 B14976.192;41566 B14976.214;45175 B14976.193;41237 B14976.225;41\
    652 B14976.194;45410 B14976.215;45473 B14976.195;42085 B14976.232;45637 B14976.200;42929 B1497\
    6.218;45738 B14976.201;45802 B14976.227;45855 B14976.202;45927 B14976.219;46011 B14976.203"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (133511) 33554432, degreeTerms% "12843 1;1284\
    5 -1;25901 -1;28601 -1;29212 -1;33444 -1;32699 -1;35353 -1;38914 -1;39518 -1;33154 -1;3839\
    8 -1;36004 -1;39949 -1;43923 -1;44052 -1;44316 -1;44403 -1;37291 -1;41005 -1;41566 -1;4517\
    5 -1;41237 -1;41652 -1;45410 -1;45473 -1;42085 -1;45637 -1;42929 -1;45738 -1;45802 -1;4585\
    5 -1;45927 -1;46011 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12843 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-420645) 67108864, degreeTerms% "12843 1;12844 -\
    1;30421 -1;32372 -1;38458 -1;44824 -1;32882 -1;35500 -1;44906 -1;44978 -1;37291 -2;41005 -2;41\
    566 -2;45175 -2;41237 -2;41652 -2;45410 -2;45473 -2;42085 -1;45637 -1;42929 -1;45738 -1;45802 \
    -1;45855 -1;45927 -1;46011 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12844 B14976.171;30421 B14976.233;32372 B14976.188;38458 B14976.212;44824 B14976.189;32882 B14\
    976.224;35500 B14976.190;44906 B14976.213;44978 B14976.191;37291 B14976.231;41005 B14976.192;4\
    1566 B14976.214;45175 B14976.193;41237 B14976.225;41652 B14976.194;45410 B14976.215;45473 B149\
    76.195;37291 B14976.234;41005 B14976.196;41566 B14976.216;45175 B14976.197;41237 B14976.226;41\
    652 B14976.198;45410 B14976.217;45473 B14976.199;42085 B14976.232;45637 B14976.200;42929 B1497\
    6.218;45738 B14976.201;45802 B14976.227;45855 B14976.202;45927 B14976.219;46011 B14976.203"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12849 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-353491) 16777216, degreeTerms% "12849 1;12854 \
    -1;22361 -1;23806 -1;25484 -1;32904 -1;28606 -2;33445 -2;35356 -2;39519 -2;38399 -1;39945 -1;4\
    4053 -1;44405 -1;32394 -1;44827 -1;35516 -1;44980 -1;41021 -2;45177 -2;41677 -2;45478 -2;4564\
    0 -1;45742 -1;45856 -1;46012 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12854 B14976.171;22361 B14976.172;23806 B14976.173;25484 B14976.174;32904 B14976.175;28606 B14\
    976.176;33445 B14976.177;35356 B14976.178;39519 B14976.179;28606 B14976.180;33445 B14976.181;3\
    5356 B14976.182;39519 B14976.183;38399 B14976.184;39945 B14976.185;44053 B14976.186;44405 B149\
    76.187;32394 B14976.188;44827 B14976.189;35516 B14976.190;44980 B14976.191;41021 B14976.192;45\
    177 B14976.193;41677 B14976.194;45478 B14976.195;41021 B14976.196;45177 B14976.197;41677 B1497\
    6.198;45478 B14976.199;45640 B14976.200;45742 B14976.201;45856 B14976.202;46012 B14976.203"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12849 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-842129) 67108864, degreeTerms% "12849 1;12853 \
    -1;22917 -1;23806 -1;31350 -1;32904 -1;29204 -2;33445 -2;38912 -2;39519 -2;36000 -1;39945 -1;4\
    4315 -1;44405 -1;38456 -1;44827 -1;44907 -1;44980 -1;41560 -2;45177 -2;45415 -2;45478 -2;4292\
    4 -1;45742 -1;45928 -1;46012 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12853 B14976.171;22917 B14976.204;23806 B14976.173;31350 B14976.205;32904 B14976.175;29204 B14\
    976.206;33445 B14976.177;38912 B14976.237;39519 B14976.179;29204 B14976.208;33445 B14976.181;3\
    8912 B14976.238;39519 B14976.183;36000 B14976.210;39945 B14976.185;44315 B14976.239;44405 B149\
    76.187;38456 B14976.212;44827 B14976.189;44907 B14976.213;44980 B14976.191;41560 B14976.214;45\
    177 B14976.193;45415 B14976.215;45478 B14976.195;41560 B14976.216;45177 B14976.197;45415 B1497\
    6.217;45478 B14976.199;42924 B14976.218;45742 B14976.201;45928 B14976.219;46012 B14976.203"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12849 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1785271) 67108864, degreeTerms% "12849 1;1\
    2852 -1;24328 -1;25484 -1;31350 -1;32904 -1;32659 -2;35356 -2;38912 -2;39519 -2;43924 -1;4\
    4053 -1;44315 -1;44405 -1;32869 -1;35516 -1;44907 -1;44980 -1;41213 -2;41677 -2;45415 -2;4\
    5478 -2;45796 -1;45856 -1;45928 -1;46012 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12852 B14976.171;24328 B14976.220;25484 B14976.174;31350 B14976.205;32904 B14976.175;32659 B14\
    976.221;35356 B14976.178;38912 B14976.237;39519 B14976.179;32659 B14976.222;35356 B14976.182;3\
    8912 B14976.238;39519 B14976.183;43924 B14976.223;44053 B14976.186;44315 B14976.239;44405 B149\
    76.187;32869 B14976.224;35516 B14976.190;44907 B14976.213;44980 B14976.191;41213 B14976.225;41\
    677 B14976.194;45415 B14976.215;45478 B14976.195;41213 B14976.226;41677 B14976.198;45415 B1497\
    6.217;45478 B14976.199;45796 B14976.240;45856 B14976.202;45928 B14976.219;46012 B14976.203"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12849 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-732871) 67108864, degreeTerms% "12849 1;12\
    851 -1;25902 -1;28606 -1;29204 -1;33445 -1;32659 -1;35356 -1;38912 -1;39519 -1;33153 -1;38\
    399 -1;36000 -1;39945 -1;43924 -1;44053 -1;44315 -1;44405 -1;37308 -1;41021 -1;41560 -1;45\
    177 -1;41213 -1;41677 -1;45415 -1;45478 -1;42084 -1;45640 -1;42924 -1;45742 -1;45796 -1;45\
    856 -1;45928 -1;46012 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12851 B14976.228;25902 B14976.229;28606 B14976.176;29204 B14976.206;33445 B14976.177;32659 B14\
    976.221;35356 B14976.178;38912 B14976.237;39519 B14976.179;33153 B14976.230;38399 B14976.184;3\
    6000 B14976.210;39945 B14976.185;43924 B14976.223;44053 B14976.186;44315 B14976.239;44405 B149\
    76.187;37308 B14976.231;41021 B14976.192;41560 B14976.214;45177 B14976.193;41213 B14976.225;41\
    677 B14976.194;45415 B14976.215;45478 B14976.195;42084 B14976.232;45640 B14976.200;42924 B1497\
    6.218;45742 B14976.201;45796 B14976.240;45856 B14976.202;45928 B14976.219;46012 B14976.203"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-732871) 67108864, degreeTerms% "12849 1;12\
    851 -1;25902 -1;28606 -1;29204 -1;33445 -1;32659 -1;35356 -1;38912 -1;39519 -1;33153 -1;38\
    399 -1;36000 -1;39945 -1;43924 -1;44053 -1;44315 -1;44405 -1;37308 -1;41021 -1;41560 -1;45\
    177 -1;41213 -1;41677 -1;45415 -1;45478 -1;42084 -1;45640 -1;42924 -1;45742 -1;45796 -1;45\
    856 -1;45928 -1;46012 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12849 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1591961) 67108864, degreeTerms% "12849 1;1\
    2850 -1;30447 -1;32394 -1;38456 -1;44827 -1;32869 -1;35516 -1;44907 -1;44980 -1;37308 -2;4\
    1021 -2;41560 -2;45177 -2;41213 -2;41677 -2;45415 -2;45478 -2;42084 -1;45640 -1;42924 -1;4\
    5742 -1;45796 -1;45856 -1;45928 -1;46012 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12850 B14976.171;30447 B14976.233;32394 B14976.188;38456 B14976.212;44827 B14976.189;32869 B14\
    976.224;35516 B14976.190;44907 B14976.213;44980 B14976.191;37308 B14976.231;41021 B14976.192;4\
    1560 B14976.214;45177 B14976.193;41213 B14976.225;41677 B14976.194;45415 B14976.215;45478 B149\
    76.195;37308 B14976.234;41021 B14976.196;41560 B14976.216;45177 B14976.197;41213 B14976.226;41\
    677 B14976.198;45415 B14976.217;45478 B14976.199;42084 B14976.232;45640 B14976.200;42924 B1497\
    6.218;45742 B14976.201;45796 B14976.240;45856 B14976.202;45928 B14976.219;46012 B14976.203"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15136


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12855 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1834233) 67108864, degreeTerms% "12855 1;12860 \
    -1;22362 -1;23807 -1;25487 -1;32906 -1;28607 -2;33447 -2;35359 -2;39521 -2;38400 -1;39946 -1;4\
    4054 -1;44406 -1;32391 -1;44826 -1;35518 -1;44984 -1;41023 -2;45178 -2;41682 -2;45479 -2;4564\
    1 -1;45743 -1;45857 -1;46013 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12860 B14976.171;22362 B14976.172;23807 B14976.173;25487 B14976.174;32906 B14976.175;28607 B14\
    976.176;33447 B14976.177;35359 B14976.178;39521 B14976.179;28607 B14976.180;33447 B14976.181;3\
    5359 B14976.182;39521 B14976.183;38400 B14976.184;39946 B14976.185;44054 B14976.186;44406 B149\
    76.187;32391 B14976.188;44826 B14976.189;35518 B14976.190;44984 B14976.191;41023 B14976.192;45\
    178 B14976.193;41682 B14976.194;45479 B14976.195;41023 B14976.196;45178 B14976.197;41682 B1497\
    6.198;45479 B14976.199;45641 B14976.200;45743 B14976.201;45857 B14976.202;46013 B14976.203"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12855 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-349085) 33554432, degreeTerms% "12855 1;12859 -\
    1;22918 -1;23807 -1;31352 -1;32906 -1;29205 -2;33447 -2;38914 -2;39521 -2;35999 -1;39946 -1;44\
    316 -1;44406 -1;38447 -1;44826 -1;44911 -1;44984 -1;41547 -2;45178 -2;45416 -2;45479 -2;42916 \
    -1;45743 -1;45929 -1;46013 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12859 B14976.171;22918 B14976.204;23807 B14976.173;31352 B14976.205;32906 B14976.175;29205 B14\
    976.206;33447 B14976.177;38914 B14976.237;39521 B14976.179;29205 B14976.208;33447 B14976.181;3\
    8914 B14976.238;39521 B14976.183;35999 B14976.210;39946 B14976.185;44316 B14976.239;44406 B149\
    76.187;38447 B14976.212;44826 B14976.189;44911 B14976.213;44984 B14976.191;41547 B14976.214;45\
    178 B14976.193;45416 B14976.215;45479 B14976.195;41547 B14976.216;45178 B14976.197;45416 B1497\
    6.217;45479 B14976.199;42916 B14976.218;45743 B14976.201;45929 B14976.219;46013 B14976.203"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12855 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-697235) 67108864, degreeTerms% "12855 1;12858 -\
    1;24351 -1;25487 -1;31352 -1;32906 -1;32701 -2;35359 -2;38914 -2;39521 -2;43925 -1;44054 -1;44\
    316 -1;44406 -1;32887 -1;35518 -1;44911 -1;44984 -1;41248 -2;41682 -2;45416 -2;45479 -2;45803 \
    -1;45857 -1;45929 -1;46013 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12858 B14976.171;24351 B14976.220;25487 B14976.174;31352 B14976.205;32906 B14976.175;32701 B14\
    976.221;35359 B14976.178;38914 B14976.237;39521 B14976.179;32701 B14976.222;35359 B14976.182;3\
    8914 B14976.238;39521 B14976.183;43925 B14976.223;44054 B14976.186;44316 B14976.239;44406 B149\
    76.187;32887 B14976.224;35518 B14976.190;44911 B14976.213;44984 B14976.191;41248 B14976.225;41\
    682 B14976.194;45416 B14976.215;45479 B14976.195;41248 B14976.226;41682 B14976.198;45416 B1497\
    6.217;45479 B14976.199;45803 B14976.227;45857 B14976.202;45929 B14976.219;46013 B14976.203"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12855 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-148995) 16777216, degreeTerms% "12855 1;12857 -\
    1;25903 -1;28607 -1;29205 -1;33447 -1;32701 -1;35359 -1;38914 -1;39521 -1;33152 -1;38400 -1;35\
    999 -1;39946 -1;43925 -1;44054 -1;44316 -1;44406 -1;37297 -1;41023 -1;41547 -1;45178 -1;41248 \
    -1;41682 -1;45416 -1;45479 -1;42081 -1;45641 -1;42916 -1;45743 -1;45803 -1;45857 -1;45929 -1;4\
    6013 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12857 B14976.228;25903 B14976.229;28607 B14976.176;29205 B14976.206;33447 B14976.177;32701 B14\
    976.221;35359 B14976.178;38914 B14976.237;39521 B14976.179;33152 B14976.230;38400 B14976.184;3\
    5999 B14976.210;39946 B14976.185;43925 B14976.223;44054 B14976.186;44316 B14976.239;44406 B149\
    76.187;37297 B14976.231;41023 B14976.192;41547 B14976.214;45178 B14976.193;41248 B14976.225;41\
    682 B14976.194;45416 B14976.215;45479 B14976.195;42081 B14976.232;45641 B14976.200;42916 B1497\
    6.218;45743 B14976.201;45803 B14976.227;45857 B14976.202;45929 B14976.219;46013 B14976.203"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-148995) 16777216, degreeTerms% "12855 1;12857 -\
    1;25903 -1;28607 -1;29205 -1;33447 -1;32701 -1;35359 -1;38914 -1;39521 -1;33152 -1;38400 -1;35\
    999 -1;39946 -1;43925 -1;44054 -1;44316 -1;44406 -1;37297 -1;41023 -1;41547 -1;45178 -1;41248 \
    -1;41682 -1;45416 -1;45479 -1;42081 -1;45641 -1;42916 -1;45743 -1;45803 -1;45857 -1;45929 -1;4\
    6013 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12855 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-330189) 16777216, degreeTerms% "12855 1;12856 -\
    1;30428 -1;32391 -1;38447 -1;44826 -1;32887 -1;35518 -1;44911 -1;44984 -1;37297 -2;41023 -2;41\
    547 -2;45178 -2;41248 -2;41682 -2;45416 -2;45479 -2;42081 -1;45641 -1;42916 -1;45743 -1;45803 \
    -1;45857 -1;45929 -1;46013 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12856 B14976.171;30428 B14976.233;32391 B14976.188;38447 B14976.212;44826 B14976.189;32887 B14\
    976.224;35518 B14976.190;44911 B14976.213;44984 B14976.191;37297 B14976.231;41023 B14976.192;4\
    1547 B14976.214;45178 B14976.193;41248 B14976.225;41682 B14976.194;45416 B14976.215;45479 B149\
    76.195;37297 B14976.234;41023 B14976.196;41547 B14976.216;45178 B14976.197;41248 B14976.226;41\
    682 B14976.198;45416 B14976.217;45479 B14976.199;42081 B14976.232;45641 B14976.200;42916 B1497\
    6.218;45743 B14976.201;45803 B14976.227;45857 B14976.202;45929 B14976.219;46013 B14976.203"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12861 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-290463) 67108864, degreeTerms% "12861 1;12867 -\
    1;22363 -1;23808 -1;25485 -1;32907 -1;28603 -1;33448 -1;35355 -1;39522 -1;28608 -1;33451 -1;35\
    357 -1;39524 -1;38402 -1;39952 -1;44055 -1;44409 -1;32393 -1;44829 -1;35515 -1;44979 -1;41018 \
    -1;45181 -1;41675 -1;45480 -1;41022 -1;45183 -1;41678 -1;45481 -1;45642 -1;45744 -1;45858 -1;4\
    6014 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12867 B14976.171;22363 B14976.172;23808 B14976.173;25485 B14976.174;32907 B14976.175;28603 B14\
    976.176;33448 B14976.177;35355 B14976.178;39522 B14976.179;28608 B14976.180;33451 B14976.181;3\
    5357 B14976.182;39524 B14976.183;38402 B14976.184;39952 B14976.185;44055 B14976.186;44409 B149\
    76.187;32393 B14976.188;44829 B14976.189;35515 B14976.190;44979 B14976.191;41018 B14976.192;45\
    181 B14976.193;41675 B14976.194;45480 B14976.195;41022 B14976.196;45183 B14976.197;41678 B1497\
    6.198;45481 B14976.199;45642 B14976.200;45744 B14976.201;45858 B14976.202;46014 B14976.203"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12861 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (66385) 67108864, degreeTerms% "12861 1;1286\
    6 -1;22923 -1;23808 -1;31355 -1;32907 -1;29209 -1;33448 -1;38915 -1;39522 -1;29213 -1;3345\
    1 -1;38917 -1;39524 -1;36003 -1;39952 -1;44318 -1;44409 -1;38462 -1;44829 -1;44898 -1;4497\
    9 -1;41563 -1;45181 -1;45417 -1;45480 -1;41565 -1;45183 -1;45418 -1;45481 -1;42928 -1;4574\
    4 -1;45930 -1;46014 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12866 B14976.171;22923 B14976.204;23808 B14976.173;31355 B14976.205;32907 B14976.175;29209 B14\
    976.206;33448 B14976.177;38915 B14976.207;39522 B14976.179;29213 B14976.208;33451 B14976.181;3\
    8917 B14976.209;39524 B14976.183;36003 B14976.210;39952 B14976.185;44318 B14976.211;44409 B149\
    76.187;38462 B14976.212;44829 B14976.189;44898 B14976.241;44979 B14976.191;41563 B14976.214;45\
    181 B14976.193;45417 B14976.215;45480 B14976.195;41565 B14976.216;45183 B14976.197;45418 B1497\
    6.217;45481 B14976.199;42928 B14976.218;45744 B14976.201;45930 B14976.219;46014 B14976.203"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12861 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-364337) 16777216, degreeTerms% "12861 1;12865 -\
    1;24336 -1;25485 -1;31355 -1;32907 -1;32649 -1;35355 -1;38915 -1;39522 -1;32668 -1;35357 -1;38\
    917 -1;39524 -1;43926 -1;44055 -1;44318 -1;44409 -1;32861 -1;35515 -1;44898 -1;44979 -1;41192 \
    -1;41675 -1;45417 -1;45480 -1;41222 -1;41678 -1;45418 -1;45481 -1;45787 -1;45858 -1;45930 -1;4\
    6014 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12865 B14976.171;24336 B14976.220;25485 B14976.174;31355 B14976.205;32907 B14976.175;32649 B14\
    976.221;35355 B14976.178;38915 B14976.207;39522 B14976.179;32668 B14976.222;35357 B14976.182;3\
    8917 B14976.209;39524 B14976.183;43926 B14976.223;44055 B14976.186;44318 B14976.211;44409 B149\
    76.187;32861 B14976.224;35515 B14976.190;44898 B14976.241;44979 B14976.191;41192 B14976.225;41\
    675 B14976.194;45417 B14976.215;45480 B14976.195;41222 B14976.226;41678 B14976.198;45418 B1497\
    6.217;45481 B14976.199;45787 B14976.240;45858 B14976.202;45930 B14976.219;46014 B14976.203"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12861 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1026859) 67108864, degreeTerms% "12861 1;12\
    864 -1;25878 -1;28603 -1;29209 -1;33448 -1;32649 -1;35355 -1;38915 -1;39522 -1;33141 -1;38\
    402 -1;36003 -1;39952 -1;43926 -1;44055 -1;44318 -1;44409 -1;37267 -1;41018 -1;41563 -1;45\
    181 -1;41192 -1;41675 -1;45417 -1;45480 -1;42078 -1;45642 -1;42928 -1;45744 -1;45787 -1;45\
    858 -1;45930 -1;46014 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12864 B14976.171;25878 B14976.229;28603 B14976.176;29209 B14976.206;33448 B14976.177;32649 B14\
    976.221;35355 B14976.178;38915 B14976.207;39522 B14976.179;33141 B14976.230;38402 B14976.184;3\
    6003 B14976.210;39952 B14976.185;43926 B14976.223;44055 B14976.186;44318 B14976.211;44409 B149\
    76.187;37267 B14976.231;41018 B14976.192;41563 B14976.214;45181 B14976.193;41192 B14976.225;41\
    675 B14976.194;45417 B14976.215;45480 B14976.195;42078 B14976.242;45642 B14976.200;42928 B1497\
    6.218;45744 B14976.201;45787 B14976.240;45858 B14976.202;45930 B14976.219;46014 B14976.203"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12861 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1476995) 67108864, degreeTerms% "12861 1;1\
    2863 -1;25904 -1;28608 -1;29213 -1;33451 -1;32668 -1;35357 -1;38917 -1;39524 -1;33141 -1;3\
    8402 -1;36003 -1;39952 -1;43926 -1;44055 -1;44318 -1;44409 -1;37309 -1;41022 -1;41565 -1;4\
    5183 -1;41222 -1;41678 -1;45418 -1;45481 -1;42078 -1;45642 -1;42928 -1;45744 -1;45787 -1;4\
    5858 -1;45930 -1;46014 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12863 B14976.171;25904 B14976.236;28608 B14976.180;29213 B14976.208;33451 B14976.181;32668 B14\
    976.222;35357 B14976.182;38917 B14976.209;39524 B14976.183;33141 B14976.230;38402 B14976.184;3\
    6003 B14976.210;39952 B14976.185;43926 B14976.223;44055 B14976.186;44318 B14976.211;44409 B149\
    76.187;37309 B14976.234;41022 B14976.196;41565 B14976.216;45183 B14976.197;41222 B14976.226;41\
    678 B14976.198;45418 B14976.217;45481 B14976.199;42078 B14976.242;45642 B14976.200;42928 B1497\
    6.218;45744 B14976.201;45787 B14976.240;45858 B14976.202;45930 B14976.219;46014 B14976.203"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12861 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-258187) 16777216, degreeTerms% "12861 1;12\
    862 -1;30446 -1;32393 -1;38462 -1;44829 -1;32861 -1;35515 -1;44898 -1;44979 -1;37267 -1;41\
    018 -1;41563 -1;45181 -1;41192 -1;41675 -1;45417 -1;45480 -1;37309 -1;41022 -1;41565 -1;45\
    183 -1;41222 -1;41678 -1;45418 -1;45481 -1;42078 -1;45642 -1;42928 -1;45744 -1;45787 -1;45\
    858 -1;45930 -1;46014 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12862 B14976.171;30446 B14976.233;32393 B14976.188;38462 B14976.212;44829 B14976.189;32861 B14\
    976.224;35515 B14976.190;44898 B14976.241;44979 B14976.191;37267 B14976.231;41018 B14976.192;4\
    1563 B14976.214;45181 B14976.193;41192 B14976.225;41675 B14976.194;45417 B14976.215;45480 B149\
    76.195;37309 B14976.234;41022 B14976.196;41565 B14976.216;45183 B14976.197;41222 B14976.226;41\
    678 B14976.198;45418 B14976.217;45481 B14976.199;42078 B14976.242;45642 B14976.200;42928 B1497\
    6.218;45744 B14976.201;45787 B14976.240;45858 B14976.202;45930 B14976.219;46014 B14976.203"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12868 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-766571) 67108864, degreeTerms% "12868 1;12873 \
    -1;22364 -1;23809 -1;25488 -1;32909 -1;28604 -2;33449 -2;35358 -2;39526 -2;38401 -1;39950 -1;4\
    4056 -1;44410 -1;32395 -1;44830 -1;35520 -1;44982 -1;41020 -2;45182 -2;41680 -2;45482 -2;4564\
    3 -1;45745 -1;45859 -1;46015 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12873 B14976.171;22364 B14976.172;23809 B14976.173;25488 B14976.174;32909 B14976.175;28604 B14\
    976.176;33449 B14976.177;35358 B14976.178;39526 B14976.179;28604 B14976.180;33449 B14976.181;3\
    5358 B14976.182;39526 B14976.183;38401 B14976.184;39950 B14976.185;44056 B14976.186;44410 B149\
    76.187;32395 B14976.188;44830 B14976.189;35520 B14976.190;44982 B14976.191;41020 B14976.192;45\
    182 B14976.193;41680 B14976.194;45482 B14976.195;41020 B14976.196;45182 B14976.197;41680 B1497\
    6.198;45482 B14976.199;45643 B14976.200;45745 B14976.201;45859 B14976.202;46015 B14976.203"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12868 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-357373) 67108864, degreeTerms% "12868 1;12872 \
    -1;22922 -1;23809 -1;31357 -1;32909 -1;29208 -2;33449 -2;38916 -2;39526 -2;36001 -1;39950 -1;4\
    4317 -1;44410 -1;38460 -1;44830 -1;44909 -1;44982 -1;41551 -2;45182 -2;45419 -2;45482 -2;4292\
    5 -1;45745 -1;45931 -1;46015 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12872 B14976.171;22922 B14976.204;23809 B14976.173;31357 B14976.205;32909 B14976.175;29208 B14\
    976.206;33449 B14976.177;38916 B14976.237;39526 B14976.179;29208 B14976.208;33449 B14976.181;3\
    8916 B14976.238;39526 B14976.183;36001 B14976.210;39950 B14976.185;44317 B14976.239;44410 B149\
    76.187;38460 B14976.212;44830 B14976.189;44909 B14976.213;44982 B14976.191;41551 B14976.243;45\
    182 B14976.193;45419 B14976.215;45482 B14976.195;41551 B14976.244;45182 B14976.197;45419 B1497\
    6.217;45482 B14976.199;42925 B14976.218;45745 B14976.201;45931 B14976.219;46015 B14976.203"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12868 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-24295) 8388608, degreeTerms% "12868 1;1287\
    1 -1;24352 -1;25488 -1;31357 -1;32909 -1;32689 -2;35358 -2;38916 -2;39526 -2;43928 -1;4405\
    6 -1;44317 -1;44410 -1;32898 -1;35520 -1;44909 -1;44982 -1;41246 -2;41680 -2;45419 -2;4548\
    2 -2;45804 -1;45859 -1;45931 -1;46015 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12871 B14976.171;24352 B14976.220;25488 B14976.174;31357 B14976.205;32909 B14976.175;32689 B14\
    976.221;35358 B14976.178;38916 B14976.237;39526 B14976.179;32689 B14976.222;35358 B14976.182;3\
    8916 B14976.238;39526 B14976.183;43928 B14976.223;44056 B14976.186;44317 B14976.239;44410 B149\
    76.187;32898 B14976.224;35520 B14976.190;44909 B14976.213;44982 B14976.191;41246 B14976.225;41\
    680 B14976.194;45419 B14976.215;45482 B14976.195;41246 B14976.226;41680 B14976.198;45419 B1497\
    6.217;45482 B14976.199;45804 B14976.227;45859 B14976.202;45931 B14976.219;46015 B14976.203"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12868 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (65507) 33554432, degreeTerms% "12868 1;1287\
    0 -1;25886 -1;28604 -1;29208 -1;33449 -1;32689 -1;35358 -1;38916 -1;39526 -1;33123 -1;3840\
    1 -1;36001 -1;39950 -1;43928 -1;44056 -1;44317 -1;44410 -1;37276 -1;41020 -1;41551 -1;4518\
    2 -1;41246 -1;41680 -1;45419 -1;45482 -1;42062 -1;45643 -1;42925 -1;45745 -1;45804 -1;4585\
    9 -1;45931 -1;46015 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12870 B14976.228;25886 B14976.229;28604 B14976.176;29208 B14976.206;33449 B14976.177;32689 B14\
    976.221;35358 B14976.178;38916 B14976.237;39526 B14976.179;33123 B14976.230;38401 B14976.184;3\
    6001 B14976.210;39950 B14976.185;43928 B14976.223;44056 B14976.186;44317 B14976.239;44410 B149\
    76.187;37276 B14976.231;41020 B14976.192;41551 B14976.243;45182 B14976.193;41246 B14976.225;41\
    680 B14976.194;45419 B14976.215;45482 B14976.195;42062 B14976.232;45643 B14976.200;42925 B1497\
    6.218;45745 B14976.201;45804 B14976.227;45859 B14976.202;45931 B14976.219;46015 B14976.203"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15152


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12868 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (65507) 33554432, degreeTerms% "12868 1;1287\
    0 -1;25886 -1;28604 -1;29208 -1;33449 -1;32689 -1;35358 -1;38916 -1;39526 -1;33123 -1;3840\
    1 -1;36001 -1;39950 -1;43928 -1;44056 -1;44317 -1;44410 -1;37276 -1;41020 -1;41551 -1;4518\
    2 -1;41246 -1;41680 -1;45419 -1;45482 -1;42062 -1;45643 -1;42925 -1;45745 -1;45804 -1;4585\
    9 -1;45931 -1;46015 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12870 B14976.228;25886 B14976.229;28604 B14976.176;29208 B14976.206;33449 B14976.177;32689 B14\
    976.221;35358 B14976.178;38916 B14976.237;39526 B14976.179;33123 B14976.230;38401 B14976.184;3\
    6001 B14976.210;39950 B14976.185;43928 B14976.223;44056 B14976.186;44317 B14976.239;44410 B149\
    76.187;37276 B14976.231;41020 B14976.192;41551 B14976.243;45182 B14976.193;41246 B14976.225;41\
    680 B14976.194;45419 B14976.215;45482 B14976.195;42062 B14976.232;45643 B14976.200;42925 B1497\
    6.218;45745 B14976.201;45804 B14976.227;45859 B14976.202;45931 B14976.219;46015 B14976.203"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12868 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (331289) 67108864, degreeTerms% "12868 1;1286\
    9 -1;30448 -1;32395 -1;38460 -1;44830 -1;32898 -1;35520 -1;44909 -1;44982 -1;37276 -2;4102\
    0 -2;41551 -2;45182 -2;41246 -2;41680 -2;45419 -2;45482 -2;42062 -1;45643 -1;42925 -1;4574\
    5 -1;45804 -1;45859 -1;45931 -1;46015 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12869 B14976.171;30448 B14976.233;32395 B14976.188;38460 B14976.212;44830 B14976.189;32898 B14\
    976.224;35520 B14976.190;44909 B14976.213;44982 B14976.191;37276 B14976.231;41020 B14976.192;4\
    1551 B14976.243;45182 B14976.193;41246 B14976.225;41680 B14976.194;45419 B14976.215;45482 B149\
    76.195;37276 B14976.234;41020 B14976.196;41551 B14976.244;45182 B14976.197;41246 B14976.226;41\
    680 B14976.198;45419 B14976.217;45482 B14976.199;42062 B14976.232;45643 B14976.200;42925 B1497\
    6.218;45745 B14976.201;45804 B14976.227;45859 B14976.202;45931 B14976.219;46015 B14976.203"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12874 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1407981) 67108864, degreeTerms% "12874 1;12\
    880 -1;22365 -1;23810 -1;25489 -1;32910 -1;28588 -1;33452 -1;35343 -1;39527 -1;28609 -1;33\
    463 -1;35367 -1;39550 -1;38404 -1;39977 -1;44057 -1;44421 -1;32379 -1;44840 -1;35505 -1;44\
    966 -1;40992 -1;45196 -1;41637 -1;45483 -1;41034 -1;45207 -1;41683 -1;45495 -1;45644 -1;45\
    746 -1;45860 -1;46016 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12880 B14976.171;22365 B14976.172;23810 B14976.173;25489 B14976.174;32910 B14976.175;28588 B14\
    976.176;33452 B14976.177;35343 B14976.178;39527 B14976.179;28609 B14976.180;33463 B14976.181;3\
    5367 B14976.182;39550 B14976.183;38404 B14976.184;39977 B14976.185;44057 B14976.186;44421 B149\
    76.187;32379 B14976.188;44840 B14976.189;35505 B14976.190;44966 B14976.191;40992 B14976.192;45\
    196 B14976.193;41637 B14976.194;45483 B14976.195;41034 B14976.196;45207 B14976.197;41683 B1497\
    6.198;45495 B14976.199;45644 B14976.200;45746 B14976.201;45860 B14976.202;46016 B14976.203"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12874 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2540545) 67108864, degreeTerms% "12874 1;12\
    879 -1;22942 -1;23810 -1;31365 -1;32910 -1;29241 -1;33452 -1;38918 -1;39527 -1;29263 -1;33\
    463 -1;38929 -1;39550 -1;36022 -1;39977 -1;44319 -1;44421 -1;38488 -1;44840 -1;44893 -1;44\
    966 -1;41558 -1;45196 -1;45407 -1;45483 -1;41582 -1;45207 -1;45420 -1;45495 -1;42940 -1;45\
    746 -1;45932 -1;46016 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12879 B14976.171;22942 B14976.204;23810 B14976.173;31365 B14976.205;32910 B14976.175;29241 B14\
    976.206;33452 B14976.177;38918 B14976.207;39527 B14976.179;29263 B14976.208;33463 B14976.181;3\
    8929 B14976.209;39550 B14976.183;36022 B14976.210;39977 B14976.185;44319 B14976.211;44421 B149\
    76.187;38488 B14976.212;44840 B14976.189;44893 B14976.213;44966 B14976.191;41558 B14976.243;45\
    196 B14976.193;45407 B14976.235;45483 B14976.195;41582 B14976.216;45207 B14976.197;45420 B1497\
    6.217;45495 B14976.199;42940 B14976.218;45746 B14976.201;45932 B14976.219;46016 B14976.203"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12874 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-812461) 33554432, degreeTerms% "12874 1;12878 -\
    1;24353 -1;25489 -1;31365 -1;32910 -1;32680 -1;35343 -1;38918 -1;39527 -1;32705 -1;35367 -1;38\
    929 -1;39550 -1;43930 -1;44057 -1;44319 -1;44421 -1;32893 -1;35505 -1;44893 -1;44966 -1;41228 \
    -1;41637 -1;45407 -1;45483 -1;41249 -1;41683 -1;45420 -1;45495 -1;45805 -1;45860 -1;45932 -1;4\
    6016 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12878 B14976.171;24353 B14976.220;25489 B14976.174;31365 B14976.205;32910 B14976.175;32680 B14\
    976.221;35343 B14976.178;38918 B14976.207;39527 B14976.179;32705 B14976.222;35367 B14976.182;3\
    8929 B14976.209;39550 B14976.183;43930 B14976.223;44057 B14976.186;44319 B14976.211;44421 B149\
    76.187;32893 B14976.224;35505 B14976.190;44893 B14976.213;44966 B14976.191;41228 B14976.225;41\
    637 B14976.194;45407 B14976.235;45483 B14976.195;41249 B14976.226;41683 B14976.198;45420 B1497\
    6.217;45495 B14976.199;45805 B14976.227;45860 B14976.202;45932 B14976.219;46016 B14976.203"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12874 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-448823) 16777216, degreeTerms% "12874 1;12877 -\
    1;25865 -1;28588 -1;29241 -1;33452 -1;32680 -1;35343 -1;38918 -1;39527 -1;33127 -1;38404 -1;36\
    022 -1;39977 -1;43930 -1;44057 -1;44319 -1;44421 -1;37250 -1;40992 -1;41558 -1;45196 -1;41228 \
    -1;41637 -1;45407 -1;45483 -1;42064 -1;45644 -1;42940 -1;45746 -1;45805 -1;45860 -1;45932 -1;4\
    6016 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12877 B14976.171;25865 B14976.229;28588 B14976.176;29241 B14976.206;33452 B14976.177;32680 B14\
    976.221;35343 B14976.178;38918 B14976.207;39527 B14976.179;33127 B14976.230;38404 B14976.184;3\
    6022 B14976.210;39977 B14976.185;43930 B14976.223;44057 B14976.186;44319 B14976.211;44421 B149\
    76.187;37250 B14976.231;40992 B14976.192;41558 B14976.243;45196 B14976.193;41228 B14976.225;41\
    637 B14976.194;45407 B14976.235;45483 B14976.195;42064 B14976.232;45644 B14976.200;42940 B1497\
    6.218;45746 B14976.201;45805 B14976.227;45860 B14976.202;45932 B14976.219;46016 B14976.203"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12874 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1444909) 67108864, degreeTerms% "12874 1;12\
    876 -1;25905 -1;28609 -1;29263 -1;33463 -1;32705 -1;35367 -1;38929 -1;39550 -1;33127 -1;38\
    404 -1;36022 -1;39977 -1;43930 -1;44057 -1;44319 -1;44421 -1;37310 -1;41034 -1;41582 -1;45\
    207 -1;41249 -1;41683 -1;45420 -1;45495 -1;42064 -1;45644 -1;42940 -1;45746 -1;45805 -1;45\
    860 -1;45932 -1;46016 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12876 B14976.171;25905 B14976.236;28609 B14976.180;29263 B14976.208;33463 B14976.181;32705 B14\
    976.222;35367 B14976.182;38929 B14976.209;39550 B14976.183;33127 B14976.230;38404 B14976.184;3\
    6022 B14976.210;39977 B14976.185;43930 B14976.223;44057 B14976.186;44319 B14976.211;44421 B149\
    76.187;37310 B14976.234;41034 B14976.196;41582 B14976.216;45207 B14976.197;41249 B14976.226;41\
    683 B14976.198;45420 B14976.217;45495 B14976.199;42064 B14976.232;45644 B14976.200;42940 B1497\
    6.218;45746 B14976.201;45805 B14976.227;45860 B14976.202;45932 B14976.219;46016 B14976.203"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12874 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-888365) 67108864, degreeTerms% "12874 1;12875 -\
    1;30438 -1;32379 -1;38488 -1;44840 -1;32893 -1;35505 -1;44893 -1;44966 -1;37250 -1;40992 -1;41\
    558 -1;45196 -1;41228 -1;41637 -1;45407 -1;45483 -1;37310 -1;41034 -1;41582 -1;45207 -1;41249 \
    -1;41683 -1;45420 -1;45495 -1;42064 -1;45644 -1;42940 -1;45746 -1;45805 -1;45860 -1;45932 -1;4\
    6016 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12875 B14976.171;30438 B14976.233;32379 B14976.188;38488 B14976.212;44840 B14976.189;32893 B14\
    976.224;35505 B14976.190;44893 B14976.213;44966 B14976.191;37250 B14976.231;40992 B14976.192;4\
    1558 B14976.243;45196 B14976.193;41228 B14976.225;41637 B14976.194;45407 B14976.235;45483 B149\
    76.195;37310 B14976.234;41034 B14976.196;41582 B14976.216;45207 B14976.197;41249 B14976.226;41\
    683 B14976.198;45420 B14976.217;45495 B14976.199;42064 B14976.232;45644 B14976.200;42940 B1497\
    6.218;45746 B14976.201;45805 B14976.227;45860 B14976.202;45932 B14976.219;46016 B14976.203"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12881 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2508841) 67108864, degreeTerms% "12881 1;12886 \
    -1;22366 -1;23811 -1;25490 -1;32911 -1;28590 -2;33453 -2;35346 -2;39529 -2;38405 -1;39978 -1;4\
    4058 -1;44422 -1;32380 -1;44841 -1;35506 -1;44969 -1;40996 -2;45197 -2;41641 -2;45484 -2;4564\
    5 -1;45747 -1;45861 -1;46017 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12886 B14976.171;22366 B14976.172;23811 B14976.173;25490 B14976.174;32911 B14976.175;28590 B14\
    976.176;33453 B14976.177;35346 B14976.178;39529 B14976.179;28590 B14976.180;33453 B14976.181;3\
    5346 B14976.182;39529 B14976.183;38405 B14976.184;39978 B14976.185;44058 B14976.186;44422 B149\
    76.187;32380 B14976.188;44841 B14976.189;35506 B14976.190;44969 B14976.191;40996 B14976.192;45\
    197 B14976.193;41641 B14976.194;45484 B14976.195;40996 B14976.196;45197 B14976.197;41641 B1497\
    6.198;45484 B14976.199;45645 B14976.200;45747 B14976.201;45861 B14976.202;46017 B14976.203"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12881 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1083247) 16777216, degreeTerms% "12881 1;12885 \
    -1;22943 -1;23811 -1;31366 -1;32911 -1;29245 -2;33453 -2;38919 -2;39529 -2;36024 -1;39978 -1;4\
    4320 -1;44422 -1;38490 -1;44841 -1;44896 -1;44969 -1;41566 -2;45197 -2;45410 -2;45484 -2;4294\
    3 -1;45747 -1;45933 -1;46017 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12885 B14976.171;22943 B14976.204;23811 B14976.173;31366 B14976.205;32911 B14976.175;29245 B14\
    976.206;33453 B14976.177;38919 B14976.207;39529 B14976.179;29245 B14976.208;33453 B14976.181;3\
    8919 B14976.209;39529 B14976.183;36024 B14976.210;39978 B14976.185;44320 B14976.211;44422 B149\
    76.187;38490 B14976.212;44841 B14976.189;44896 B14976.213;44969 B14976.191;41566 B14976.243;45\
    197 B14976.193;45410 B14976.235;45484 B14976.195;41566 B14976.244;45197 B14976.197;45410 B1497\
    6.245;45484 B14976.199;42943 B14976.218;45747 B14976.201;45933 B14976.219;46017 B14976.203"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12881 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-357625) 8388608, degreeTerms% "12881 1;12884 -\
    1;24354 -1;25490 -1;31366 -1;32911 -1;32685 -2;35346 -2;38919 -2;39529 -2;43931 -1;44058 -1;44\
    320 -1;44422 -1;32894 -1;35506 -1;44896 -1;44969 -1;41231 -2;41641 -2;45410 -2;45484 -2;45806 \
    -1;45861 -1;45933 -1;46017 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12884 B14976.171;24354 B14976.220;25490 B14976.174;31366 B14976.205;32911 B14976.175;32685 B14\
    976.221;35346 B14976.178;38919 B14976.207;39529 B14976.179;32685 B14976.222;35346 B14976.182;3\
    8919 B14976.209;39529 B14976.183;43931 B14976.223;44058 B14976.186;44320 B14976.211;44422 B149\
    76.187;32894 B14976.224;35506 B14976.190;44896 B14976.213;44969 B14976.191;41231 B14976.225;41\
    641 B14976.194;45410 B14976.235;45484 B14976.195;41231 B14976.226;41641 B14976.198;45410 B1497\
    6.245;45484 B14976.199;45806 B14976.227;45861 B14976.202;45933 B14976.219;46017 B14976.203"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12881 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-885729) 33554432, degreeTerms% "12881 1;12\
    883 -1;25870 -1;28590 -1;29245 -1;33453 -1;32685 -1;35346 -1;38919 -1;39529 -1;33130 -1;38\
    405 -1;36024 -1;39978 -1;43931 -1;44058 -1;44320 -1;44422 -1;37258 -1;40996 -1;41566 -1;45\
    197 -1;41231 -1;41641 -1;45410 -1;45484 -1;42066 -1;45645 -1;42943 -1;45747 -1;45806 -1;45\
    861 -1;45933 -1;46017 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12883 B14976.228;25870 B14976.229;28590 B14976.176;29245 B14976.206;33453 B14976.177;32685 B14\
    976.221;35346 B14976.178;38919 B14976.207;39529 B14976.179;33130 B14976.230;38405 B14976.184;3\
    6024 B14976.210;39978 B14976.185;43931 B14976.223;44058 B14976.186;44320 B14976.211;44422 B149\
    76.187;37258 B14976.231;40996 B14976.192;41566 B14976.243;45197 B14976.193;41231 B14976.225;41\
    641 B14976.194;45410 B14976.235;45484 B14976.195;42066 B14976.232;45645 B14976.200;42943 B1497\
    6.218;45747 B14976.201;45806 B14976.227;45861 B14976.202;45933 B14976.219;46017 B14976.203"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-885729) 33554432, degreeTerms% "12881 1;12\
    883 -1;25870 -1;28590 -1;29245 -1;33453 -1;32685 -1;35346 -1;38919 -1;39529 -1;33130 -1;38\
    405 -1;36024 -1;39978 -1;43931 -1;44058 -1;44320 -1;44422 -1;37258 -1;40996 -1;41566 -1;45\
    197 -1;41231 -1;41641 -1;45410 -1;45484 -1;42066 -1;45645 -1;42943 -1;45747 -1;45806 -1;45\
    861 -1;45933 -1;46017 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12881 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1297379) 33554432, degreeTerms% "12881 1;1\
    2882 -1;30439 -1;32380 -1;38490 -1;44841 -1;32894 -1;35506 -1;44896 -1;44969 -1;37258 -2;4\
    0996 -2;41566 -2;45197 -2;41231 -2;41641 -2;45410 -2;45484 -2;42066 -1;45645 -1;42943 -1;4\
    5747 -1;45806 -1;45861 -1;45933 -1;46017 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12882 B14976.171;30439 B14976.233;32380 B14976.188;38490 B14976.212;44841 B14976.189;32894 B14\
    976.224;35506 B14976.190;44896 B14976.213;44969 B14976.191;37258 B14976.231;40996 B14976.192;4\
    1566 B14976.243;45197 B14976.193;41231 B14976.225;41641 B14976.194;45410 B14976.235;45484 B149\
    76.195;37258 B14976.234;40996 B14976.196;41566 B14976.244;45197 B14976.197;41231 B14976.226;41\
    641 B14976.198;45410 B14976.245;45484 B14976.199;42066 B14976.232;45645 B14976.200;42943 B1497\
    6.218;45747 B14976.201;45806 B14976.227;45861 B14976.202;45933 B14976.219;46017 B14976.203"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12887 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (188989) 67108864, degreeTerms% "12887 1;12893 -\
    1;22367 -1;23812 -1;25491 -1;32913 -1;28591 -1;33455 -1;35345 -1;39530 -1;28610 -1;33465 -1;35\
    361 -1;39551 -1;38407 -1;39980 -1;44059 -1;44423 -1;32371 -1;44832 -1;35499 -1;44968 -1;40993 \
    -1;45198 -1;41638 -1;45485 -1;41007 -1;45208 -1;41653 -1;45496 -1;45646 -1;45748 -1;45862 -1;4\
    6018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12893 B14976.171;22367 B14976.172;23812 B14976.173;25491 B14976.174;32913 B14976.175;28591 B14\
    976.176;33455 B14976.177;35345 B14976.178;39530 B14976.179;28610 B14976.180;33465 B14976.181;3\
    5361 B14976.182;39551 B14976.183;38407 B14976.184;39980 B14976.185;44059 B14976.186;44423 B149\
    76.187;32371 B14976.188;44832 B14976.189;35499 B14976.190;44968 B14976.191;40993 B14976.192;45\
    198 B14976.193;41638 B14976.194;45485 B14976.195;41007 B14976.196;45208 B14976.197;41653 B1497\
    6.198;45496 B14976.199;45646 B14976.200;45748 B14976.201;45862 B14976.202;46018 B14976.203"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12887 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (86161) 67108864, degreeTerms% "12887 1;1289\
    2 -1;22944 -1;23812 -1;31367 -1;32913 -1;29246 -1;33455 -1;38920 -1;39530 -1;29264 -1;3346\
    5 -1;38930 -1;39551 -1;36026 -1;39980 -1;44321 -1;44423 -1;38479 -1;44832 -1;44895 -1;4496\
    8 -1;41564 -1;45198 -1;45409 -1;45485 -1;41584 -1;45208 -1;45421 -1;45496 -1;42946 -1;4574\
    8 -1;45934 -1;46018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12892 B14976.171;22944 B14976.204;23812 B14976.173;31367 B14976.205;32913 B14976.175;29246 B14\
    976.206;33455 B14976.177;38920 B14976.207;39530 B14976.179;29264 B14976.208;33465 B14976.181;3\
    8930 B14976.209;39551 B14976.183;36026 B14976.210;39980 B14976.185;44321 B14976.211;44423 B149\
    76.187;38479 B14976.212;44832 B14976.189;44895 B14976.213;44968 B14976.191;41564 B14976.243;45\
    198 B14976.193;45409 B14976.235;45485 B14976.195;41584 B14976.216;45208 B14976.197;45421 B1497\
    6.245;45496 B14976.199;42946 B14976.218;45748 B14976.201;45934 B14976.219;46018 B14976.203"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15152
end
end

/- ENReplay.Batches.Degree.B0237 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15168


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12887 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-694157) 67108864, degreeTerms% "12887 1;12891 -\
    1;24355 -1;25491 -1;31367 -1;32913 -1;32684 -1;35345 -1;38920 -1;39530 -1;32703 -1;35361 -1;38\
    930 -1;39551 -1;43932 -1;44059 -1;44321 -1;44423 -1;32881 -1;35499 -1;44895 -1;44968 -1;41229 \
    -1;41638 -1;45409 -1;45485 -1;41238 -1;41653 -1;45421 -1;45496 -1;45801 -1;45862 -1;45934 -1;4\
    6018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12891 B15168.0;24355 B15168.1;25491 B15168.2;31367 B15168.3;32913 B15168.4;32684 B15168.5;3534\
    5 B15168.6;38920 B15168.7;39530 B15168.8;32703 B15168.9;35361 B15168.10;38930 B15168.11;39551 \
    B15168.12;43932 B15168.13;44059 B15168.14;44321 B15168.15;44423 B15168.16;32881 B15168.17;3549\
    9 B15168.18;44895 B15168.19;44968 B15168.20;41229 B15168.21;41638 B15168.22;45409 B15168.23;45\
    485 B15168.24;41238 B15168.25;41653 B15168.26;45421 B15168.27;45496 B15168.28;45801 B15168.29;\
    45862 B15168.30;45934 B15168.31;46018 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12887 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1072217) 67108864, degreeTerms% "12887 1;12890 -\
    1;25871 -1;28591 -1;29246 -1;33455 -1;32684 -1;35345 -1;38920 -1;39530 -1;33136 -1;38407 -1;36\
    026 -1;39980 -1;43932 -1;44059 -1;44321 -1;44423 -1;37254 -1;40993 -1;41564 -1;45198 -1;41229 \
    -1;41638 -1;45409 -1;45485 -1;42069 -1;45646 -1;42946 -1;45748 -1;45801 -1;45862 -1;45934 -1;4\
    6018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12890 B15168.0;25871 B15168.33;28591 B15168.34;29246 B15168.35;33455 B15168.36;32684 B151\
      68.5;35345 B15168.6;38920 B15168.7;39530 B15168.8;33136 B15168.37;38407 B15168.38;36026 \
      B15168.39;39980 B15168.40;43932 B15168.13;44059 B15168.14;44321 B15168.15;44423 B15168.1\
      6;37254 B15168.41;40993 B15168.42;41564 B15168.43;45198 B15168.44;41229 B15168.21;41638 \
      B15168.22;45409 B15168.23;45485 B15168.24;42069 B15168.45;45646 B15168.46;42946 B15168.4\
      7;45748 B15168.48;45801 B15168.29;45862 B15168.30;45934 B15168.31;46018 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12887 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (616651) 33554432, degreeTerms% "12887 1;1288\
    9 -1;25906 -1;28610 -1;29264 -1;33465 -1;32703 -1;35361 -1;38930 -1;39551 -1;33136 -1;3840\
    7 -1;36026 -1;39980 -1;43932 -1;44059 -1;44321 -1;44423 -1;37292 -1;41007 -1;41584 -1;4520\
    8 -1;41238 -1;41653 -1;45421 -1;45496 -1;42069 -1;45646 -1;42946 -1;45748 -1;45801 -1;4586\
    2 -1;45934 -1;46018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12889 B15168.0;25906 B15168.49;28610 B15168.50;29264 B15168.51;33465 B15168.52;32703 B15168.9;\
    35361 B15168.10;38930 B15168.11;39551 B15168.12;33136 B15168.37;38407 B15168.38;36026 B15168.3\
    9;39980 B15168.40;43932 B15168.13;44059 B15168.14;44321 B15168.15;44423 B15168.16;37292 B15168\
    .53;41007 B15168.54;41584 B15168.55;45208 B15168.56;41238 B15168.25;41653 B15168.26;45421 B151\
    68.27;45496 B15168.28;42069 B15168.45;45646 B15168.46;42946 B15168.47;45748 B15168.48;45801 B1\
    5168.29;45862 B15168.30;45934 B15168.31;46018 B15168.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12887 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (615925) 33554432, degreeTerms% "12887 1;1288\
    8 -1;30420 -1;32371 -1;38479 -1;44832 -1;32881 -1;35499 -1;44895 -1;44968 -1;37254 -1;4099\
    3 -1;41564 -1;45198 -1;41229 -1;41638 -1;45409 -1;45485 -1;37292 -1;41007 -1;41584 -1;4520\
    8 -1;41238 -1;41653 -1;45421 -1;45496 -1;42069 -1;45646 -1;42946 -1;45748 -1;45801 -1;4586\
    2 -1;45934 -1;46018 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12888 B15168.0;30420 B15168.57;32371 B15168.58;38479 B15168.59;44832 B15168.60;32881 B151\
      68.17;35499 B15168.18;44895 B15168.19;44968 B15168.20;37254 B15168.41;40993 B15168.42;41\
      564 B15168.43;45198 B15168.44;41229 B15168.21;41638 B15168.22;45409 B15168.23;45485 B151\
      68.24;37292 B15168.53;41007 B15168.54;41584 B15168.55;45208 B15168.56;41238 B15168.25;41\
      653 B15168.26;45421 B15168.27;45496 B15168.28;42069 B15168.45;45646 B15168.46;42946 B151\
      68.47;45748 B15168.48;45801 B15168.29;45862 B15168.30;45934 B15168.31;46018 B15168.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12894 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-70285) 4194304, degreeTerms% "12894 1;1290\
    0 -1;22369 -1;23813 -1;25493 -1;32914 -1;28596 -1;33456 -1;35348 -1;39531 -1;28615 -1;3346\
    6 -1;35370 -1;39552 -1;38408 -1;39964 -1;44060 -1;44425 -1;32387 -1;44843 -1;35510 -1;4497\
    1 -1;41000 -1;45200 -1;41644 -1;45490 -1;41038 -1;45210 -1;41686 -1;45501 -1;45650 -1;4575\
    2 -1;45863 -1;46019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12900 B15168.0;22369 B15168.61;23813 B15168.62;25493 B15168.2;32914 B15168.4;28596 B15168\
      .34;33456 B15168.36;35348 B15168.6;39531 B15168.8;28615 B15168.50;33466 B15168.52;35370 \
      B15168.10;39552 B15168.12;38408 B15168.38;39964 B15168.40;44060 B15168.14;44425 B15168.1\
      6;32387 B15168.58;44843 B15168.60;35510 B15168.18;44971 B15168.20;41000 B15168.42;45200 \
      B15168.44;41644 B15168.22;45490 B15168.24;41038 B15168.54;45210 B15168.56;41686 B15168.2\
      6;45501 B15168.28;45650 B15168.46;45752 B15168.48;45863 B15168.30;46019 B15168.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12894 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1369129) 67108864, degreeTerms% "12894 1;12\
    899 -1;22927 -1;23813 -1;31355 -1;32914 -1;29217 -1;33456 -1;38921 -1;39531 -1;29221 -1;33\
    466 -1;38922 -1;39552 -1;36014 -1;39964 -1;44322 -1;44425 -1;38468 -1;44843 -1;44898 -1;44\
    971 -1;41562 -1;45200 -1;45413 -1;45490 -1;41578 -1;45210 -1;45426 -1;45501 -1;42933 -1;45\
    752 -1;45935 -1;46019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12899 B15168.0;22927 B15168.63;23813 B15168.62;31355 B15168.64;32914 B15168.4;29217 B15168.35;\
    33456 B15168.36;38921 B15168.7;39531 B15168.8;29221 B15168.51;33466 B15168.52;38922 B15168.65;\
    39552 B15168.12;36014 B15168.39;39964 B15168.40;44322 B15168.15;44425 B15168.16;38468 B15168.5\
    9;44843 B15168.60;44898 B15168.19;44971 B15168.20;41562 B15168.43;45200 B15168.44;45413 B15168\
    .23;45490 B15168.24;41578 B15168.55;45210 B15168.56;45426 B15168.66;45501 B15168.28;42933 B151\
    68.47;45752 B15168.48;45935 B15168.31;46019 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12894 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1522339) 67108864, degreeTerms% "12894 1;12\
    898 -1;24329 -1;25493 -1;31355 -1;32914 -1;32656 -1;35348 -1;38921 -1;39531 -1;32661 -1;35\
    370 -1;38922 -1;39552 -1;43933 -1;44060 -1;44322 -1;44425 -1;32868 -1;35510 -1;44898 -1;44\
    971 -1;41211 -1;41644 -1;45413 -1;45490 -1;41214 -1;41686 -1;45426 -1;45501 -1;45795 -1;45\
    863 -1;45935 -1;46019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12898 B15168.0;24329 B15168.1;25493 B15168.2;31355 B15168.64;32914 B15168.4;32656 B15168.5;353\
    48 B15168.6;38921 B15168.7;39531 B15168.8;32661 B15168.9;35370 B15168.10;38922 B15168.65;3955\
    2 B15168.12;43933 B15168.13;44060 B15168.14;44322 B15168.15;44425 B15168.16;32868 B15168.17;35\
    510 B15168.18;44898 B15168.19;44971 B15168.20;41211 B15168.21;41644 B15168.22;45413 B15168.23;\
    45490 B15168.24;41214 B15168.25;41686 B15168.26;45426 B15168.66;45501 B15168.28;45795 B15168.2\
    9;45863 B15168.30;45935 B15168.31;46019 B15168.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12894 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1291319) 67108864, degreeTerms% "12894 1;12\
    897 -1;25872 -1;28596 -1;29217 -1;33456 -1;32656 -1;35348 -1;38921 -1;39531 -1;33135 -1;38\
    408 -1;36014 -1;39964 -1;43933 -1;44060 -1;44322 -1;44425 -1;37259 -1;41000 -1;41562 -1;45\
    200 -1;41211 -1;41644 -1;45413 -1;45490 -1;42070 -1;45650 -1;42933 -1;45752 -1;45795 -1;45\
    863 -1;45935 -1;46019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12897 B15168.0;25872 B15168.33;28596 B15168.34;29217 B15168.35;33456 B15168.36;32656 B151\
      68.5;35348 B15168.6;38921 B15168.7;39531 B15168.8;33135 B15168.37;38408 B15168.38;36014 \
      B15168.39;39964 B15168.40;43933 B15168.13;44060 B15168.14;44322 B15168.15;44425 B15168.1\
      6;37259 B15168.41;41000 B15168.42;41562 B15168.43;45200 B15168.44;41211 B15168.21;41644 \
      B15168.22;45413 B15168.23;45490 B15168.24;42070 B15168.67;45650 B15168.46;42933 B15168.4\
      7;45752 B15168.48;45795 B15168.29;45863 B15168.30;45935 B15168.31;46019 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12894 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1448161) 67108864, degreeTerms% "12894 1;12\
    896 -1;25907 -1;28615 -1;29221 -1;33466 -1;32661 -1;35370 -1;38922 -1;39552 -1;33135 -1;38\
    408 -1;36014 -1;39964 -1;43933 -1;44060 -1;44322 -1;44425 -1;37311 -1;41038 -1;41578 -1;45\
    210 -1;41214 -1;41686 -1;45426 -1;45501 -1;42070 -1;45650 -1;42933 -1;45752 -1;45795 -1;45\
    863 -1;45935 -1;46019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12896 B15168.0;25907 B15168.49;28615 B15168.50;29221 B15168.51;33466 B15168.52;32661 B15168.9;\
    35370 B15168.10;38922 B15168.65;39552 B15168.12;33135 B15168.37;38408 B15168.38;36014 B15168.3\
    9;39964 B15168.40;43933 B15168.13;44060 B15168.14;44322 B15168.15;44425 B15168.16;37311 B15168\
    .53;41038 B15168.54;41578 B15168.55;45210 B15168.56;41214 B15168.25;41686 B15168.26;45426 B151\
    68.66;45501 B15168.28;42070 B15168.67;45650 B15168.46;42933 B15168.47;45752 B15168.48;45795 B1\
    5168.29;45863 B15168.30;45935 B15168.31;46019 B15168.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12894 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1198283) 67108864, degreeTerms% "12894 1;12\
    895 -1;30443 -1;32387 -1;38468 -1;44843 -1;32868 -1;35510 -1;44898 -1;44971 -1;37259 -1;41\
    000 -1;41562 -1;45200 -1;41211 -1;41644 -1;45413 -1;45490 -1;37311 -1;41038 -1;41578 -1;45\
    210 -1;41214 -1;41686 -1;45426 -1;45501 -1;42070 -1;45650 -1;42933 -1;45752 -1;45795 -1;45\
    863 -1;45935 -1;46019 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12895 B15168.0;30443 B15168.57;32387 B15168.58;38468 B15168.59;44843 B15168.60;32868 B151\
      68.17;35510 B15168.18;44898 B15168.19;44971 B15168.20;37259 B15168.41;41000 B15168.42;41\
      562 B15168.43;45200 B15168.44;41211 B15168.21;41644 B15168.22;45413 B15168.23;45490 B151\
      68.24;37311 B15168.53;41038 B15168.54;41578 B15168.55;45210 B15168.56;41214 B15168.25;41\
      686 B15168.26;45426 B15168.66;45501 B15168.28;42070 B15168.67;45650 B15168.46;42933 B151\
      68.47;45752 B15168.48;45795 B15168.29;45863 B15168.30;45935 B15168.31;46019 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12901 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-78335) 67108864, degreeTerms% "12901 1;12907 -\
    1;22370 -1;23814 -1;25497 -1;32916 -1;28597 -1;33458 -1;35351 -1;39533 -1;28616 -1;33468 -1;35\
    375 -1;39554 -1;38409 -1;39971 -1;44061 -1;44426 -1;32383 -1;44842 -1;35511 -1;44975 -1;41002 \
    -1;45201 -1;41649 -1;45491 -1;41040 -1;45211 -1;41691 -1;45502 -1;45651 -1;45753 -1;45864 -1;4\
    6020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12907 B15168.0;22370 B15168.61;23814 B15168.62;25497 B15168.2;32916 B15168.4;28597 B15168\
      .34;33458 B15168.36;35351 B15168.6;39533 B15168.8;28616 B15168.50;33468 B15168.52;35375 \
      B15168.10;39554 B15168.12;38409 B15168.38;39971 B15168.40;44061 B15168.14;44426 B15168.1\
      6;32383 B15168.58;44842 B15168.60;35511 B15168.18;44975 B15168.20;41002 B15168.42;45201 \
      B15168.44;41649 B15168.22;45491 B15168.24;41040 B15168.54;45211 B15168.56;41691 B15168.2\
      6;45502 B15168.28;45651 B15168.46;45753 B15168.48;45864 B15168.30;46020 B15168.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12901 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (44369) 33554432, degreeTerms% "12901 1;1290\
    6 -1;22933 -1;23814 -1;31362 -1;32916 -1;29226 -1;33458 -1;38923 -1;39533 -1;29230 -1;3346\
    8 -1;38932 -1;39554 -1;36008 -1;39971 -1;44323 -1;44426 -1;38453 -1;44842 -1;44903 -1;4497\
    5 -1;41551 -1;45201 -1;45419 -1;45491 -1;41554 -1;45211 -1;45427 -1;45502 -1;42919 -1;4575\
    3 -1;45936 -1;46020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12906 B15168.0;22933 B15168.63;23814 B15168.62;31362 B15168.64;32916 B15168.4;29226 B15168.35;\
    33458 B15168.36;38923 B15168.7;39533 B15168.8;29230 B15168.51;33468 B15168.52;38932 B15168.11;\
    39554 B15168.12;36008 B15168.39;39971 B15168.40;44323 B15168.15;44426 B15168.16;38453 B15168.5\
    9;44842 B15168.60;44903 B15168.19;44975 B15168.20;41551 B15168.68;45201 B15168.44;45419 B15168\
    .23;45491 B15168.24;41554 B15168.55;45211 B15168.56;45427 B15168.66;45502 B15168.28;42919 B151\
    68.47;45753 B15168.48;45936 B15168.31;46020 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12901 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (319151) 33554432, degreeTerms% "12901 1;12905 -\
    1;24356 -1;25497 -1;31362 -1;32916 -1;32686 -1;35351 -1;38923 -1;39533 -1;32706 -1;35375 -1;38\
    932 -1;39554 -1;43934 -1;44061 -1;44323 -1;44426 -1;32886 -1;35511 -1;44903 -1;44975 -1;41235 \
    -1;41649 -1;45419 -1;45491 -1;41253 -1;41691 -1;45427 -1;45502 -1;45807 -1;45864 -1;45936 -1;4\
    6020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12905 B15168.0;24356 B15168.1;25497 B15168.2;31362 B15168.64;32916 B15168.4;32686 B15168.5;353\
    51 B15168.6;38923 B15168.7;39533 B15168.8;32706 B15168.9;35375 B15168.10;38932 B15168.11;3955\
    4 B15168.12;43934 B15168.13;44061 B15168.14;44323 B15168.15;44426 B15168.16;32886 B15168.17;35\
    511 B15168.18;44903 B15168.19;44975 B15168.20;41235 B15168.21;41649 B15168.22;45419 B15168.23;\
    45491 B15168.24;41253 B15168.25;41691 B15168.26;45427 B15168.66;45502 B15168.28;45807 B15168.6\
    9;45864 B15168.30;45936 B15168.31;46020 B15168.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12901 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-31939) 2097152, degreeTerms% "12901 1;1290\
    4 -1;25873 -1;28597 -1;29226 -1;33458 -1;32686 -1;35351 -1;38923 -1;39533 -1;33134 -1;3840\
    9 -1;36008 -1;39971 -1;43934 -1;44061 -1;44323 -1;44426 -1;37255 -1;41002 -1;41551 -1;4520\
    1 -1;41235 -1;41649 -1;45419 -1;45491 -1;42068 -1;45651 -1;42919 -1;45753 -1;45807 -1;4586\
    4 -1;45936 -1;46020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12904 B15168.0;25873 B15168.33;28597 B15168.34;29226 B15168.35;33458 B15168.36;32686 B151\
      68.5;35351 B15168.6;38923 B15168.7;39533 B15168.8;33134 B15168.37;38409 B15168.38;36008 \
      B15168.39;39971 B15168.40;43934 B15168.13;44061 B15168.14;44323 B15168.15;44426 B15168.1\
      6;37255 B15168.41;41002 B15168.42;41551 B15168.68;45201 B15168.44;41235 B15168.21;41649 \
      B15168.22;45419 B15168.23;45491 B15168.24;42068 B15168.67;45651 B15168.46;42919 B15168.4\
      7;45753 B15168.48;45807 B15168.69;45864 B15168.30;45936 B15168.31;46020 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12901 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-894999) 67108864, degreeTerms% "12901 1;12\
    903 -1;25908 -1;28616 -1;29230 -1;33468 -1;32706 -1;35375 -1;38932 -1;39554 -1;33134 -1;38\
    409 -1;36008 -1;39971 -1;43934 -1;44061 -1;44323 -1;44426 -1;37298 -1;41040 -1;41554 -1;45\
    211 -1;41253 -1;41691 -1;45427 -1;45502 -1;42068 -1;45651 -1;42919 -1;45753 -1;45807 -1;45\
    864 -1;45936 -1;46020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12903 B15168.0;25908 B15168.49;28616 B15168.50;29230 B15168.51;33468 B15168.52;32706 B15168.9;\
    35375 B15168.10;38932 B15168.11;39554 B15168.12;33134 B15168.37;38409 B15168.38;36008 B15168.3\
    9;39971 B15168.40;43934 B15168.13;44061 B15168.14;44323 B15168.15;44426 B15168.16;37298 B15168\
    .53;41040 B15168.54;41554 B15168.55;45211 B15168.56;41253 B15168.25;41691 B15168.26;45427 B151\
    68.66;45502 B15168.28;42068 B15168.67;45651 B15168.46;42919 B15168.47;45753 B15168.48;45807 B1\
    5168.69;45864 B15168.30;45936 B15168.31;46020 B15168.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12901 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-169257) 8388608, degreeTerms% "12901 1;12902 -\
    1;30427 -1;32383 -1;38453 -1;44842 -1;32886 -1;35511 -1;44903 -1;44975 -1;37255 -1;41002 -1;41\
    551 -1;45201 -1;41235 -1;41649 -1;45419 -1;45491 -1;37298 -1;41040 -1;41554 -1;45211 -1;41253 \
    -1;41691 -1;45427 -1;45502 -1;42068 -1;45651 -1;42919 -1;45753 -1;45807 -1;45864 -1;45936 -1;4\
    6020 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12902 B15168.0;30427 B15168.57;32383 B15168.58;38453 B15168.59;44842 B15168.60;32886 B151\
      68.17;35511 B15168.18;44903 B15168.19;44975 B15168.20;37255 B15168.41;41002 B15168.42;41\
      551 B15168.68;45201 B15168.44;41235 B15168.21;41649 B15168.22;45419 B15168.23;45491 B151\
      68.24;37298 B15168.53;41040 B15168.54;41554 B15168.55;45211 B15168.56;41253 B15168.25;41\
      691 B15168.26;45427 B15168.66;45502 B15168.28;42068 B15168.67;45651 B15168.46;42919 B151\
      68.47;45753 B15168.48;45807 B15168.69;45864 B15168.30;45936 B15168.31;46020 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15184


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12908 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1406387) 67108864, degreeTerms% "12908 1;12\
    914 -1;22371 -1;23815 -1;25494 -1;32917 -1;28593 -1;33459 -1;35347 -1;39534 -1;28617 -1;33\
    472 -1;35371 -1;39557 -1;38411 -1;39983 -1;44062 -1;44430 -1;32385 -1;44845 -1;35508 -1;44\
    970 -1;40997 -1;45204 -1;41642 -1;45492 -1;41039 -1;45216 -1;41687 -1;45504 -1;45652 -1;45\
    754 -1;45865 -1;46021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12914 B15168.0;22371 B15168.61;23815 B15168.62;25494 B15168.2;32917 B15168.4;28593 B15168\
      .34;33459 B15168.36;35347 B15168.6;39534 B15168.8;28617 B15168.50;33472 B15168.52;35371 \
      B15168.10;39557 B15168.12;38411 B15168.38;39983 B15168.40;44062 B15168.14;44430 B15168.1\
      6;32385 B15168.58;44845 B15168.60;35508 B15168.18;44970 B15168.20;40997 B15168.42;45204 \
      B15168.44;41642 B15168.22;45492 B15168.24;41039 B15168.54;45216 B15168.56;41687 B15168.2\
      6;45504 B15168.28;45652 B15168.46;45754 B15168.48;45865 B15168.30;46021 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12908 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2093439) 67108864, degreeTerms% "12908 1;12\
    913 -1;22946 -1;23815 -1;31368 -1;32917 -1;29243 -1;33459 -1;38924 -1;39534 -1;29265 -1;33\
    472 -1;38935 -1;39557 -1;36023 -1;39983 -1;44325 -1;44430 -1;38489 -1;44845 -1;44897 -1;44\
    970 -1;41559 -1;45204 -1;45411 -1;45492 -1;41583 -1;45216 -1;45429 -1;45504 -1;42942 -1;45\
    754 -1;45937 -1;46021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12913 B15168.0;22946 B15168.63;23815 B15168.62;31368 B15168.3;32917 B15168.4;29243 B15168\
      .35;33459 B15168.36;38924 B15168.7;39534 B15168.8;29265 B15168.51;33472 B15168.52;38935 \
      B15168.11;39557 B15168.12;36023 B15168.39;39983 B15168.40;44325 B15168.15;44430 B15168.1\
      6;38489 B15168.59;44845 B15168.60;44897 B15168.19;44970 B15168.20;41559 B15168.43;45204 \
      B15168.44;45411 B15168.23;45492 B15168.24;41583 B15168.55;45216 B15168.56;45429 B15168.6\
      6;45504 B15168.28;42942 B15168.47;45754 B15168.48;45937 B15168.31;46021 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12908 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1244271) 67108864, degreeTerms% "12908 1;12\
    912 -1;24337 -1;25494 -1;31368 -1;32917 -1;32646 -1;35347 -1;38924 -1;39534 -1;32670 -1;35\
    371 -1;38935 -1;39557 -1;43935 -1;44062 -1;44325 -1;44430 -1;32859 -1;35508 -1;44897 -1;44\
    970 -1;41190 -1;41642 -1;45411 -1;45492 -1;41223 -1;41687 -1;45429 -1;45504 -1;45785 -1;45\
    865 -1;45937 -1;46021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12912 B15168.0;24337 B15168.1;25494 B15168.2;31368 B15168.3;32917 B15168.4;32646 B15168.5;3534\
    7 B15168.6;38924 B15168.7;39534 B15168.8;32670 B15168.9;35371 B15168.10;38935 B15168.11;39557 \
    B15168.12;43935 B15168.13;44062 B15168.14;44325 B15168.15;44430 B15168.16;32859 B15168.17;3550\
    8 B15168.18;44897 B15168.19;44970 B15168.20;41190 B15168.21;41642 B15168.22;45411 B15168.23;45\
    492 B15168.24;41223 B15168.25;41687 B15168.26;45429 B15168.66;45504 B15168.28;45785 B15168.29;\
    45865 B15168.30;45937 B15168.31;46021 B15168.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12908 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1096781) 67108864, degreeTerms% "12908 1;12\
    911 -1;25866 -1;28593 -1;29243 -1;33459 -1;32646 -1;35347 -1;38924 -1;39534 -1;33128 -1;38\
    411 -1;36023 -1;39983 -1;43935 -1;44062 -1;44325 -1;44430 -1;37251 -1;40997 -1;41559 -1;45\
    204 -1;41190 -1;41642 -1;45411 -1;45492 -1;42065 -1;45652 -1;42942 -1;45754 -1;45785 -1;45\
    865 -1;45937 -1;46021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12911 B15168.0;25866 B15168.33;28593 B15168.34;29243 B15168.35;33459 B15168.36;32646 B151\
      68.5;35347 B15168.6;38924 B15168.7;39534 B15168.8;33128 B15168.37;38411 B15168.38;36023 \
      B15168.39;39983 B15168.40;43935 B15168.13;44062 B15168.14;44325 B15168.15;44430 B15168.1\
      6;37251 B15168.41;40997 B15168.42;41559 B15168.43;45204 B15168.44;41190 B15168.21;41642 \
      B15168.22;45411 B15168.23;45492 B15168.24;42065 B15168.45;45652 B15168.46;42942 B15168.4\
      7;45754 B15168.48;45785 B15168.29;45865 B15168.30;45937 B15168.31;46021 B15168.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12908 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-786089) 33554432, degreeTerms% "12908 1;12910 -\
    1;25909 -1;28617 -1;29265 -1;33472 -1;32670 -1;35371 -1;38935 -1;39557 -1;33128 -1;38411 -1;36\
    023 -1;39983 -1;43935 -1;44062 -1;44325 -1;44430 -1;37312 -1;41039 -1;41583 -1;45216 -1;41223 \
    -1;41687 -1;45429 -1;45504 -1;42065 -1;45652 -1;42942 -1;45754 -1;45785 -1;45865 -1;45937 -1;4\
    6021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12910 B15168.0;25909 B15168.49;28617 B15168.50;29265 B15168.51;33472 B15168.52;32670 B15168.9;\
    35371 B15168.10;38935 B15168.11;39557 B15168.12;33128 B15168.37;38411 B15168.38;36023 B15168.3\
    9;39983 B15168.40;43935 B15168.13;44062 B15168.14;44325 B15168.15;44430 B15168.16;37312 B15168\
    .53;41039 B15168.54;41583 B15168.55;45216 B15168.56;41223 B15168.25;41687 B15168.26;45429 B151\
    68.66;45504 B15168.28;42065 B15168.45;45652 B15168.46;42942 B15168.47;45754 B15168.48;45785 B1\
    5168.29;45865 B15168.30;45937 B15168.31;46021 B15168.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12908 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1884603) 67108864, degreeTerms% "12908 1;12\
    909 -1;30441 -1;32385 -1;38489 -1;44845 -1;32859 -1;35508 -1;44897 -1;44970 -1;37251 -1;40\
    997 -1;41559 -1;45204 -1;41190 -1;41642 -1;45411 -1;45492 -1;37312 -1;41039 -1;41583 -1;45\
    216 -1;41223 -1;41687 -1;45429 -1;45504 -1;42065 -1;45652 -1;42942 -1;45754 -1;45785 -1;45\
    865 -1;45937 -1;46021 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12909 B15168.0;30441 B15168.57;32385 B15168.58;38489 B15168.59;44845 B15168.60;32859 B151\
      68.17;35508 B15168.18;44897 B15168.19;44970 B15168.20;37251 B15168.41;40997 B15168.42;41\
      559 B15168.43;45204 B15168.44;41190 B15168.21;41642 B15168.22;45411 B15168.23;45492 B151\
      68.24;37312 B15168.53;41039 B15168.54;41583 B15168.55;45216 B15168.56;41223 B15168.25;41\
      687 B15168.26;45429 B15168.66;45504 B15168.28;42065 B15168.45;45652 B15168.46;42942 B151\
      68.47;45754 B15168.48;45785 B15168.29;45865 B15168.30;45937 B15168.31;46021 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12915 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1357819) 67108864, degreeTerms% "12915 1;12\
    921 -1;22372 -1;23816 -1;25495 -1;32918 -1;28598 -1;33462 -1;35349 -1;39536 -1;28612 -1;33\
    469 -1;35369 -1;39555 -1;38413 -1;39985 -1;44063 -1;44431 -1;32386 -1;44846 -1;35509 -1;44\
    972 -1;41001 -1;45206 -1;41645 -1;45493 -1;41035 -1;45214 -1;41684 -1;45503 -1;45653 -1;45\
    755 -1;45866 -1;46022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12921 B15168.0;22372 B15168.61;23816 B15168.62;25495 B15168.2;32918 B15168.4;28598 B15168\
      .34;33462 B15168.36;35349 B15168.6;39536 B15168.8;28612 B15168.50;33469 B15168.52;35369 \
      B15168.10;39555 B15168.12;38413 B15168.38;39985 B15168.40;44063 B15168.14;44431 B15168.1\
      6;32386 B15168.58;44846 B15168.60;35509 B15168.18;44972 B15168.20;41001 B15168.42;45206 \
      B15168.44;41645 B15168.22;45493 B15168.24;41035 B15168.54;45214 B15168.56;41684 B15168.2\
      6;45503 B15168.28;45653 B15168.46;45755 B15168.48;45866 B15168.30;46022 B15168.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12915 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2067853) 67108864, degreeTerms% "12915 1;12\
    920 -1;22947 -1;23816 -1;31369 -1;32918 -1;29247 -1;33462 -1;38926 -1;39536 -1;29256 -1;33\
    469 -1;38933 -1;39555 -1;36025 -1;39985 -1;44326 -1;44431 -1;38491 -1;44846 -1;44900 -1;44\
    972 -1;41567 -1;45206 -1;45414 -1;45493 -1;41574 -1;45214 -1;45428 -1;45503 -1;42945 -1;45\
    755 -1;45938 -1;46022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12920 B15168.0;22947 B15168.63;23816 B15168.62;31369 B15168.3;32918 B15168.4;29247 B15168\
      .35;33462 B15168.36;38926 B15168.7;39536 B15168.8;29256 B15168.51;33469 B15168.52;38933 \
      B15168.11;39555 B15168.12;36025 B15168.39;39985 B15168.40;44326 B15168.15;44431 B15168.1\
      6;38491 B15168.59;44846 B15168.60;44900 B15168.19;44972 B15168.20;41567 B15168.43;45206 \
      B15168.44;45414 B15168.23;45493 B15168.24;41574 B15168.70;45214 B15168.56;45428 B15168.6\
      6;45503 B15168.28;42945 B15168.47;45755 B15168.48;45938 B15168.31;46022 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12915 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1854657) 67108864, degreeTerms% "12915 1;12\
    919 -1;24338 -1;25495 -1;31369 -1;32918 -1;32665 -1;35349 -1;38926 -1;39536 -1;32651 -1;35\
    369 -1;38933 -1;39555 -1;43936 -1;44063 -1;44326 -1;44431 -1;32860 -1;35509 -1;44900 -1;44\
    972 -1;41220 -1;41645 -1;45414 -1;45493 -1;41193 -1;41684 -1;45428 -1;45503 -1;45786 -1;45\
    866 -1;45938 -1;46022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12919 B15168.0;24338 B15168.71;25495 B15168.2;31369 B15168.3;32918 B15168.4;32665 B15168.5;353\
    49 B15168.6;38926 B15168.7;39536 B15168.8;32651 B15168.9;35369 B15168.10;38933 B15168.11;3955\
    5 B15168.12;43936 B15168.13;44063 B15168.14;44326 B15168.15;44431 B15168.16;32860 B15168.72;35\
    509 B15168.18;44900 B15168.19;44972 B15168.20;41220 B15168.21;41645 B15168.22;45414 B15168.23;\
    45493 B15168.24;41193 B15168.25;41684 B15168.26;45428 B15168.66;45503 B15168.28;45786 B15168.7\
    3;45866 B15168.30;45938 B15168.31;46022 B15168.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12915 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-800865) 33554432, degreeTerms% "12915 1;12918 -\
    1;25874 -1;28598 -1;29247 -1;33462 -1;32665 -1;35349 -1;38926 -1;39536 -1;33131 -1;38413 -1;36\
    025 -1;39985 -1;43936 -1;44063 -1;44326 -1;44431 -1;37260 -1;41001 -1;41567 -1;45206 -1;41220 \
    -1;41645 -1;45414 -1;45493 -1;42067 -1;45653 -1;42945 -1;45755 -1;45786 -1;45866 -1;45938 -1;4\
    6022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12918 B15168.0;25874 B15168.33;28598 B15168.34;29247 B15168.35;33462 B15168.36;32665 B151\
      68.5;35349 B15168.6;38926 B15168.7;39536 B15168.8;33131 B15168.37;38413 B15168.38;36025 \
      B15168.39;39985 B15168.40;43936 B15168.13;44063 B15168.14;44326 B15168.15;44431 B15168.1\
      6;37260 B15168.41;41001 B15168.42;41567 B15168.43;45206 B15168.44;41220 B15168.21;41645 \
      B15168.22;45414 B15168.23;45493 B15168.24;42067 B15168.45;45653 B15168.46;42945 B15168.4\
      7;45755 B15168.48;45786 B15168.73;45866 B15168.30;45938 B15168.31;46022 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12915 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1513931) 67108864, degreeTerms% "12915 1;1\
    2917 -1;25879 -1;28612 -1;29256 -1;33469 -1;32651 -1;35369 -1;38933 -1;39555 -1;33131 -1;3\
    8413 -1;36025 -1;39985 -1;43936 -1;44063 -1;44326 -1;44431 -1;37268 -1;41035 -1;41574 -1;4\
    5214 -1;41193 -1;41684 -1;45428 -1;45503 -1;42067 -1;45653 -1;42945 -1;45755 -1;45786 -1;4\
    5866 -1;45938 -1;46022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12917 B15168.0;25879 B15168.49;28612 B15168.50;29256 B15168.51;33469 B15168.52;32651 B15168.9;\
    35369 B15168.10;38933 B15168.11;39555 B15168.12;33131 B15168.37;38413 B15168.38;36025 B15168.3\
    9;39985 B15168.40;43936 B15168.13;44063 B15168.14;44326 B15168.15;44431 B15168.16;37268 B15168\
    .53;41035 B15168.54;41574 B15168.70;45214 B15168.56;41193 B15168.25;41684 B15168.26;45428 B151\
    68.66;45503 B15168.28;42067 B15168.45;45653 B15168.46;42945 B15168.47;45755 B15168.48;45786 B1\
    5168.73;45866 B15168.30;45938 B15168.31;46022 B15168.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12915 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3907141) 67108864, degreeTerms% "12915 1;1\
    2916 -1;30442 -1;32386 -1;38491 -1;44846 -1;32860 -1;35509 -1;44900 -1;44972 -1;37260 -1;4\
    1001 -1;41567 -1;45206 -1;41220 -1;41645 -1;45414 -1;45493 -1;37268 -1;41035 -1;41574 -1;4\
    5214 -1;41193 -1;41684 -1;45428 -1;45503 -1;42067 -1;45653 -1;42945 -1;45755 -1;45786 -1;4\
    5866 -1;45938 -1;46022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12916 B15168.0;30442 B15168.57;32386 B15168.58;38491 B15168.59;44846 B15168.60;32860 B151\
      68.72;35509 B15168.18;44900 B15168.19;44972 B15168.20;37260 B15168.41;41001 B15168.42;41\
      567 B15168.43;45206 B15168.44;41220 B15168.21;41645 B15168.22;45414 B15168.23;45493 B151\
      68.24;37268 B15168.53;41035 B15168.54;41574 B15168.70;45214 B15168.56;41193 B15168.25;41\
      684 B15168.26;45428 B15168.66;45503 B15168.28;42067 B15168.45;45653 B15168.46;42945 B151\
      68.47;45755 B15168.48;45786 B15168.73;45866 B15168.30;45938 B15168.31;46022 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12922 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-577265) 67108864, degreeTerms% "12922 1;12\
    928 -1;22373 -1;23817 -1;25498 -1;32920 -1;28594 -1;33460 -1;35350 -1;39538 -1;28613 -1;33\
    470 -1;35373 -1;39559 -1;38410 -1;39981 -1;44064 -1;44432 -1;32388 -1;44847 -1;35512 -1;44\
    973 -1;40999 -1;45205 -1;41647 -1;45494 -1;41037 -1;45215 -1;41689 -1;45505 -1;45654 -1;45\
    756 -1;45867 -1;46023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12928 B15168.0;22373 B15168.61;23817 B15168.62;25498 B15168.2;32920 B15168.4;28594 B15168\
      .34;33460 B15168.36;35350 B15168.6;39538 B15168.8;28613 B15168.50;33470 B15168.52;35373 \
      B15168.10;39559 B15168.12;38410 B15168.38;39981 B15168.40;44064 B15168.14;44432 B15168.1\
      6;32388 B15168.58;44847 B15168.60;35512 B15168.18;44973 B15168.20;40999 B15168.42;45205 \
      B15168.44;41647 B15168.22;45494 B15168.24;41037 B15168.54;45215 B15168.56;41689 B15168.2\
      6;45505 B15168.28;45654 B15168.46;45756 B15168.48;45867 B15168.30;46023 B15168.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12922 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-386289) 67108864, degreeTerms% "12922 1;12\
    927 -1;22945 -1;23817 -1;31371 -1;32920 -1;29242 -1;33460 -1;38928 -1;39538 -1;29251 -1;33\
    470 -1;38937 -1;39559 -1;36019 -1;39981 -1;44327 -1;44432 -1;38486 -1;44847 -1;44901 -1;44\
    973 -1;41547 -1;45205 -1;45416 -1;45494 -1;41556 -1;45215 -1;45430 -1;45505 -1;42937 -1;45\
    756 -1;45939 -1;46023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12927 B15168.0;22945 B15168.63;23817 B15168.62;31371 B15168.3;32920 B15168.4;29242 B15168\
      .35;33460 B15168.36;38928 B15168.7;39538 B15168.8;29251 B15168.51;33470 B15168.52;38937 \
      B15168.11;39559 B15168.12;36019 B15168.39;39981 B15168.40;44327 B15168.15;44432 B15168.1\
      6;38486 B15168.59;44847 B15168.60;44901 B15168.19;44973 B15168.20;41547 B15168.43;45205 \
      B15168.44;45416 B15168.23;45494 B15168.24;41556 B15168.70;45215 B15168.56;45430 B15168.6\
      6;45505 B15168.28;42937 B15168.47;45756 B15168.48;45939 B15168.31;46023 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12922 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-849153) 67108864, degreeTerms% "12922 1;12\
    926 -1;24357 -1;25498 -1;31371 -1;32920 -1;32681 -1;35350 -1;38928 -1;39538 -1;32691 -1;35\
    373 -1;38937 -1;39559 -1;43938 -1;44064 -1;44327 -1;44432 -1;32896 -1;35512 -1;44901 -1;44\
    973 -1;41233 -1;41647 -1;45416 -1;45494 -1;41251 -1;41689 -1;45430 -1;45505 -1;45808 -1;45\
    867 -1;45939 -1;46023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12926 B15168.0;24357 B15168.1;25498 B15168.2;31371 B15168.3;32920 B15168.4;32681 B15168.5;3535\
    0 B15168.6;38928 B15168.7;39538 B15168.8;32691 B15168.9;35373 B15168.10;38937 B15168.11;39559 \
    B15168.12;43938 B15168.13;44064 B15168.14;44327 B15168.15;44432 B15168.16;32896 B15168.17;3551\
    2 B15168.18;44901 B15168.19;44973 B15168.20;41233 B15168.21;41647 B15168.22;45416 B15168.23;45\
    494 B15168.24;41251 B15168.25;41689 B15168.26;45430 B15168.66;45505 B15168.28;45808 B15168.69;\
    45867 B15168.30;45939 B15168.31;46023 B15168.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12922 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-765715) 67108864, degreeTerms% "12922 1;12\
    925 -1;25867 -1;28594 -1;29242 -1;33460 -1;32681 -1;35350 -1;38928 -1;39538 -1;33120 -1;38\
    410 -1;36019 -1;39981 -1;43938 -1;44064 -1;44327 -1;44432 -1;37252 -1;40999 -1;41547 -1;45\
    205 -1;41233 -1;41647 -1;45416 -1;45494 -1;42059 -1;45654 -1;42937 -1;45756 -1;45808 -1;45\
    867 -1;45939 -1;46023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12925 B15168.0;25867 B15168.33;28594 B15168.34;29242 B15168.35;33460 B15168.36;32681 B151\
      68.5;35350 B15168.6;38928 B15168.7;39538 B15168.8;33120 B15168.37;38410 B15168.38;36019 \
      B15168.39;39981 B15168.40;43938 B15168.13;44064 B15168.14;44327 B15168.15;44432 B15168.1\
      6;37252 B15168.41;40999 B15168.42;41547 B15168.43;45205 B15168.44;41233 B15168.21;41647 \
      B15168.22;45416 B15168.23;45494 B15168.24;42059 B15168.67;45654 B15168.46;42937 B15168.4\
      7;45756 B15168.48;45808 B15168.69;45867 B15168.30;45939 B15168.31;46023 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15200


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12922 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-650461) 67108864, degreeTerms% "12922 1;12924 -\
    1;25887 -1;28613 -1;29251 -1;33470 -1;32691 -1;35373 -1;38937 -1;39559 -1;33120 -1;38410 -1;36\
    019 -1;39981 -1;43938 -1;44064 -1;44327 -1;44432 -1;37277 -1;41037 -1;41556 -1;45215 -1;41251 \
    -1;41689 -1;45430 -1;45505 -1;42059 -1;45654 -1;42937 -1;45756 -1;45808 -1;45867 -1;45939 -1;4\
    6023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12924 B15168.0;25887 B15168.49;28613 B15168.50;29251 B15168.51;33470 B15168.52;32691 B15168.9;\
    35373 B15168.10;38937 B15168.11;39559 B15168.12;33120 B15168.37;38410 B15168.38;36019 B15168.3\
    9;39981 B15168.40;43938 B15168.13;44064 B15168.14;44327 B15168.15;44432 B15168.16;37277 B15168\
    .53;41037 B15168.54;41556 B15168.70;45215 B15168.56;41251 B15168.25;41689 B15168.26;45430 B151\
    68.66;45505 B15168.28;42059 B15168.67;45654 B15168.46;42937 B15168.47;45756 B15168.48;45808 B1\
    5168.69;45867 B15168.30;45939 B15168.31;46023 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12922 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-729543) 67108864, degreeTerms% "12922 1;12923 -\
    1;30444 -1;32388 -1;38486 -1;44847 -1;32896 -1;35512 -1;44901 -1;44973 -1;37252 -1;40999 -1;41\
    547 -1;45205 -1;41233 -1;41647 -1;45416 -1;45494 -1;37277 -1;41037 -1;41556 -1;45215 -1;41251 \
    -1;41689 -1;45430 -1;45505 -1;42059 -1;45654 -1;42937 -1;45756 -1;45808 -1;45867 -1;45939 -1;4\
    6023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12923 B15168.0;30444 B15168.57;32388 B15168.58;38486 B15168.59;44847 B15168.60;32896 B151\
      68.17;35512 B15168.18;44901 B15168.19;44973 B15168.20;37252 B15168.41;40999 B15168.42;41\
      547 B15168.43;45205 B15168.44;41233 B15168.21;41647 B15168.22;45416 B15168.23;45494 B151\
      68.24;37277 B15168.53;41037 B15168.54;41556 B15168.70;45215 B15168.56;41251 B15168.25;41\
      689 B15168.26;45430 B15168.66;45505 B15168.28;42059 B15168.67;45654 B15168.46;42937 B151\
      68.47;45756 B15168.48;45808 B15168.69;45867 B15168.30;45939 B15168.31;46023 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12929 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (554233) 33554432, degreeTerms% "12929 1;1293\
    4 -1;22374 -1;23818 -1;25499 -1;32929 -1;28618 -2;33482 -2;35360 -2;39560 -2;38422 -1;3999\
    1 -1;44066 -1;44433 -1;32370 -1;44831 -1;35498 -1;44986 -1;41004 -2;45217 -2;41650 -2;4550\
    6 -2;45655 -1;45757 -1;45868 -1;46024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12934 B15168.0;22374 B15168.61;23818 B15168.62;25499 B15168.2;32929 B15168.4;28618 B15168\
      .34;33482 B15168.36;35360 B15168.6;39560 B15168.8;28618 B15168.50;33482 B15168.52;35360 \
      B15168.10;39560 B15168.12;38422 B15168.38;39991 B15168.40;44066 B15168.14;44433 B15168.1\
      6;32370 B15168.58;44831 B15168.60;35498 B15168.18;44986 B15168.20;41004 B15168.42;45217 \
      B15168.44;41650 B15168.22;45506 B15168.24;41004 B15168.54;45217 B15168.56;41650 B15168.2\
      6;45506 B15168.28;45655 B15168.46;45757 B15168.48;45868 B15168.30;46024 B15168.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12929 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-549795) 33554432, degreeTerms% "12929 1;12933 -\
    1;22948 -1;23818 -1;31372 -1;32929 -1;29266 -2;33482 -2;38938 -2;39560 -2;36032 -1;39991 -1;44\
    328 -1;44433 -1;38476 -1;44831 -1;44913 -1;44986 -1;41582 -2;45217 -2;45420 -2;45506 -2;42951 \
    -1;45757 -1;45940 -1;46024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12933 B15168.0;22948 B15168.63;23818 B15168.62;31372 B15168.3;32929 B15168.4;29266 B15168\
      .35;33482 B15168.36;38938 B15168.7;39560 B15168.8;29266 B15168.51;33482 B15168.52;38938 \
      B15168.11;39560 B15168.12;36032 B15168.39;39991 B15168.40;44328 B15168.15;44433 B15168.1\
      6;38476 B15168.59;44831 B15168.60;44913 B15168.19;44986 B15168.20;41582 B15168.43;45217 \
      B15168.44;45420 B15168.23;45506 B15168.24;41582 B15168.70;45217 B15168.56;45420 B15168.2\
      7;45506 B15168.28;42951 B15168.47;45757 B15168.48;45940 B15168.31;46024 B15168.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12929 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (39675) 33554432, degreeTerms% "12929 1;1293\
    2 -1;24358 -1;25499 -1;31372 -1;32929 -1;32702 -2;35360 -2;38938 -2;39560 -2;43941 -1;4406\
    6 -1;44328 -1;44433 -1;32878 -1;35498 -1;44913 -1;44986 -1;41236 -2;41650 -2;45420 -2;4550\
    6 -2;45800 -1;45868 -1;45940 -1;46024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12932 B15168.0;24358 B15168.1;25499 B15168.2;31372 B15168.3;32929 B15168.4;32702 B15168.5;3536\
    0 B15168.6;38938 B15168.7;39560 B15168.8;32702 B15168.9;35360 B15168.10;38938 B15168.11;39560 \
    B15168.12;43941 B15168.13;44066 B15168.14;44328 B15168.15;44433 B15168.16;32878 B15168.17;3549\
    8 B15168.18;44913 B15168.19;44986 B15168.20;41236 B15168.21;41650 B15168.22;45420 B15168.23;45\
    506 B15168.24;41236 B15168.25;41650 B15168.26;45420 B15168.27;45506 B15168.28;45800 B15168.29;\
    45868 B15168.30;45940 B15168.31;46024 B15168.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12929 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-590039) 67108864, degreeTerms% "12929 1;12931 -\
    1;25910 -1;28618 -1;29266 -1;33482 -1;32702 -1;35360 -1;38938 -1;39560 -1;33160 -1;38422 -1;36\
    032 -1;39991 -1;43941 -1;44066 -1;44328 -1;44433 -1;37288 -1;41004 -1;41582 -1;45217 -1;41236 \
    -1;41650 -1;45420 -1;45506 -1;42083 -1;45655 -1;42951 -1;45757 -1;45800 -1;45868 -1;45940 -1;4\
    6024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12931 B15168.74;25910 B15168.33;28618 B15168.34;29266 B15168.35;33482 B15168.36;32702 B15\
      168.5;35360 B15168.6;38938 B15168.7;39560 B15168.8;33160 B15168.37;38422 B15168.38;3603\
      2 B15168.39;39991 B15168.40;43941 B15168.13;44066 B15168.14;44328 B15168.15;44433 B15168\
      .16;37288 B15168.41;41004 B15168.42;41582 B15168.43;45217 B15168.44;41236 B15168.21;4165\
      0 B15168.22;45420 B15168.23;45506 B15168.24;42083 B15168.45;45655 B15168.46;42951 B15168\
      .47;45757 B15168.48;45800 B15168.29;45868 B15168.30;45940 B15168.31;46024 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-590039) 67108864, degreeTerms% "12929 1;12931 -\
    1;25910 -1;28618 -1;29266 -1;33482 -1;32702 -1;35360 -1;38938 -1;39560 -1;33160 -1;38422 -1;36\
    032 -1;39991 -1;43941 -1;44066 -1;44328 -1;44433 -1;37288 -1;41004 -1;41582 -1;45217 -1;41236 \
    -1;41650 -1;45420 -1;45506 -1;42083 -1;45655 -1;42951 -1;45757 -1;45800 -1;45868 -1;45940 -1;4\
    6024 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12929 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (172639) 67108864, degreeTerms% "12929 1;1293\
    0 -1;30417 -1;32370 -1;38476 -1;44831 -1;32878 -1;35498 -1;44913 -1;44986 -1;37288 -2;4100\
    4 -2;41582 -2;45217 -2;41236 -2;41650 -2;45420 -2;45506 -2;42083 -1;45655 -1;42951 -1;4575\
    7 -1;45800 -1;45868 -1;45940 -1;46024 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12930 B15168.0;30417 B15168.57;32370 B15168.58;38476 B15168.59;44831 B15168.60;32878 B151\
      68.17;35498 B15168.18;44913 B15168.19;44986 B15168.20;37288 B15168.41;41004 B15168.42;41\
      582 B15168.43;45217 B15168.44;41236 B15168.21;41650 B15168.22;45420 B15168.23;45506 B151\
      68.24;37288 B15168.53;41004 B15168.54;41582 B15168.70;45217 B15168.56;41236 B15168.25;41\
      650 B15168.26;45420 B15168.27;45506 B15168.28;42083 B15168.45;45655 B15168.46;42951 B151\
      68.47;45757 B15168.48;45800 B15168.29;45868 B15168.30;45940 B15168.31;46024 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12935 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-16173) 2097152, degreeTerms% "12935 1;1294\
    0 -1;22376 -1;23820 -1;25501 -1;32930 -1;28623 -2;33483 -2;35363 -2;39561 -2;38423 -1;3996\
    6 -1;44067 -1;44435 -1;32377 -1;44835 -1;35502 -1;44988 -1;41011 -2;45219 -2;41656 -2;4551\
    1 -2;45658 -1;45759 -1;45869 -1;46025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12940 B15168.0;22376 B15168.61;23820 B15168.62;25501 B15168.2;32930 B15168.4;28623 B15168\
      .34;33483 B15168.36;35363 B15168.6;39561 B15168.8;28623 B15168.50;33483 B15168.52;35363 \
      B15168.10;39561 B15168.12;38423 B15168.38;39966 B15168.40;44067 B15168.14;44435 B15168.1\
      6;32377 B15168.58;44835 B15168.60;35502 B15168.18;44988 B15168.20;41011 B15168.42;45219 \
      B15168.44;41656 B15168.22;45511 B15168.24;41011 B15168.54;45219 B15168.56;41656 B15168.2\
      6;45511 B15168.28;45658 B15168.46;45759 B15168.48;45869 B15168.30;46025 B15168.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12935 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-681625) 67108864, degreeTerms% "12935 1;12939 -\
    1;22928 -1;23820 -1;31356 -1;32930 -1;29222 -2;33483 -2;38923 -2;39561 -2;36017 -1;39966 -1;44\
    323 -1;44435 -1;38465 -1;44835 -1;44908 -1;44988 -1;41580 -2;45219 -2;45424 -2;45511 -2;42935 \
    -1;45759 -1;45941 -1;46025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12939 B15168.0;22928 B15168.63;23820 B15168.62;31356 B15168.64;32930 B15168.4;29222 B1516\
      8.35;33483 B15168.36;38923 B15168.75;39561 B15168.8;29222 B15168.51;33483 B15168.52;3892\
      3 B15168.65;39561 B15168.12;36017 B15168.39;39966 B15168.40;44323 B15168.76;44435 B15168\
      .16;38465 B15168.59;44835 B15168.60;44908 B15168.77;44988 B15168.20;41580 B15168.68;4521\
      9 B15168.44;45424 B15168.23;45511 B15168.24;41580 B15168.55;45219 B15168.56;45424 B15168\
      .27;45511 B15168.28;42935 B15168.47;45759 B15168.48;45941 B15168.31;46025 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12935 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (92405) 8388608, degreeTerms% "12935 1;1293\
    8 -1;24330 -1;25501 -1;31356 -1;32930 -1;32660 -2;35363 -2;38923 -2;39561 -2;43942 -1;4406\
    7 -1;44323 -1;44435 -1;32865 -1;35502 -1;44908 -1;44988 -1;41212 -2;41656 -2;45424 -2;4551\
    1 -2;45794 -1;45869 -1;45941 -1;46025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12938 B15168.0;24330 B15168.1;25501 B15168.2;31356 B15168.64;32930 B15168.4;32660 B15168.5;353\
    63 B15168.6;38923 B15168.75;39561 B15168.8;32660 B15168.9;35363 B15168.10;38923 B15168.65;3956\
    1 B15168.12;43942 B15168.13;44067 B15168.14;44323 B15168.76;44435 B15168.16;32865 B15168.17;35\
    502 B15168.18;44908 B15168.77;44988 B15168.20;41212 B15168.21;41656 B15168.22;45424 B15168.23;\
    45511 B15168.24;41212 B15168.25;41656 B15168.26;45424 B15168.27;45511 B15168.28;45794 B15168.2\
    9;45869 B15168.30;45941 B15168.31;46025 B15168.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12935 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-366281) 16777216, degreeTerms% "12935 1;12\
    937 -1;25911 -1;28623 -1;29222 -1;33483 -1;32660 -1;35363 -1;38923 -1;39561 -1;33159 -1;38\
    423 -1;36017 -1;39966 -1;43942 -1;44067 -1;44323 -1;44435 -1;37293 -1;41011 -1;41580 -1;45\
    219 -1;41212 -1;41656 -1;45424 -1;45511 -1;42086 -1;45658 -1;42935 -1;45759 -1;45794 -1;45\
    869 -1;45941 -1;46025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12937 B15168.74;25911 B15168.33;28623 B15168.34;29222 B15168.35;33483 B15168.36;32660 B15\
      168.5;35363 B15168.6;38923 B15168.75;39561 B15168.8;33159 B15168.37;38423 B15168.38;3601\
      7 B15168.39;39966 B15168.40;43942 B15168.13;44067 B15168.14;44323 B15168.76;44435 B15168\
      .16;37293 B15168.41;41011 B15168.42;41580 B15168.68;45219 B15168.44;41212 B15168.21;4165\
      6 B15168.22;45424 B15168.23;45511 B15168.24;42086 B15168.45;45658 B15168.46;42935 B15168\
      .47;45759 B15168.48;45794 B15168.29;45869 B15168.30;45941 B15168.31;46025 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-366281) 16777216, degreeTerms% "12935 1;12\
    937 -1;25911 -1;28623 -1;29222 -1;33483 -1;32660 -1;35363 -1;38923 -1;39561 -1;33159 -1;38\
    423 -1;36017 -1;39966 -1;43942 -1;44067 -1;44323 -1;44435 -1;37293 -1;41011 -1;41580 -1;45\
    219 -1;41212 -1;41656 -1;45424 -1;45511 -1;42086 -1;45658 -1;42935 -1;45759 -1;45794 -1;45\
    869 -1;45941 -1;46025 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12935 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-196795) 67108864, degreeTerms% "12935 1;12936 \
    -1;30423 -1;32377 -1;38465 -1;44835 -1;32865 -1;35502 -1;44908 -1;44988 -1;37293 -2;41011 -2;4\
    1580 -2;45219 -2;41212 -2;41656 -2;45424 -2;45511 -2;42086 -1;45658 -1;42935 -1;45759 -1;4579\
    4 -1;45869 -1;45941 -1;46025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12936 B15168.0;30423 B15168.57;32377 B15168.58;38465 B15168.59;44835 B15168.60;32865 B151\
      68.17;35502 B15168.18;44908 B15168.77;44988 B15168.20;37293 B15168.41;41011 B15168.42;41\
      580 B15168.68;45219 B15168.44;41212 B15168.21;41656 B15168.22;45424 B15168.23;45511 B151\
      68.24;37293 B15168.53;41011 B15168.54;41580 B15168.55;45219 B15168.56;41212 B15168.25;41\
      656 B15168.26;45424 B15168.27;45511 B15168.28;42086 B15168.45;45658 B15168.46;42935 B151\
      68.47;45759 B15168.48;45794 B15168.29;45869 B15168.30;45941 B15168.31;46025 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12941 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-221975) 67108864, degreeTerms% "12941 1;12946 \
    -1;22377 -1;23821 -1;25504 -1;32932 -1;28624 -2;33485 -2;35366 -2;39563 -2;38424 -1;39973 -1;4\
    4068 -1;44436 -1;32374 -1;44834 -1;35503 -1;44991 -1;41013 -2;45220 -2;41661 -2;45512 -2;4565\
    9 -1;45760 -1;45870 -1;46026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12946 B15168.0;22377 B15168.61;23821 B15168.62;25504 B15168.2;32932 B15168.4;28624 B15168\
      .34;33485 B15168.36;35366 B15168.6;39563 B15168.8;28624 B15168.50;33485 B15168.52;35366 \
      B15168.10;39563 B15168.12;38424 B15168.38;39973 B15168.40;44068 B15168.14;44436 B15168.1\
      6;32374 B15168.58;44834 B15168.60;35503 B15168.18;44991 B15168.20;41013 B15168.42;45220 \
      B15168.44;41661 B15168.22;45512 B15168.24;41013 B15168.54;45220 B15168.56;41661 B15168.2\
      6;45512 B15168.28;45659 B15168.46;45760 B15168.48;45870 B15168.30;46026 B15168.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12941 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (78835) 67108864, degreeTerms% "12941 1;1294\
    5 -1;22934 -1;23821 -1;31363 -1;32932 -1;29231 -2;33485 -2;38939 -2;39563 -2;36010 -1;3997\
    3 -1;44329 -1;44436 -1;38450 -1;44834 -1;44917 -1;44991 -1;41556 -2;45220 -2;45430 -2;4551\
    2 -2;42921 -1;45760 -1;45942 -1;46026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12945 B15168.0;22934 B15168.63;23821 B15168.62;31363 B15168.64;32932 B15168.4;29231 B15168.35;\
    33485 B15168.36;38939 B15168.7;39563 B15168.8;29231 B15168.51;33485 B15168.52;38939 B15168.11;\
    39563 B15168.12;36010 B15168.39;39973 B15168.40;44329 B15168.15;44436 B15168.16;38450 B15168.5\
    9;44834 B15168.60;44917 B15168.19;44991 B15168.20;41556 B15168.68;45220 B15168.44;45430 B15168\
    .23;45512 B15168.24;41556 B15168.55;45220 B15168.56;45430 B15168.27;45512 B15168.28;42921 B151\
    68.47;45760 B15168.48;45942 B15168.31;46026 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15216


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12941 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1867363) 67108864, degreeTerms% "12941 1;12944 \
    -1;24359 -1;25504 -1;31363 -1;32932 -1;32704 -2;35366 -2;38939 -2;39563 -2;43943 -1;44068 -1;4\
    4329 -1;44436 -1;32879 -1;35503 -1;44917 -1;44991 -1;41242 -2;41661 -2;45430 -2;45512 -2;4580\
    3 -1;45870 -1;45942 -1;46026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12944 B15168.0;24359 B15168.1;25504 B15168.2;31363 B15168.64;32932 B15168.4;32704 B15168.5;353\
    66 B15168.6;38939 B15168.7;39563 B15168.8;32704 B15168.9;35366 B15168.10;38939 B15168.11;3956\
    3 B15168.12;43943 B15168.13;44068 B15168.14;44329 B15168.15;44436 B15168.16;32879 B15168.17;35\
    503 B15168.18;44917 B15168.19;44991 B15168.20;41242 B15168.21;41661 B15168.22;45430 B15168.23;\
    45512 B15168.24;41242 B15168.25;41661 B15168.26;45430 B15168.27;45512 B15168.28;45803 B15168.2\
    9;45870 B15168.30;45942 B15168.31;46026 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12941 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (274497) 67108864, degreeTerms% "12941 1;1294\
    3 -1;25912 -1;28624 -1;29231 -1;33485 -1;32704 -1;35366 -1;38939 -1;39563 -1;33157 -1;3842\
    4 -1;36010 -1;39973 -1;43943 -1;44068 -1;44329 -1;44436 -1;37289 -1;41013 -1;41556 -1;4522\
    0 -1;41242 -1;41661 -1;45430 -1;45512 -1;42081 -1;45659 -1;42921 -1;45760 -1;45803 -1;4587\
    0 -1;45942 -1;46026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12943 B15168.74;25912 B15168.33;28624 B15168.34;29231 B15168.35;33485 B15168.36;32704 B15\
      168.5;35366 B15168.6;38939 B15168.7;39563 B15168.8;33157 B15168.37;38424 B15168.38;3601\
      0 B15168.39;39973 B15168.40;43943 B15168.13;44068 B15168.14;44329 B15168.15;44436 B15168\
      .16;37289 B15168.41;41013 B15168.42;41556 B15168.68;45220 B15168.44;41242 B15168.21;4166\
      1 B15168.22;45430 B15168.23;45512 B15168.24;42081 B15168.45;45659 B15168.46;42921 B15168\
      .47;45760 B15168.48;45803 B15168.29;45870 B15168.30;45942 B15168.31;46026 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (274497) 67108864, degreeTerms% "12941 1;1294\
    3 -1;25912 -1;28624 -1;29231 -1;33485 -1;32704 -1;35366 -1;38939 -1;39563 -1;33157 -1;3842\
    4 -1;36010 -1;39973 -1;43943 -1;44068 -1;44329 -1;44436 -1;37289 -1;41013 -1;41556 -1;4522\
    0 -1;41242 -1;41661 -1;45430 -1;45512 -1;42081 -1;45659 -1;42921 -1;45760 -1;45803 -1;4587\
    0 -1;45942 -1;46026 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12941 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-103487) 8388608, degreeTerms% "12941 1;1294\
    2 -1;30418 -1;32374 -1;38450 -1;44834 -1;32879 -1;35503 -1;44917 -1;44991 -1;37289 -2;4101\
    3 -2;41556 -2;45220 -2;41242 -2;41661 -2;45430 -2;45512 -2;42081 -1;45659 -1;42921 -1;4576\
    0 -1;45803 -1;45870 -1;45942 -1;46026 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12942 B15168.0;30418 B15168.57;32374 B15168.58;38450 B15168.59;44834 B15168.60;32879 B151\
      68.17;35503 B15168.18;44917 B15168.19;44991 B15168.20;37289 B15168.41;41013 B15168.42;41\
      556 B15168.68;45220 B15168.44;41242 B15168.21;41661 B15168.22;45430 B15168.23;45512 B151\
      68.24;37289 B15168.53;41013 B15168.54;41556 B15168.55;45220 B15168.56;41242 B15168.25;41\
      661 B15168.26;45430 B15168.27;45512 B15168.28;42081 B15168.45;45659 B15168.46;42921 B151\
      68.47;45760 B15168.48;45803 B15168.29;45870 B15168.30;45942 B15168.31;46026 B15168.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12947 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (305697) 8388608, degreeTerms% "12947 1;1295\
    3 -1;22378 -1;23823 -1;25502 -1;32933 -1;28620 -1;33486 -1;35362 -1;39564 -1;28625 -1;3348\
    9 -1;35364 -1;39566 -1;38426 -1;39994 -1;44069 -1;44439 -1;32376 -1;44838 -1;35501 -1;4498\
    7 -1;41008 -1;45223 -1;41654 -1;45513 -1;41012 -1;45225 -1;41657 -1;45514 -1;45660 -1;4576\
    1 -1;45871 -1;46027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12953 B15168.0;22378 B15168.61;23823 B15168.62;25502 B15168.2;32933 B15168.4;28620 B15168\
      .34;33486 B15168.36;35362 B15168.6;39564 B15168.8;28625 B15168.50;33489 B15168.52;35364 \
      B15168.10;39566 B15168.12;38426 B15168.38;39994 B15168.40;44069 B15168.14;44439 B15168.1\
      6;32376 B15168.58;44838 B15168.60;35501 B15168.18;44987 B15168.20;41008 B15168.42;45223 \
      B15168.44;41654 B15168.22;45513 B15168.24;41012 B15168.54;45225 B15168.56;41657 B15168.2\
      6;45514 B15168.28;45660 B15168.46;45761 B15168.48;45871 B15168.30;46027 B15168.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12947 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (257969) 33554432, degreeTerms% "12947 1;1295\
    2 -1;22950 -1;23823 -1;31370 -1;32933 -1;29257 -1;33486 -1;38940 -1;39564 -1;29267 -1;3348\
    9 -1;38942 -1;39566 -1;36031 -1;39994 -1;44331 -1;44439 -1;38480 -1;44838 -1;44899 -1;4498\
    7 -1;41572 -1;45223 -1;45422 -1;45513 -1;41585 -1;45225 -1;45425 -1;45514 -1;42950 -1;4576\
    1 -1;45943 -1;46027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12952 B15168.0;22950 B15168.63;23823 B15168.62;31370 B15168.64;32933 B15168.4;29257 B15168.35;\
    33486 B15168.36;38940 B15168.7;39564 B15168.8;29267 B15168.51;33489 B15168.52;38942 B15168.11;\
    39566 B15168.12;36031 B15168.39;39994 B15168.40;44331 B15168.15;44439 B15168.16;38480 B15168.5\
    9;44838 B15168.60;44899 B15168.77;44987 B15168.20;41572 B15168.43;45223 B15168.44;45422 B15168\
    .23;45513 B15168.24;41585 B15168.70;45225 B15168.56;45425 B15168.27;45514 B15168.28;42950 B151\
    68.47;45761 B15168.48;45943 B15168.31;46027 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12947 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (92189) 16777216, degreeTerms% "12947 1;1295\
    1 -1;24339 -1;25502 -1;31370 -1;32933 -1;32650 -1;35362 -1;38940 -1;39564 -1;32669 -1;3536\
    4 -1;38942 -1;39566 -1;43944 -1;44069 -1;44331 -1;44439 -1;32856 -1;35501 -1;44899 -1;4498\
    7 -1;41191 -1;41654 -1;45422 -1;45513 -1;41221 -1;41657 -1;45425 -1;45514 -1;45784 -1;4587\
    1 -1;45943 -1;46027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12951 B15168.0;24339 B15168.1;25502 B15168.2;31370 B15168.64;32933 B15168.4;32650 B15168.5;353\
    62 B15168.6;38940 B15168.7;39564 B15168.8;32669 B15168.9;35364 B15168.10;38942 B15168.11;3956\
    6 B15168.12;43944 B15168.13;44069 B15168.14;44331 B15168.15;44439 B15168.16;32856 B15168.17;35\
    501 B15168.18;44899 B15168.77;44987 B15168.20;41191 B15168.21;41654 B15168.22;45422 B15168.23;\
    45513 B15168.24;41221 B15168.25;41657 B15168.26;45425 B15168.27;45514 B15168.28;45784 B15168.2\
    9;45871 B15168.30;45943 B15168.31;46027 B15168.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12947 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-17325) 1048576, degreeTerms% "12947 1;1295\
    0 -1;25880 -1;28620 -1;29257 -1;33486 -1;32650 -1;35362 -1;38940 -1;39564 -1;33144 -1;3842\
    6 -1;36031 -1;39994 -1;43944 -1;44069 -1;44331 -1;44439 -1;37264 -1;41008 -1;41572 -1;4522\
    3 -1;41191 -1;41654 -1;45422 -1;45513 -1;42076 -1;45660 -1;42950 -1;45761 -1;45784 -1;4587\
    1 -1;45943 -1;46027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12950 B15168.0;25880 B15168.33;28620 B15168.34;29257 B15168.35;33486 B15168.36;32650 B151\
      68.5;35362 B15168.6;38940 B15168.7;39564 B15168.8;33144 B15168.37;38426 B15168.38;36031 \
      B15168.39;39994 B15168.40;43944 B15168.13;44069 B15168.14;44331 B15168.15;44439 B15168.1\
      6;37264 B15168.41;41008 B15168.42;41572 B15168.43;45223 B15168.44;41191 B15168.21;41654 \
      B15168.22;45422 B15168.23;45513 B15168.24;42076 B15168.45;45660 B15168.46;42950 B15168.4\
      7;45761 B15168.48;45784 B15168.29;45871 B15168.30;45943 B15168.31;46027 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12947 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (44959) 67108864, degreeTerms% "12947 1;1294\
    9 -1;25913 -1;28625 -1;29267 -1;33489 -1;32669 -1;35364 -1;38942 -1;39566 -1;33144 -1;3842\
    6 -1;36031 -1;39994 -1;43944 -1;44069 -1;44331 -1;44439 -1;37294 -1;41012 -1;41585 -1;4522\
    5 -1;41221 -1;41657 -1;45425 -1;45514 -1;42076 -1;45660 -1;42950 -1;45761 -1;45784 -1;4587\
    1 -1;45943 -1;46027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12949 B15168.0;25913 B15168.49;28625 B15168.50;29267 B15168.51;33489 B15168.52;32669 B15168.9;\
    35364 B15168.10;38942 B15168.11;39566 B15168.12;33144 B15168.37;38426 B15168.38;36031 B15168.3\
    9;39994 B15168.40;43944 B15168.13;44069 B15168.14;44331 B15168.15;44439 B15168.16;37294 B15168\
    .53;41012 B15168.54;41585 B15168.70;45225 B15168.56;41221 B15168.25;41657 B15168.26;45425 B151\
    68.27;45514 B15168.28;42076 B15168.45;45660 B15168.46;42950 B15168.47;45761 B15168.48;45784 B1\
    5168.29;45871 B15168.30;45943 B15168.31;46027 B15168.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12947 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (29855) 67108864, degreeTerms% "12947 1;1294\
    8 -1;30422 -1;32376 -1;38480 -1;44838 -1;32856 -1;35501 -1;44899 -1;44987 -1;37264 -1;4100\
    8 -1;41572 -1;45223 -1;41191 -1;41654 -1;45422 -1;45513 -1;37294 -1;41012 -1;41585 -1;4522\
    5 -1;41221 -1;41657 -1;45425 -1;45514 -1;42076 -1;45660 -1;42950 -1;45761 -1;45784 -1;4587\
    1 -1;45943 -1;46027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12948 B15168.0;30422 B15168.57;32376 B15168.58;38480 B15168.59;44838 B15168.60;32856 B151\
      68.17;35501 B15168.18;44899 B15168.77;44987 B15168.20;37264 B15168.41;41008 B15168.42;41\
      572 B15168.43;45223 B15168.44;41191 B15168.21;41654 B15168.22;45422 B15168.23;45513 B151\
      68.24;37294 B15168.53;41012 B15168.54;41585 B15168.70;45225 B15168.56;41221 B15168.25;41\
      657 B15168.26;45425 B15168.27;45514 B15168.28;42076 B15168.45;45660 B15168.46;42950 B151\
      68.47;45761 B15168.48;45784 B15168.29;45871 B15168.30;45943 B15168.31;46027 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12954 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-565655) 67108864, degreeTerms% "12954 1;12959 \
    -1;22379 -1;23824 -1;25505 -1;32935 -1;28621 -2;33487 -2;35365 -2;39568 -2;38425 -1;39992 -1;4\
    4070 -1;44440 -1;32378 -1;44839 -1;35504 -1;44989 -1;41010 -2;45224 -2;41659 -2;45515 -2;4566\
    1 -1;45762 -1;45872 -1;46028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12959 B15168.0;22379 B15168.61;23824 B15168.62;25505 B15168.2;32935 B15168.4;28621 B15168\
      .34;33487 B15168.36;35365 B15168.6;39568 B15168.8;28621 B15168.50;33487 B15168.52;35365 \
      B15168.10;39568 B15168.12;38425 B15168.38;39992 B15168.40;44070 B15168.14;44440 B15168.1\
      6;32378 B15168.58;44839 B15168.60;35504 B15168.18;44989 B15168.20;41010 B15168.42;45224 \
      B15168.44;41659 B15168.22;45515 B15168.24;41010 B15168.54;45224 B15168.56;41659 B15168.2\
      6;45515 B15168.28;45661 B15168.46;45762 B15168.48;45872 B15168.30;46028 B15168.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12954 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-378867) 67108864, degreeTerms% "12954 1;12958 \
    -1;22949 -1;23824 -1;31374 -1;32935 -1;29252 -2;33487 -2;38944 -2;39568 -2;36021 -1;39992 -1;4\
    4332 -1;44440 -1;38478 -1;44839 -1;44915 -1;44989 -1;41554 -2;45224 -2;45427 -2;45515 -2;4293\
    9 -1;45762 -1;45944 -1;46028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12958 B15168.0;22949 B15168.63;23824 B15168.62;31374 B15168.3;32935 B15168.4;29252 B15168\
      .35;33487 B15168.36;38944 B15168.7;39568 B15168.8;29252 B15168.51;33487 B15168.52;38944 \
      B15168.11;39568 B15168.12;36021 B15168.39;39992 B15168.40;44332 B15168.15;44440 B15168.1\
      6;38478 B15168.59;44839 B15168.60;44915 B15168.19;44989 B15168.20;41554 B15168.43;45224 \
      B15168.44;45427 B15168.23;45515 B15168.24;41554 B15168.70;45224 B15168.56;45427 B15168.2\
      7;45515 B15168.28;42939 B15168.47;45762 B15168.48;45944 B15168.31;46028 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12954 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-806745) 33554432, degreeTerms% "12954 1;12957 \
    -1;24360 -1;25505 -1;31374 -1;32935 -1;32690 -2;35365 -2;38944 -2;39568 -2;43946 -1;44070 -1;4\
    4332 -1;44440 -1;32883 -1;35504 -1;44915 -1;44989 -1;41240 -2;41659 -2;45427 -2;45515 -2;4580\
    4 -1;45872 -1;45944 -1;46028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12957 B15168.0;24360 B15168.1;25505 B15168.2;31374 B15168.3;32935 B15168.4;32690 B15168.5;3536\
    5 B15168.6;38944 B15168.7;39568 B15168.8;32690 B15168.9;35365 B15168.10;38944 B15168.11;39568 \
    B15168.12;43946 B15168.13;44070 B15168.14;44332 B15168.15;44440 B15168.16;32883 B15168.17;3550\
    4 B15168.18;44915 B15168.19;44989 B15168.20;41240 B15168.21;41659 B15168.22;45427 B15168.23;45\
    515 B15168.24;41240 B15168.25;41659 B15168.26;45427 B15168.27;45515 B15168.28;45804 B15168.29;\
    45872 B15168.30;45944 B15168.31;46028 B15168.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12954 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (297587) 67108864, degreeTerms% "12954 1;12956 -\
    1;25888 -1;28621 -1;29252 -1;33487 -1;32690 -1;35365 -1;38944 -1;39568 -1;33126 -1;38425 -1;36\
    021 -1;39992 -1;43946 -1;44070 -1;44332 -1;44440 -1;37273 -1;41010 -1;41554 -1;45224 -1;41240 \
    -1;41659 -1;45427 -1;45515 -1;42062 -1;45661 -1;42939 -1;45762 -1;45804 -1;45872 -1;45944 -1;4\
    6028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12956 B15168.74;25888 B15168.33;28621 B15168.34;29252 B15168.35;33487 B15168.36;32690 B15\
      168.5;35365 B15168.6;38944 B15168.7;39568 B15168.8;33126 B15168.37;38425 B15168.38;3602\
      1 B15168.39;39992 B15168.40;43946 B15168.13;44070 B15168.14;44332 B15168.15;44440 B15168\
      .16;37273 B15168.41;41010 B15168.42;41554 B15168.43;45224 B15168.44;41240 B15168.21;4165\
      9 B15168.22;45427 B15168.23;45515 B15168.24;42062 B15168.45;45661 B15168.46;42939 B15168\
      .47;45762 B15168.48;45804 B15168.29;45872 B15168.30;45944 B15168.31;46028 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (297587) 67108864, degreeTerms% "12954 1;12956 -\
    1;25888 -1;28621 -1;29252 -1;33487 -1;32690 -1;35365 -1;38944 -1;39568 -1;33126 -1;38425 -1;36\
    021 -1;39992 -1;43946 -1;44070 -1;44332 -1;44440 -1;37273 -1;41010 -1;41554 -1;45224 -1;41240 \
    -1;41659 -1;45427 -1;45515 -1;42062 -1;45661 -1;42939 -1;45762 -1;45804 -1;45872 -1;45944 -1;4\
    6028 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12954 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (53693) 67108864, degreeTerms% "12954 1;1295\
    5 -1;30424 -1;32378 -1;38478 -1;44839 -1;32883 -1;35504 -1;44915 -1;44989 -1;37273 -2;4101\
    0 -2;41554 -2;45224 -2;41240 -2;41659 -2;45427 -2;45515 -2;42062 -1;45661 -1;42939 -1;4576\
    2 -1;45804 -1;45872 -1;45944 -1;46028 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12955 B15168.0;30424 B15168.57;32378 B15168.58;38478 B15168.59;44839 B15168.60;32883 B151\
      68.17;35504 B15168.18;44915 B15168.19;44989 B15168.20;37273 B15168.41;41010 B15168.42;41\
      554 B15168.43;45224 B15168.44;41240 B15168.21;41659 B15168.22;45427 B15168.23;45515 B151\
      68.24;37273 B15168.53;41010 B15168.54;41554 B15168.70;45224 B15168.56;41240 B15168.25;41\
      659 B15168.26;45427 B15168.27;45515 B15168.28;42062 B15168.45;45661 B15168.46;42939 B151\
      68.47;45762 B15168.48;45804 B15168.29;45872 B15168.30;45944 B15168.31;46028 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15216
end
end

/- ENReplay.Batches.Degree.B0238 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15232


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12960 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1638629) 67108864, degreeTerms% "12960 1;12965 \
    -1;22385 -1;23825 -1;25512 -1;32936 -1;28648 -2;33490 -2;35381 -2;39569 -2;38428 -1;39962 -1;4\
    4071 -1;44448 -1;32415 -1;44854 -1;35526 -1;44998 -1;41060 -2;45234 -2;41707 -2;45546 -2;4567\
    5 -1;45763 -1;45873 -1;46029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12965 B15168.0;22385 B15168.61;23825 B15168.62;25512 B15168.2;32936 B15168.4;28648 B15168\
      .34;33490 B15168.36;35381 B15168.6;39569 B15168.8;28648 B15168.50;33490 B15168.52;35381 \
      B15168.10;39569 B15168.12;38428 B15168.38;39962 B15168.40;44071 B15168.14;44448 B15168.1\
      6;32415 B15168.58;44854 B15168.60;35526 B15168.18;44998 B15168.20;41060 B15168.42;45234 \
      B15168.44;41707 B15168.22;45546 B15168.24;41060 B15168.54;45234 B15168.56;41707 B15168.2\
      6;45546 B15168.28;45675 B15168.46;45763 B15168.48;45873 B15168.30;46029 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12960 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1305021) 67108864, degreeTerms% "12960 1;12964 \
    -1;22924 -1;23825 -1;31349 -1;32936 -1;29214 -2;33490 -2;38918 -2;39569 -2;36011 -1;39962 -1;4\
    4319 -1;44448 -1;38463 -1;44854 -1;44905 -1;44998 -1;41576 -2;45234 -2;45444 -2;45546 -2;4293\
    1 -1;45763 -1;45945 -1;46029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12964 B15168.0;22924 B15168.63;23825 B15168.62;31349 B15168.64;32936 B15168.4;29214 B1516\
      8.35;33490 B15168.36;38918 B15168.75;39569 B15168.8;29214 B15168.51;33490 B15168.52;3891\
      8 B15168.65;39569 B15168.12;36011 B15168.39;39962 B15168.40;44319 B15168.76;44448 B15168\
      .16;38463 B15168.59;44854 B15168.60;44905 B15168.77;44998 B15168.20;41576 B15168.68;4523\
      4 B15168.44;45444 B15168.23;45546 B15168.24;41576 B15168.55;45234 B15168.56;45444 B15168\
      .27;45546 B15168.28;42931 B15168.47;45763 B15168.48;45945 B15168.31;46029 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12960 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1120167) 67108864, degreeTerms% "12960 1;12963 \
    -1;24325 -1;25512 -1;31349 -1;32936 -1;32653 -2;35381 -2;38918 -2;39569 -2;43948 -1;44071 -1;4\
    4319 -1;44448 -1;32863 -1;35526 -1;44905 -1;44998 -1;41209 -2;41707 -2;45444 -2;45546 -2;4579\
    3 -1;45873 -1;45945 -1;46029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12963 B15168.0;24325 B15168.1;25512 B15168.2;31349 B15168.64;32936 B15168.4;32653 B15168.5;353\
    81 B15168.6;38918 B15168.75;39569 B15168.8;32653 B15168.9;35381 B15168.10;38918 B15168.65;3956\
    9 B15168.12;43948 B15168.13;44071 B15168.14;44319 B15168.76;44448 B15168.16;32863 B15168.17;35\
    526 B15168.18;44905 B15168.77;44998 B15168.20;41209 B15168.21;41707 B15168.22;45444 B15168.23;\
    45546 B15168.24;41209 B15168.25;41707 B15168.26;45444 B15168.27;45546 B15168.28;45793 B15168.2\
    9;45873 B15168.30;45945 B15168.31;46029 B15168.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12960 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-518337) 67108864, degreeTerms% "12960 1;12962 -\
    1;25914 -1;28648 -1;29214 -1;33490 -1;32653 -1;35381 -1;38918 -1;39569 -1;33158 -1;38428 -1;36\
    011 -1;39962 -1;43948 -1;44071 -1;44319 -1;44448 -1;37313 -1;41060 -1;41576 -1;45234 -1;41209 \
    -1;41707 -1;45444 -1;45546 -1;42087 -1;45675 -1;42931 -1;45763 -1;45793 -1;45873 -1;45945 -1;4\
    6029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12962 B15168.74;25914 B15168.33;28648 B15168.34;29214 B15168.35;33490 B15168.36;32653 B15\
      168.5;35381 B15168.6;38918 B15168.75;39569 B15168.8;33158 B15168.37;38428 B15168.38;3601\
      1 B15168.39;39962 B15168.40;43948 B15168.13;44071 B15168.14;44319 B15168.76;44448 B15168\
      .16;37313 B15168.41;41060 B15168.42;41576 B15168.68;45234 B15168.44;41209 B15168.21;4170\
      7 B15168.22;45444 B15168.23;45546 B15168.24;42087 B15168.67;45675 B15168.46;42931 B15168\
      .47;45763 B15168.48;45793 B15168.29;45873 B15168.30;45945 B15168.31;46029 B15168.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-518337) 67108864, degreeTerms% "12960 1;12962 -\
    1;25914 -1;28648 -1;29214 -1;33490 -1;32653 -1;35381 -1;38918 -1;39569 -1;33158 -1;38428 -1;36\
    011 -1;39962 -1;43948 -1;44071 -1;44319 -1;44448 -1;37313 -1;41060 -1;41576 -1;45234 -1;41209 \
    -1;41707 -1;45444 -1;45546 -1;42087 -1;45675 -1;42931 -1;45763 -1;45793 -1;45873 -1;45945 -1;4\
    6029 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12960 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-685265) 67108864, degreeTerms% "12960 1;12961 -\
    1;30453 -1;32415 -1;38463 -1;44854 -1;32863 -1;35526 -1;44905 -1;44998 -1;37313 -2;41060 -2;41\
    576 -2;45234 -2;41209 -2;41707 -2;45444 -2;45546 -2;42087 -1;45675 -1;42931 -1;45763 -1;45793 \
    -1;45873 -1;45945 -1;46029 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12961 B15168.0;30453 B15168.57;32415 B15168.58;38463 B15168.59;44854 B15168.60;32863 B151\
      68.17;35526 B15168.18;44905 B15168.77;44998 B15168.20;37313 B15168.41;41060 B15168.42;41\
      576 B15168.68;45234 B15168.44;41209 B15168.21;41707 B15168.22;45444 B15168.23;45546 B151\
      68.24;37313 B15168.53;41060 B15168.54;41576 B15168.55;45234 B15168.56;41209 B15168.25;41\
      707 B15168.26;45444 B15168.27;45546 B15168.28;42087 B15168.67;45675 B15168.46;42931 B151\
      68.47;45763 B15168.48;45793 B15168.29;45873 B15168.30;45945 B15168.31;46029 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12966 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1080421) 67108864, degreeTerms% "12966 1;12971 \
    -1;22386 -1;23826 -1;25515 -1;32938 -1;28649 -2;33492 -2;35384 -2;39571 -2;38429 -1;39963 -1;4\
    4072 -1;44449 -1;32405 -1;44849 -1;35528 -1;45002 -1;41062 -2;45235 -2;41712 -2;45547 -2;4567\
    6 -1;45764 -1;45874 -1;46030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12971 B15168.0;22386 B15168.61;23826 B15168.62;25515 B15168.2;32938 B15168.4;28649 B15168\
      .34;33492 B15168.36;35384 B15168.6;39571 B15168.8;28649 B15168.50;33492 B15168.52;35384 \
      B15168.10;39571 B15168.12;38429 B15168.38;39963 B15168.40;44072 B15168.14;44449 B15168.1\
      6;32405 B15168.58;44849 B15168.60;35528 B15168.18;45002 B15168.20;41062 B15168.42;45235 \
      B15168.44;41712 B15168.22;45547 B15168.24;41062 B15168.54;45235 B15168.56;41712 B15168.2\
      6;45547 B15168.28;45676 B15168.46;45764 B15168.48;45874 B15168.30;46030 B15168.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12966 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-106477) 16777216, degreeTerms% "12966 1;12970 -\
    1;22925 -1;23826 -1;31351 -1;32938 -1;29215 -2;33492 -2;38920 -2;39571 -2;36006 -1;39963 -1;44\
    321 -1;44449 -1;38448 -1;44849 -1;44910 -1;45002 -1;41549 -2;45235 -2;45449 -2;45547 -2;42917 \
    -1;45764 -1;45946 -1;46030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12970 B15168.0;22925 B15168.63;23826 B15168.62;31351 B15168.64;32938 B15168.4;29215 B1516\
      8.35;33492 B15168.36;38920 B15168.75;39571 B15168.8;29215 B15168.51;33492 B15168.52;3892\
      0 B15168.65;39571 B15168.12;36006 B15168.39;39963 B15168.40;44321 B15168.76;44449 B15168\
      .16;38448 B15168.59;44849 B15168.60;44910 B15168.77;45002 B15168.20;41549 B15168.68;4523\
      5 B15168.44;45449 B15168.23;45547 B15168.24;41549 B15168.55;45235 B15168.56;45449 B15168\
      .27;45547 B15168.28;42917 B15168.47;45764 B15168.48;45946 B15168.31;46030 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12966 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2586435) 67108864, degreeTerms% "12966 1;12969 \
    -1;24331 -1;25515 -1;31351 -1;32938 -1;32662 -2;35384 -2;38920 -2;39571 -2;43949 -1;44072 -1;4\
    4321 -1;44449 -1;32866 -1;35528 -1;44910 -1;45002 -1;41218 -2;41712 -2;45449 -2;45547 -2;4579\
    8 -1;45874 -1;45946 -1;46030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12969 B15168.0;24331 B15168.1;25515 B15168.2;31351 B15168.64;32938 B15168.4;32662 B15168.5;353\
    84 B15168.6;38920 B15168.75;39571 B15168.8;32662 B15168.9;35384 B15168.10;38920 B15168.65;3957\
    1 B15168.12;43949 B15168.13;44072 B15168.14;44321 B15168.76;44449 B15168.16;32866 B15168.17;35\
    528 B15168.18;44910 B15168.77;45002 B15168.20;41218 B15168.21;41712 B15168.22;45449 B15168.23;\
    45547 B15168.24;41218 B15168.25;41712 B15168.26;45449 B15168.27;45547 B15168.28;45798 B15168.2\
    9;45874 B15168.30;45946 B15168.31;46030 B15168.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12966 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-989737) 67108864, degreeTerms% "12966 1;12968 -\
    1;25915 -1;28649 -1;29215 -1;33492 -1;32662 -1;35384 -1;38920 -1;39571 -1;33156 -1;38429 -1;36\
    006 -1;39963 -1;43949 -1;44072 -1;44321 -1;44449 -1;37299 -1;41062 -1;41549 -1;45235 -1;41218 \
    -1;41712 -1;45449 -1;45547 -1;42082 -1;45676 -1;42917 -1;45764 -1;45798 -1;45874 -1;45946 -1;4\
    6030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12968 B15168.74;25915 B15168.33;28649 B15168.34;29215 B15168.35;33492 B15168.36;32662 B15\
      168.5;35384 B15168.6;38920 B15168.75;39571 B15168.8;33156 B15168.37;38429 B15168.38;3600\
      6 B15168.39;39963 B15168.40;43949 B15168.13;44072 B15168.14;44321 B15168.76;44449 B15168\
      .16;37299 B15168.41;41062 B15168.42;41549 B15168.68;45235 B15168.44;41218 B15168.21;4171\
      2 B15168.22;45449 B15168.23;45547 B15168.24;42082 B15168.67;45676 B15168.46;42917 B15168\
      .47;45764 B15168.48;45798 B15168.29;45874 B15168.30;45946 B15168.31;46030 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-989737) 67108864, degreeTerms% "12966 1;12\
    968 -1;25915 -1;28649 -1;29215 -1;33492 -1;32662 -1;35384 -1;38920 -1;39571 -1;33156 -1;38\
    429 -1;36006 -1;39963 -1;43949 -1;44072 -1;44321 -1;44449 -1;37299 -1;41062 -1;41549 -1;45\
    235 -1;41218 -1;41712 -1;45449 -1;45547 -1;42082 -1;45676 -1;42917 -1;45764 -1;45798 -1;45\
    874 -1;45946 -1;46030 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12966 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-102049) 33554432, degreeTerms% "12966 1;12967 \
    -1;30430 -1;32405 -1;38448 -1;44849 -1;32866 -1;35528 -1;44910 -1;45002 -1;37299 -2;41062 -2;4\
    1549 -2;45235 -2;41218 -2;41712 -2;45449 -2;45547 -2;42082 -1;45676 -1;42917 -1;45764 -1;4579\
    8 -1;45874 -1;45946 -1;46030 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12967 B15168.0;30430 B15168.57;32405 B15168.58;38448 B15168.59;44849 B15168.60;32866 B151\
      68.17;35528 B15168.18;44910 B15168.77;45002 B15168.20;37299 B15168.41;41062 B15168.42;41\
      549 B15168.68;45235 B15168.44;41218 B15168.21;41712 B15168.22;45449 B15168.23;45547 B151\
      68.24;37299 B15168.53;41062 B15168.54;41549 B15168.55;45235 B15168.56;41218 B15168.25;41\
      712 B15168.26;45449 B15168.27;45547 B15168.28;42082 B15168.67;45676 B15168.46;42917 B151\
      68.47;45764 B15168.48;45798 B15168.29;45874 B15168.30;45946 B15168.31;46030 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12972 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-783257) 67108864, degreeTerms% "12972 1;12\
    978 -1;22387 -1;23827 -1;25513 -1;32939 -1;28636 -1;33493 -1;35377 -1;39572 -1;28650 -1;33\
    496 -1;35382 -1;39574 -1;38431 -1;39969 -1;44073 -1;44452 -1;32413 -1;44856 -1;35523 -1;44\
    993 -1;41045 -1;45238 -1;41694 -1;45548 -1;41061 -1;45240 -1;41708 -1;45549 -1;45677 -1;45\
    765 -1;45875 -1;46031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12978 B15168.0;22387 B15168.61;23827 B15168.62;25513 B15168.2;32939 B15168.4;28636 B15168\
      .34;33493 B15168.36;35377 B15168.6;39572 B15168.8;28650 B15168.50;33496 B15168.52;35382 \
      B15168.10;39574 B15168.12;38431 B15168.38;39969 B15168.40;44073 B15168.14;44452 B15168.1\
      6;32413 B15168.58;44856 B15168.60;35523 B15168.18;44993 B15168.20;41045 B15168.42;45238 \
      B15168.44;41694 B15168.22;45548 B15168.24;41061 B15168.54;45240 B15168.56;41708 B15168.2\
      6;45549 B15168.28;45677 B15168.46;45765 B15168.48;45875 B15168.30;46031 B15168.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12972 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-568215) 67108864, degreeTerms% "12972 1;12\
    977 -1;22930 -1;23827 -1;31353 -1;32939 -1;29219 -1;33493 -1;38924 -1;39572 -1;29223 -1;33\
    496 -1;38927 -1;39574 -1;36015 -1;39969 -1;44325 -1;44452 -1;38469 -1;44856 -1;44894 -1;44\
    993 -1;41570 -1;45238 -1;45433 -1;45548 -1;41579 -1;45240 -1;45445 -1;45549 -1;42934 -1;45\
    765 -1;45947 -1;46031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12977 B15168.0;22930 B15168.63;23827 B15168.62;31353 B15168.64;32939 B15168.4;29219 B1516\
      8.35;33493 B15168.36;38924 B15168.75;39572 B15168.8;29223 B15168.51;33496 B15168.52;3892\
      7 B15168.65;39574 B15168.12;36015 B15168.39;39969 B15168.40;44325 B15168.76;44452 B15168\
      .16;38469 B15168.59;44856 B15168.60;44894 B15168.77;44993 B15168.20;41570 B15168.43;4523\
      8 B15168.44;45433 B15168.23;45548 B15168.24;41579 B15168.55;45240 B15168.56;45445 B15168\
      .27;45549 B15168.28;42934 B15168.47;45765 B15168.48;45947 B15168.31;46031 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12972 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-646141) 67108864, degreeTerms% "12972 1;12\
    976 -1;24326 -1;25513 -1;31353 -1;32939 -1;32643 -1;35377 -1;38924 -1;39572 -1;32654 -1;35\
    382 -1;38927 -1;39574 -1;43950 -1;44073 -1;44325 -1;44452 -1;32854 -1;35523 -1;44894 -1;44\
    993 -1;41188 -1;41694 -1;45433 -1;45548 -1;41210 -1;41708 -1;45445 -1;45549 -1;45783 -1;45\
    875 -1;45947 -1;46031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12976 B15168.0;24326 B15168.1;25513 B15168.2;31353 B15168.64;32939 B15168.4;32643 B15168.5;353\
    77 B15168.6;38924 B15168.75;39572 B15168.8;32654 B15168.9;35382 B15168.10;38927 B15168.65;3957\
    4 B15168.12;43950 B15168.13;44073 B15168.14;44325 B15168.76;44452 B15168.16;32854 B15168.17;35\
    523 B15168.18;44894 B15168.77;44993 B15168.20;41188 B15168.21;41694 B15168.22;45433 B15168.23;\
    45548 B15168.24;41210 B15168.25;41708 B15168.26;45445 B15168.27;45549 B15168.28;45783 B15168.2\
    9;45875 B15168.30;45947 B15168.31;46031 B15168.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12972 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-80871) 16777216, degreeTerms% "12972 1;12975 -\
    1;25881 -1;28636 -1;29219 -1;33493 -1;32643 -1;35377 -1;38924 -1;39572 -1;33143 -1;38431 -1;36\
    015 -1;39969 -1;43950 -1;44073 -1;44325 -1;44452 -1;37269 -1;41045 -1;41570 -1;45238 -1;41188 \
    -1;41694 -1;45433 -1;45548 -1;42079 -1;45677 -1;42934 -1;45765 -1;45783 -1;45875 -1;45947 -1;4\
    6031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12975 B15168.0;25881 B15168.33;28636 B15168.34;29219 B15168.35;33493 B15168.36;32643 B15168.5;\
    35377 B15168.6;38924 B15168.75;39572 B15168.8;33143 B15168.37;38431 B15168.38;36015 B15168.39;\
    39969 B15168.40;43950 B15168.13;44073 B15168.14;44325 B15168.76;44452 B15168.16;37269 B15168.4\
    1;41045 B15168.42;41570 B15168.43;45238 B15168.44;41188 B15168.21;41694 B15168.22;45433 B15168\
    .23;45548 B15168.24;42079 B15168.45;45677 B15168.46;42934 B15168.47;45765 B15168.48;45783 B151\
    68.29;45875 B15168.30;45947 B15168.31;46031 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15248


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12972 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1021679) 67108864, degreeTerms% "12972 1;12\
    974 -1;25916 -1;28650 -1;29223 -1;33496 -1;32654 -1;35382 -1;38927 -1;39574 -1;33143 -1;38\
    431 -1;36015 -1;39969 -1;43950 -1;44073 -1;44325 -1;44452 -1;37314 -1;41061 -1;41579 -1;45\
    240 -1;41210 -1;41708 -1;45445 -1;45549 -1;42079 -1;45677 -1;42934 -1;45765 -1;45783 -1;45\
    875 -1;45947 -1;46031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12974 B15168.0;25916 B15168.49;28650 B15168.50;29223 B15168.51;33496 B15168.52;32654 B15168.9;\
    35382 B15168.10;38927 B15168.65;39574 B15168.12;33143 B15168.37;38431 B15168.38;36015 B15168.3\
    9;39969 B15168.40;43950 B15168.13;44073 B15168.14;44325 B15168.76;44452 B15168.16;37314 B15168\
    .53;41061 B15168.54;41579 B15168.55;45240 B15168.56;41210 B15168.25;41708 B15168.26;45445 B151\
    68.27;45549 B15168.28;42079 B15168.45;45677 B15168.46;42934 B15168.47;45765 B15168.48;45783 B1\
    5168.29;45875 B15168.30;45947 B15168.31;46031 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12972 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-659603) 67108864, degreeTerms% "12972 1;12973 -\
    1;30451 -1;32413 -1;38469 -1;44856 -1;32854 -1;35523 -1;44894 -1;44993 -1;37269 -1;41045 -1;41\
    570 -1;45238 -1;41188 -1;41694 -1;45433 -1;45548 -1;37314 -1;41061 -1;41579 -1;45240 -1;41210 \
    -1;41708 -1;45445 -1;45549 -1;42079 -1;45677 -1;42934 -1;45765 -1;45783 -1;45875 -1;45947 -1;4\
    6031 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12973 B15168.0;30451 B15168.57;32413 B15168.58;38469 B15168.59;44856 B15168.60;32854 B151\
      68.17;35523 B15168.18;44894 B15168.77;44993 B15168.20;37269 B15168.41;41045 B15168.42;41\
      570 B15168.43;45238 B15168.44;41188 B15168.21;41694 B15168.22;45433 B15168.23;45548 B151\
      68.24;37314 B15168.53;41061 B15168.54;41579 B15168.55;45240 B15168.56;41210 B15168.25;41\
      708 B15168.26;45445 B15168.27;45549 B15168.28;42079 B15168.45;45677 B15168.46;42934 B151\
      68.47;45765 B15168.48;45783 B15168.29;45875 B15168.30;45947 B15168.31;46031 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12979 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-809695) 67108864, degreeTerms% "12979 1;12984 -\
    1;22388 -1;23828 -1;25516 -1;32941 -1;28641 -2;33494 -2;35383 -2;39576 -2;38430 -1;39967 -1;44\
    074 -1;44453 -1;32416 -1;44857 -1;35530 -1;45000 -1;41056 -2;45239 -2;41710 -2;45550 -2;45678 \
    -1;45766 -1;45876 -1;46032 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12984 B15168.0;22388 B15168.61;23828 B15168.62;25516 B15168.2;32941 B15168.4;28641 B15168\
      .34;33494 B15168.36;35383 B15168.6;39576 B15168.8;28641 B15168.50;33494 B15168.52;35383 \
      B15168.10;39576 B15168.12;38430 B15168.38;39967 B15168.40;44074 B15168.14;44453 B15168.1\
      6;32416 B15168.58;44857 B15168.60;35530 B15168.18;45000 B15168.20;41056 B15168.42;45239 \
      B15168.44;41710 B15168.22;45550 B15168.24;41056 B15168.54;45239 B15168.56;41710 B15168.2\
      6;45550 B15168.28;45678 B15168.46;45766 B15168.48;45876 B15168.30;46032 B15168.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12979 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-42951) 8388608, degreeTerms% "12979 1;1298\
    3 -1;22929 -1;23828 -1;31357 -1;32941 -1;29218 -2;33494 -2;38925 -2;39576 -2;36013 -1;3996\
    7 -1;44324 -1;44453 -1;38467 -1;44857 -1;44909 -1;45000 -1;41552 -2;45239 -2;45447 -2;4555\
    0 -2;42932 -1;45766 -1;45948 -1;46032 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12983 B15168.0;22929 B15168.63;23828 B15168.62;31357 B15168.64;32941 B15168.4;29218 B1516\
      8.35;33494 B15168.36;38925 B15168.75;39576 B15168.8;29218 B15168.51;33494 B15168.52;3892\
      5 B15168.65;39576 B15168.12;36013 B15168.39;39967 B15168.40;44324 B15168.76;44453 B15168\
      .16;38467 B15168.59;44857 B15168.60;44909 B15168.77;45000 B15168.20;41552 B15168.43;4523\
      9 B15168.44;45447 B15168.23;45550 B15168.24;41552 B15168.70;45239 B15168.56;45447 B15168\
      .27;45550 B15168.28;42932 B15168.47;45766 B15168.48;45948 B15168.31;46032 B15168.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12979 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-655419) 33554432, degreeTerms% "12979 1;12982 -\
    1;24332 -1;25516 -1;31357 -1;32941 -1;32657 -2;35383 -2;38925 -2;39576 -2;43952 -1;44074 -1;44\
    324 -1;44453 -1;32870 -1;35530 -1;44909 -1;45000 -1;41216 -2;41710 -2;45447 -2;45550 -2;45799 \
    -1;45876 -1;45948 -1;46032 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12982 B15168.0;24332 B15168.1;25516 B15168.2;31357 B15168.64;32941 B15168.4;32657 B15168.5;353\
    83 B15168.6;38925 B15168.75;39576 B15168.8;32657 B15168.9;35383 B15168.10;38925 B15168.65;3957\
    6 B15168.12;43952 B15168.13;44074 B15168.14;44324 B15168.76;44453 B15168.16;32870 B15168.17;35\
    530 B15168.18;44909 B15168.77;45000 B15168.20;41216 B15168.21;41710 B15168.22;45447 B15168.23;\
    45550 B15168.24;41216 B15168.25;41710 B15168.26;45447 B15168.27;45550 B15168.28;45799 B15168.2\
    9;45876 B15168.30;45948 B15168.31;46032 B15168.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12979 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-136283) 67108864, degreeTerms% "12979 1;12981 -\
    1;25889 -1;28641 -1;29218 -1;33494 -1;32657 -1;35383 -1;38925 -1;39576 -1;33125 -1;38430 -1;36\
    013 -1;39967 -1;43952 -1;44074 -1;44324 -1;44453 -1;37278 -1;41056 -1;41552 -1;45239 -1;41216 \
    -1;41710 -1;45447 -1;45550 -1;42063 -1;45678 -1;42932 -1;45766 -1;45799 -1;45876 -1;45948 -1;4\
    6032 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12981 B15168.74;25889 B15168.33;28641 B15168.34;29218 B15168.35;33494 B15168.36;32657 B15\
      168.5;35383 B15168.6;38925 B15168.75;39576 B15168.8;33125 B15168.37;38430 B15168.38;3601\
      3 B15168.39;39967 B15168.40;43952 B15168.13;44074 B15168.14;44324 B15168.76;44453 B15168\
      .16;37278 B15168.41;41056 B15168.42;41552 B15168.43;45239 B15168.44;41216 B15168.21;4171\
      0 B15168.22;45447 B15168.23;45550 B15168.24;42063 B15168.67;45678 B15168.46;42932 B15168\
      .47;45766 B15168.48;45799 B15168.29;45876 B15168.30;45948 B15168.31;46032 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-136283) 67108864, degreeTerms% "12979 1;12981 -\
    1;25889 -1;28641 -1;29218 -1;33494 -1;32657 -1;35383 -1;38925 -1;39576 -1;33125 -1;38430 -1;36\
    013 -1;39967 -1;43952 -1;44074 -1;44324 -1;44453 -1;37278 -1;41056 -1;41552 -1;45239 -1;41216 \
    -1;41710 -1;45447 -1;45550 -1;42063 -1;45678 -1;42932 -1;45766 -1;45799 -1;45876 -1;45948 -1;4\
    6032 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12979 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (61313) 16777216, degreeTerms% "12979 1;1298\
    0 -1;30454 -1;32416 -1;38467 -1;44857 -1;32870 -1;35530 -1;44909 -1;45000 -1;37278 -2;4105\
    6 -2;41552 -2;45239 -2;41216 -2;41710 -2;45447 -2;45550 -2;42063 -1;45678 -1;42932 -1;4576\
    6 -1;45799 -1;45876 -1;45948 -1;46032 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12980 B15168.0;30454 B15168.57;32416 B15168.58;38467 B15168.59;44857 B15168.60;32870 B151\
      68.17;35530 B15168.18;44909 B15168.77;45000 B15168.20;37278 B15168.41;41056 B15168.42;41\
      552 B15168.43;45239 B15168.44;41216 B15168.21;41710 B15168.22;45447 B15168.23;45550 B151\
      68.24;37278 B15168.53;41056 B15168.54;41552 B15168.70;45239 B15168.56;41216 B15168.25;41\
      710 B15168.26;45447 B15168.27;45550 B15168.28;42063 B15168.67;45678 B15168.46;42932 B151\
      68.47;45766 B15168.48;45799 B15168.29;45876 B15168.30;45948 B15168.31;46032 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12985 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-953975) 67108864, degreeTerms% "12985 1;12990 -\
    1;22389 -1;23829 -1;25525 -1;32947 -1;28651 -2;33503 -2;35393 -2;39584 -2;38433 -1;39970 -1;44\
    075 -1;44454 -1;32402 -1;44848 -1;35531 -1;45009 -1;41067 -2;45241 -2;41727 -2;45551 -2;45679 \
    -1;45767 -1;45877 -1;46033 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12990 B15168.0;22389 B15168.61;23829 B15168.62;25525 B15168.2;32947 B15168.4;28651 B15168\
      .34;33503 B15168.36;35393 B15168.6;39584 B15168.8;28651 B15168.50;33503 B15168.52;35393 \
      B15168.10;39584 B15168.12;38433 B15168.38;39970 B15168.40;44075 B15168.14;44454 B15168.1\
      6;32402 B15168.58;44848 B15168.60;35531 B15168.18;45009 B15168.20;41067 B15168.42;45241 \
      B15168.44;41727 B15168.22;45551 B15168.24;41067 B15168.54;45241 B15168.56;41727 B15168.2\
      6;45551 B15168.28;45679 B15168.46;45767 B15168.48;45877 B15168.30;46033 B15168.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12985 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2603453) 67108864, degreeTerms% "12985 1;12989 \
    -1;22931 -1;23829 -1;31358 -1;32947 -1;29224 -2;33503 -2;38938 -2;39584 -2;36005 -1;39970 -1;4\
    4328 -1;44454 -1;38446 -1;44848 -1;44922 -1;45009 -1;41546 -2;45241 -2;45454 -2;45551 -2;4291\
    5 -1;45767 -1;45949 -1;46033 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12989 B15168.0;22931 B15168.63;23829 B15168.62;31358 B15168.64;32947 B15168.4;29224 B1516\
      8.35;33503 B15168.36;38938 B15168.75;39584 B15168.8;29224 B15168.51;33503 B15168.52;3893\
      8 B15168.65;39584 B15168.12;36005 B15168.39;39970 B15168.40;44328 B15168.76;44454 B15168\
      .16;38446 B15168.59;44848 B15168.60;44922 B15168.77;45009 B15168.20;41546 B15168.68;4524\
      1 B15168.44;45454 B15168.78;45551 B15168.24;41546 B15168.55;45241 B15168.56;45454 B15168\
      .66;45551 B15168.28;42915 B15168.47;45767 B15168.48;45949 B15168.31;46033 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12985 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-407789) 33554432, degreeTerms% "12985 1;12988 \
    -1;24361 -1;25525 -1;31358 -1;32947 -1;32707 -2;35393 -2;38938 -2;39584 -2;43954 -1;44075 -1;4\
    4328 -1;44454 -1;32884 -1;35531 -1;44922 -1;45009 -1;41263 -2;41727 -2;45454 -2;45551 -2;4580\
    9 -1;45877 -1;45949 -1;46033 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12988 B15168.0;24361 B15168.1;25525 B15168.2;31358 B15168.64;32947 B15168.4;32707 B15168.5;353\
    93 B15168.6;38938 B15168.75;39584 B15168.8;32707 B15168.9;35393 B15168.10;38938 B15168.65;3958\
    4 B15168.12;43954 B15168.13;44075 B15168.14;44328 B15168.76;44454 B15168.16;32884 B15168.17;35\
    531 B15168.18;44922 B15168.77;45009 B15168.20;41263 B15168.21;41727 B15168.22;45454 B15168.78;\
    45551 B15168.24;41263 B15168.25;41727 B15168.26;45454 B15168.66;45551 B15168.28;45809 B15168.6\
    9;45877 B15168.30;45949 B15168.31;46033 B15168.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12985 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1839369) 67108864, degreeTerms% "12985 1;1\
    2987 -1;25917 -1;28651 -1;29224 -1;33503 -1;32707 -1;35393 -1;38938 -1;39584 -1;33155 -1;3\
    8433 -1;36005 -1;39970 -1;43954 -1;44075 -1;44328 -1;44454 -1;37295 -1;41067 -1;41546 -1;4\
    5241 -1;41263 -1;41727 -1;45454 -1;45551 -1;42080 -1;45679 -1;42915 -1;45767 -1;45809 -1;4\
    5877 -1;45949 -1;46033 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12987 B15168.74;25917 B15168.33;28651 B15168.34;29224 B15168.35;33503 B15168.36;32707 B15\
      168.5;35393 B15168.6;38938 B15168.75;39584 B15168.8;33155 B15168.37;38433 B15168.38;3600\
      5 B15168.39;39970 B15168.40;43954 B15168.13;44075 B15168.14;44328 B15168.76;44454 B15168\
      .16;37295 B15168.41;41067 B15168.42;41546 B15168.68;45241 B15168.44;41263 B15168.21;4172\
      7 B15168.22;45454 B15168.78;45551 B15168.24;42080 B15168.67;45679 B15168.46;42915 B15168\
      .47;45767 B15168.48;45809 B15168.69;45877 B15168.30;45949 B15168.31;46033 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1839369) 67108864, degreeTerms% "12985 1;1\
    2987 -1;25917 -1;28651 -1;29224 -1;33503 -1;32707 -1;35393 -1;38938 -1;39584 -1;33155 -1;3\
    8433 -1;36005 -1;39970 -1;43954 -1;44075 -1;44328 -1;44454 -1;37295 -1;41067 -1;41546 -1;4\
    5241 -1;41263 -1;41727 -1;45454 -1;45551 -1;42080 -1;45679 -1;42915 -1;45767 -1;45809 -1;4\
    5877 -1;45949 -1;46033 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12985 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-992011) 67108864, degreeTerms% "12985 1;12986 \
    -1;30425 -1;32402 -1;38446 -1;44848 -1;32884 -1;35531 -1;44922 -1;45009 -1;37295 -2;41067 -2;4\
    1546 -2;45241 -2;41263 -2;41727 -2;45454 -2;45551 -2;42080 -1;45679 -1;42915 -1;45767 -1;4580\
    9 -1;45877 -1;45949 -1;46033 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12986 B15168.0;30425 B15168.57;32402 B15168.58;38446 B15168.59;44848 B15168.60;32884 B151\
      68.17;35531 B15168.18;44922 B15168.77;45009 B15168.20;37295 B15168.41;41067 B15168.42;41\
      546 B15168.68;45241 B15168.44;41263 B15168.21;41727 B15168.22;45454 B15168.78;45551 B151\
      68.24;37295 B15168.53;41067 B15168.54;41546 B15168.55;45241 B15168.56;41263 B15168.25;41\
      727 B15168.26;45454 B15168.66;45551 B15168.28;42080 B15168.67;45679 B15168.46;42915 B151\
      68.47;45767 B15168.48;45809 B15168.69;45877 B15168.30;45949 B15168.31;46033 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12991 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-82555) 16777216, degreeTerms% "12991 1;12997 -\
    1;22390 -1;23831 -1;25520 -1;32948 -1;28637 -1;33504 -1;35380 -1;39585 -1;28652 -1;33507 -1;35\
    389 -1;39587 -1;38435 -1;39976 -1;44076 -1;44457 -1;32404 -1;44852 -1;35524 -1;44997 -1;41047 \
    -1;45244 -1;41699 -1;45552 -1;41065 -1;45246 -1;41717 -1;45553 -1;45680 -1;45768 -1;45878 -1;4\
    6034 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12997 B15168.0;22390 B15168.61;23831 B15168.62;25520 B15168.2;32948 B15168.4;28637 B15168\
      .34;33504 B15168.36;35380 B15168.6;39585 B15168.8;28652 B15168.50;33507 B15168.52;35389 \
      B15168.10;39587 B15168.12;38435 B15168.38;39976 B15168.40;44076 B15168.14;44457 B15168.1\
      6;32404 B15168.58;44852 B15168.60;35524 B15168.18;44997 B15168.20;41047 B15168.42;45244 \
      B15168.44;41699 B15168.22;45552 B15168.24;41065 B15168.54;45246 B15168.56;41717 B15168.2\
      6;45553 B15168.28;45680 B15168.46;45768 B15168.48;45878 B15168.30;46034 B15168.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12991 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-617587) 67108864, degreeTerms% "12991 1;12\
    996 -1;22936 -1;23831 -1;31360 -1;32948 -1;29228 -1;33504 -1;38940 -1;39585 -1;29232 -1;33\
    507 -1;38943 -1;39587 -1;36009 -1;39976 -1;44331 -1;44457 -1;38454 -1;44852 -1;44902 -1;44\
    997 -1;41553 -1;45244 -1;45439 -1;45552 -1;41555 -1;45246 -1;45453 -1;45553 -1;42920 -1;45\
    768 -1;45950 -1;46034 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12996 B15168.0;22936 B15168.63;23831 B15168.62;31360 B15168.64;32948 B15168.4;29228 B1516\
      8.35;33504 B15168.36;38940 B15168.75;39585 B15168.8;29232 B15168.51;33507 B15168.52;3894\
      3 B15168.65;39587 B15168.12;36009 B15168.39;39976 B15168.40;44331 B15168.76;44457 B15168\
      .16;38454 B15168.59;44852 B15168.60;44902 B15168.77;44997 B15168.20;41553 B15168.68;4524\
      4 B15168.44;45439 B15168.23;45552 B15168.24;41555 B15168.55;45246 B15168.56;45453 B15168\
      .27;45553 B15168.28;42920 B15168.47;45768 B15168.48;45950 B15168.31;46034 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15264


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12991 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-351895) 67108864, degreeTerms% "12991 1;12995 -\
    1;24340 -1;25520 -1;31360 -1;32948 -1;32652 -1;35380 -1;38940 -1;39585 -1;32671 -1;35389 -1;38\
    943 -1;39587 -1;43955 -1;44076 -1;44331 -1;44457 -1;32857 -1;35524 -1;44902 -1;44997 -1;41197 \
    -1;41699 -1;45439 -1;45552 -1;41227 -1;41717 -1;45453 -1;45553 -1;45789 -1;45878 -1;45950 -1;4\
    6034 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12995 B15168.0;24340 B15168.1;25520 B15168.2;31360 B15168.64;32948 B15168.4;32652 B15168.5;353\
    80 B15168.6;38940 B15168.75;39585 B15168.8;32671 B15168.9;35389 B15168.10;38943 B15168.65;3958\
    7 B15168.12;43955 B15168.13;44076 B15168.14;44331 B15168.76;44457 B15168.16;32857 B15168.17;35\
    524 B15168.18;44902 B15168.77;44997 B15168.20;41197 B15168.21;41699 B15168.22;45439 B15168.23;\
    45552 B15168.24;41227 B15168.25;41717 B15168.26;45453 B15168.27;45553 B15168.28;45789 B15168.2\
    9;45878 B15168.30;45950 B15168.31;46034 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12991 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-241667) 33554432, degreeTerms% "12991 1;12994 -\
    1;25882 -1;28637 -1;29228 -1;33504 -1;32652 -1;35380 -1;38940 -1;39585 -1;33142 -1;38435 -1;36\
    009 -1;39976 -1;43955 -1;44076 -1;44331 -1;44457 -1;37265 -1;41047 -1;41553 -1;45244 -1;41197 \
    -1;41699 -1;45439 -1;45552 -1;42075 -1;45680 -1;42920 -1;45768 -1;45789 -1;45878 -1;45950 -1;4\
    6034 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12994 B15168.0;25882 B15168.33;28637 B15168.34;29228 B15168.35;33504 B15168.36;32652 B15168.5;\
    35380 B15168.6;38940 B15168.75;39585 B15168.8;33142 B15168.37;38435 B15168.38;36009 B15168.39;\
    39976 B15168.40;43955 B15168.13;44076 B15168.14;44331 B15168.76;44457 B15168.16;37265 B15168.4\
    1;41047 B15168.42;41553 B15168.68;45244 B15168.44;41197 B15168.21;41699 B15168.22;45439 B15168\
    .23;45552 B15168.24;42075 B15168.45;45680 B15168.46;42920 B15168.47;45768 B15168.48;45789 B151\
    68.29;45878 B15168.30;45950 B15168.31;46034 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12991 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-432605) 67108864, degreeTerms% "12991 1;12993 -\
    1;25918 -1;28652 -1;29232 -1;33507 -1;32671 -1;35389 -1;38943 -1;39587 -1;33142 -1;38435 -1;36\
    009 -1;39976 -1;43955 -1;44076 -1;44331 -1;44457 -1;37300 -1;41065 -1;41555 -1;45246 -1;41227 \
    -1;41717 -1;45453 -1;45553 -1;42075 -1;45680 -1;42920 -1;45768 -1;45789 -1;45878 -1;45950 -1;4\
    6034 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12993 B15168.0;25918 B15168.49;28652 B15168.50;29232 B15168.51;33507 B15168.52;32671 B15168.9;\
    35389 B15168.10;38943 B15168.65;39587 B15168.12;33142 B15168.37;38435 B15168.38;36009 B15168.3\
    9;39976 B15168.40;43955 B15168.13;44076 B15168.14;44331 B15168.76;44457 B15168.16;37300 B15168\
    .53;41065 B15168.54;41555 B15168.55;45246 B15168.56;41227 B15168.25;41717 B15168.26;45453 B151\
    68.27;45553 B15168.28;42075 B15168.45;45680 B15168.46;42920 B15168.47;45768 B15168.48;45789 B1\
    5168.29;45878 B15168.30;45950 B15168.31;46034 B15168.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12991 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (72619) 33554432, degreeTerms% "12991 1;1299\
    2 -1;30429 -1;32404 -1;38454 -1;44852 -1;32857 -1;35524 -1;44902 -1;44997 -1;37265 -1;4104\
    7 -1;41553 -1;45244 -1;41197 -1;41699 -1;45439 -1;45552 -1;37300 -1;41065 -1;41555 -1;4524\
    6 -1;41227 -1;41717 -1;45453 -1;45553 -1;42075 -1;45680 -1;42920 -1;45768 -1;45789 -1;4587\
    8 -1;45950 -1;46034 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12992 B15168.0;30429 B15168.57;32404 B15168.58;38454 B15168.59;44852 B15168.60;32857 B151\
      68.17;35524 B15168.18;44902 B15168.77;44997 B15168.20;37265 B15168.41;41047 B15168.42;41\
      553 B15168.68;45244 B15168.44;41197 B15168.21;41699 B15168.22;45439 B15168.23;45552 B151\
      68.24;37300 B15168.53;41065 B15168.54;41555 B15168.55;45246 B15168.56;41227 B15168.25;41\
      717 B15168.26;45453 B15168.27;45553 B15168.28;42075 B15168.45;45680 B15168.46;42920 B151\
      68.47;45768 B15168.48;45789 B15168.29;45878 B15168.30;45950 B15168.31;46034 B15168.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12998 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-781233) 33554432, degreeTerms% "12998 1;13003 -\
    1;22391 -1;23832 -1;25526 -1;32950 -1;28642 -2;33505 -2;35392 -2;39589 -2;38434 -1;39974 -1;44\
    077 -1;44458 -1;32406 -1;44853 -1;35533 -1;45006 -1;41058 -2;45245 -2;41724 -2;45554 -2;45681 \
    -1;45769 -1;45879 -1;46035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13003 B15168.0;22391 B15168.61;23832 B15168.62;25526 B15168.2;32950 B15168.4;28642 B15168\
      .34;33505 B15168.36;35392 B15168.6;39589 B15168.8;28642 B15168.50;33505 B15168.52;35392 \
      B15168.10;39589 B15168.12;38434 B15168.38;39974 B15168.40;44077 B15168.14;44458 B15168.1\
      6;32406 B15168.58;44853 B15168.60;35533 B15168.18;45006 B15168.20;41058 B15168.42;45245 \
      B15168.44;41724 B15168.22;45554 B15168.24;41058 B15168.54;45245 B15168.56;41724 B15168.2\
      6;45554 B15168.28;45681 B15168.46;45769 B15168.48;45879 B15168.30;46035 B15168.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12998 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-308077) 33554432, degreeTerms% "12998 1;13002 -\
    1;22935 -1;23832 -1;31364 -1;32950 -1;29227 -2;33505 -2;38941 -2;39589 -2;36007 -1;39974 -1;44\
    330 -1;44458 -1;38452 -1;44853 -1;44920 -1;45006 -1;41550 -2;45245 -2;45455 -2;45554 -2;42918 \
    -1;45769 -1;45951 -1;46035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13002 B15168.0;22935 B15168.63;23832 B15168.62;31364 B15168.64;32950 B15168.4;29227 B1516\
      8.35;33505 B15168.36;38941 B15168.75;39589 B15168.8;29227 B15168.51;33505 B15168.52;3894\
      1 B15168.65;39589 B15168.12;36007 B15168.39;39974 B15168.40;44330 B15168.76;44458 B15168\
      .16;38452 B15168.59;44853 B15168.60;44920 B15168.77;45006 B15168.20;41550 B15168.68;4524\
      5 B15168.44;45455 B15168.23;45554 B15168.24;41550 B15168.55;45245 B15168.56;45455 B15168\
      .27;45554 B15168.28;42918 B15168.47;45769 B15168.48;45951 B15168.31;46035 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12998 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1201101) 67108864, degreeTerms% "12998 1;13001 \
    -1;24362 -1;25526 -1;31364 -1;32950 -1;32692 -2;35392 -2;38941 -2;39589 -2;43957 -1;44077 -1;4\
    4330 -1;44458 -1;32888 -1;35533 -1;44920 -1;45006 -1;41260 -2;41724 -2;45455 -2;45554 -2;4581\
    0 -1;45879 -1;45951 -1;46035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13001 B15168.0;24362 B15168.1;25526 B15168.2;31364 B15168.64;32950 B15168.4;32692 B15168.5;353\
    92 B15168.6;38941 B15168.75;39589 B15168.8;32692 B15168.9;35392 B15168.10;38941 B15168.65;3958\
    9 B15168.12;43957 B15168.13;44077 B15168.14;44330 B15168.76;44458 B15168.16;32888 B15168.17;35\
    533 B15168.18;44920 B15168.77;45006 B15168.20;41260 B15168.21;41724 B15168.22;45455 B15168.23;\
    45554 B15168.24;41260 B15168.25;41724 B15168.26;45455 B15168.27;45554 B15168.28;45810 B15168.6\
    9;45879 B15168.30;45951 B15168.31;46035 B15168.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12998 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-963263) 67108864, degreeTerms% "12998 1;13000 -\
    1;25890 -1;28642 -1;29227 -1;33505 -1;32692 -1;35392 -1;38941 -1;39589 -1;33124 -1;38434 -1;36\
    007 -1;39974 -1;43957 -1;44077 -1;44330 -1;44458 -1;37274 -1;41058 -1;41550 -1;45245 -1;41260 \
    -1;41724 -1;45455 -1;45554 -1;42061 -1;45681 -1;42918 -1;45769 -1;45810 -1;45879 -1;45951 -1;4\
    6035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13000 B15168.74;25890 B15168.33;28642 B15168.34;29227 B15168.35;33505 B15168.36;32692 B15\
      168.5;35392 B15168.6;38941 B15168.75;39589 B15168.8;33124 B15168.37;38434 B15168.38;3600\
      7 B15168.39;39974 B15168.40;43957 B15168.13;44077 B15168.14;44330 B15168.76;44458 B15168\
      .16;37274 B15168.41;41058 B15168.42;41550 B15168.68;45245 B15168.44;41260 B15168.21;4172\
      4 B15168.22;45455 B15168.23;45554 B15168.24;42061 B15168.67;45681 B15168.46;42918 B15168\
      .47;45769 B15168.48;45810 B15168.69;45879 B15168.30;45951 B15168.31;46035 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-963263) 67108864, degreeTerms% "12998 1;13000 -\
    1;25890 -1;28642 -1;29227 -1;33505 -1;32692 -1;35392 -1;38941 -1;39589 -1;33124 -1;38434 -1;36\
    007 -1;39974 -1;43957 -1;44077 -1;44330 -1;44458 -1;37274 -1;41058 -1;41550 -1;45245 -1;41260 \
    -1;41724 -1;45455 -1;45554 -1;42061 -1;45681 -1;42918 -1;45769 -1;45810 -1;45879 -1;45951 -1;4\
    6035 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12998 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-271525) 16777216, degreeTerms% "12998 1;12999 -\
    1;30431 -1;32406 -1;38452 -1;44853 -1;32888 -1;35533 -1;44920 -1;45006 -1;37274 -2;41058 -2;41\
    550 -2;45245 -2;41260 -2;41724 -2;45455 -2;45554 -2;42061 -1;45681 -1;42918 -1;45769 -1;45810 \
    -1;45879 -1;45951 -1;46035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12999 B15168.0;30431 B15168.57;32406 B15168.58;38452 B15168.59;44853 B15168.60;32888 B151\
      68.17;35533 B15168.18;44920 B15168.77;45006 B15168.20;37274 B15168.41;41058 B15168.42;41\
      550 B15168.68;45245 B15168.44;41260 B15168.21;41724 B15168.22;45455 B15168.23;45554 B151\
      68.24;37274 B15168.53;41058 B15168.54;41550 B15168.55;45245 B15168.56;41260 B15168.25;41\
      724 B15168.26;45455 B15168.27;45554 B15168.28;42061 B15168.67;45681 B15168.46;42918 B151\
      68.47;45769 B15168.48;45810 B15168.69;45879 B15168.30;45951 B15168.31;46035 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13004 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-817087) 67108864, degreeTerms% "13004 1;13\
    010 -1;22392 -1;23833 -1;25517 -1;32951 -1;28633 -1;33508 -1;35376 -1;39590 -1;28653 -1;33\
    517 -1;35385 -1;39599 -1;38440 -1;40002 -1;44078 -1;44468 -1;32411 -1;44861 -1;35521 -1;44\
    992 -1;41042 -1;45256 -1;41692 -1;45555 -1;41064 -1;45261 -1;41713 -1;45558 -1;45682 -1;45\
    770 -1;45880 -1;46036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13010 B15168.0;22392 B15168.61;23833 B15168.62;25517 B15168.2;32951 B15168.4;28633 B15168\
      .34;33508 B15168.36;35376 B15168.6;39590 B15168.8;28653 B15168.50;33517 B15168.52;35385 \
      B15168.10;39599 B15168.12;38440 B15168.38;40002 B15168.40;44078 B15168.14;44468 B15168.1\
      6;32411 B15168.58;44861 B15168.60;35521 B15168.18;44992 B15168.20;41042 B15168.42;45256 \
      B15168.44;41692 B15168.22;45555 B15168.24;41064 B15168.54;45261 B15168.56;41713 B15168.2\
      6;45558 B15168.28;45682 B15168.46;45770 B15168.48;45880 B15168.30;46036 B15168.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13004 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-118115) 8388608, degreeTerms% "13004 1;13009 -\
    1;22953 -1;23833 -1;31365 -1;32951 -1;29254 -1;33508 -1;38945 -1;39590 -1;29268 -1;33517 -1;38\
    952 -1;39599 -1;36027 -1;40002 -1;44336 -1;44468 -1;38492 -1;44861 -1;44893 -1;44992 -1;41568 \
    -1;45256 -1;45431 -1;45555 -1;41586 -1;45261 -1;45450 -1;45558 -1;42948 -1;45770 -1;45952 -1;4\
    6036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13009 B15168.0;22953 B15168.63;23833 B15168.62;31365 B15168.64;32951 B15168.4;29254 B15168.35;\
    33508 B15168.36;38945 B15168.7;39590 B15168.8;29268 B15168.51;33517 B15168.52;38952 B15168.11;\
    39599 B15168.12;36027 B15168.39;40002 B15168.40;44336 B15168.15;44468 B15168.16;38492 B15168.5\
    9;44861 B15168.60;44893 B15168.77;44992 B15168.20;41568 B15168.43;45256 B15168.44;45431 B15168\
    .23;45555 B15168.24;41586 B15168.55;45261 B15168.56;45450 B15168.27;45558 B15168.28;42948 B151\
    68.47;45770 B15168.48;45952 B15168.31;46036 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13004 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-786157) 67108864, degreeTerms% "13004 1;13\
    008 -1;24333 -1;25517 -1;31365 -1;32951 -1;32642 -1;35376 -1;38945 -1;39590 -1;32663 -1;35\
    385 -1;38952 -1;39599 -1;43959 -1;44078 -1;44336 -1;44468 -1;32852 -1;35521 -1;44893 -1;44\
    992 -1;41186 -1;41692 -1;45431 -1;45555 -1;41219 -1;41713 -1;45450 -1;45558 -1;45781 -1;45\
    880 -1;45952 -1;46036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13008 B15168.0;24333 B15168.1;25517 B15168.2;31365 B15168.64;32951 B15168.4;32642 B15168.5;353\
    76 B15168.6;38945 B15168.7;39590 B15168.8;32663 B15168.9;35385 B15168.10;38952 B15168.11;3959\
    9 B15168.12;43959 B15168.13;44078 B15168.14;44336 B15168.15;44468 B15168.16;32852 B15168.17;35\
    521 B15168.18;44893 B15168.77;44992 B15168.20;41186 B15168.21;41692 B15168.22;45431 B15168.23;\
    45555 B15168.24;41219 B15168.25;41713 B15168.26;45450 B15168.27;45558 B15168.28;45781 B15168.2\
    9;45880 B15168.30;45952 B15168.31;46036 B15168.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13004 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-20879) 1048576, degreeTerms% "13004 1;1300\
    7 -1;25875 -1;28633 -1;29254 -1;33508 -1;32642 -1;35376 -1;38945 -1;39590 -1;33137 -1;3844\
    0 -1;36027 -1;40002 -1;43959 -1;44078 -1;44336 -1;44468 -1;37261 -1;41042 -1;41568 -1;4525\
    6 -1;41186 -1;41692 -1;45431 -1;45555 -1;42071 -1;45682 -1;42948 -1;45770 -1;45781 -1;4588\
    0 -1;45952 -1;46036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13007 B15168.0;25875 B15168.33;28633 B15168.34;29254 B15168.35;33508 B15168.36;32642 B151\
      68.5;35376 B15168.6;38945 B15168.7;39590 B15168.8;33137 B15168.37;38440 B15168.38;36027 \
      B15168.39;40002 B15168.40;43959 B15168.13;44078 B15168.14;44336 B15168.15;44468 B15168.1\
      6;37261 B15168.41;41042 B15168.42;41568 B15168.43;45256 B15168.44;41186 B15168.21;41692 \
      B15168.22;45431 B15168.23;45555 B15168.24;42071 B15168.45;45682 B15168.46;42948 B15168.4\
      7;45770 B15168.48;45781 B15168.29;45880 B15168.30;45952 B15168.31;46036 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13004 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-582673) 33554432, degreeTerms% "13004 1;13\
    006 -1;25919 -1;28653 -1;29268 -1;33517 -1;32663 -1;35385 -1;38952 -1;39599 -1;33137 -1;38\
    440 -1;36027 -1;40002 -1;43959 -1;44078 -1;44336 -1;44468 -1;37315 -1;41064 -1;41586 -1;45\
    261 -1;41219 -1;41713 -1;45450 -1;45558 -1;42071 -1;45682 -1;42948 -1;45770 -1;45781 -1;45\
    880 -1;45952 -1;46036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13006 B15168.0;25919 B15168.49;28653 B15168.50;29268 B15168.51;33517 B15168.52;32663 B15168.9;\
    35385 B15168.10;38952 B15168.11;39599 B15168.12;33137 B15168.37;38440 B15168.38;36027 B15168.3\
    9;40002 B15168.40;43959 B15168.13;44078 B15168.14;44336 B15168.15;44468 B15168.16;37315 B15168\
    .53;41064 B15168.54;41586 B15168.55;45261 B15168.56;41219 B15168.25;41713 B15168.26;45450 B151\
    68.27;45558 B15168.28;42071 B15168.45;45682 B15168.46;42948 B15168.47;45770 B15168.48;45781 B1\
    5168.29;45880 B15168.30;45952 B15168.31;46036 B15168.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13004 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1545309) 67108864, degreeTerms% "13004 1;1\
    3005 -1;30449 -1;32411 -1;38492 -1;44861 -1;32852 -1;35521 -1;44893 -1;44992 -1;37261 -1;4\
    1042 -1;41568 -1;45256 -1;41186 -1;41692 -1;45431 -1;45555 -1;37315 -1;41064 -1;41586 -1;4\
    5261 -1;41219 -1;41713 -1;45450 -1;45558 -1;42071 -1;45682 -1;42948 -1;45770 -1;45781 -1;4\
    5880 -1;45952 -1;46036 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13005 B15168.0;30449 B15168.57;32411 B15168.58;38492 B15168.59;44861 B15168.60;32852 B151\
      68.17;35521 B15168.18;44893 B15168.77;44992 B15168.20;37261 B15168.41;41042 B15168.42;41\
      568 B15168.43;45256 B15168.44;41186 B15168.21;41692 B15168.22;45431 B15168.23;45555 B151\
      68.24;37315 B15168.53;41064 B15168.54;41586 B15168.55;45261 B15168.56;41219 B15168.25;41\
      713 B15168.26;45450 B15168.27;45558 B15168.28;42071 B15168.45;45682 B15168.46;42948 B151\
      68.47;45770 B15168.48;45781 B15168.29;45880 B15168.30;45952 B15168.31;46036 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15280


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13011 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2438883) 67108864, degreeTerms% "13011 1;13016 \
    -1;22393 -1;23834 -1;25518 -1;32952 -1;28638 -2;33511 -2;35378 -2;39592 -2;38442 -1;40003 -1;4\
    4079 -1;44469 -1;32412 -1;44862 -1;35522 -1;44994 -1;41046 -2;45258 -2;41695 -2;45556 -2;4568\
    3 -1;45771 -1;45881 -1;46037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13016 B15168.0;22393 B15168.61;23834 B15168.62;25518 B15168.2;32952 B15168.4;28638 B15168\
      .34;33511 B15168.36;35378 B15168.6;39592 B15168.8;28638 B15168.50;33511 B15168.52;35378 \
      B15168.10;39592 B15168.12;38442 B15168.38;40003 B15168.40;44079 B15168.14;44469 B15168.1\
      6;32412 B15168.58;44862 B15168.60;35522 B15168.18;44994 B15168.20;41046 B15168.42;45258 \
      B15168.44;41695 B15168.22;45556 B15168.24;41046 B15168.54;45258 B15168.56;41695 B15168.2\
      6;45556 B15168.28;45683 B15168.46;45771 B15168.48;45881 B15168.30;46037 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13011 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2266681) 67108864, degreeTerms% "13011 1;13015 \
    -1;22954 -1;23834 -1;31366 -1;32952 -1;29258 -2;33511 -2;38947 -2;39592 -2;36029 -1;40003 -1;4\
    4337 -1;44469 -1;38493 -1;44862 -1;44896 -1;44994 -1;41575 -2;45258 -2;45434 -2;45556 -2;4294\
    9 -1;45771 -1;45953 -1;46037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13015 B15168.0;22954 B15168.63;23834 B15168.62;31366 B15168.64;32952 B15168.4;29258 B15168.35;\
    33511 B15168.36;38947 B15168.7;39592 B15168.8;29258 B15168.51;33511 B15168.52;38947 B15168.11;\
    39592 B15168.12;36029 B15168.39;40003 B15168.40;44337 B15168.15;44469 B15168.16;38493 B15168.5\
    9;44862 B15168.60;44896 B15168.77;44994 B15168.20;41575 B15168.43;45258 B15168.44;45434 B15168\
    .23;45556 B15168.24;41575 B15168.70;45258 B15168.56;45434 B15168.27;45556 B15168.28;42949 B151\
    68.47;45771 B15168.48;45953 B15168.31;46037 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13011 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1955035) 67108864, degreeTerms% "13011 1;13014 \
    -1;24334 -1;25518 -1;31366 -1;32952 -1;32644 -2;35378 -2;38947 -2;39592 -2;43960 -1;44079 -1;4\
    4337 -1;44469 -1;32853 -1;35522 -1;44896 -1;44994 -1;41189 -2;41695 -2;45434 -2;45556 -2;4578\
    2 -1;45881 -1;45953 -1;46037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13014 B15168.0;24334 B15168.1;25518 B15168.2;31366 B15168.64;32952 B15168.4;32644 B15168.5;353\
    78 B15168.6;38947 B15168.7;39592 B15168.8;32644 B15168.9;35378 B15168.10;38947 B15168.11;3959\
    2 B15168.12;43960 B15168.13;44079 B15168.14;44337 B15168.15;44469 B15168.16;32853 B15168.17;35\
    522 B15168.18;44896 B15168.77;44994 B15168.20;41189 B15168.21;41695 B15168.22;45434 B15168.23;\
    45556 B15168.24;41189 B15168.25;41695 B15168.26;45434 B15168.27;45556 B15168.28;45782 B15168.2\
    9;45881 B15168.30;45953 B15168.31;46037 B15168.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13011 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-771735) 33554432, degreeTerms% "13011 1;13013 -\
    1;25883 -1;28638 -1;29258 -1;33511 -1;32644 -1;35378 -1;38947 -1;39592 -1;33139 -1;38442 -1;36\
    029 -1;40003 -1;43960 -1;44079 -1;44337 -1;44469 -1;37270 -1;41046 -1;41575 -1;45258 -1;41189 \
    -1;41695 -1;45434 -1;45556 -1;42073 -1;45683 -1;42949 -1;45771 -1;45782 -1;45881 -1;45953 -1;4\
    6037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13013 B15168.74;25883 B15168.33;28638 B15168.34;29258 B15168.35;33511 B15168.36;32644 B15\
      168.5;35378 B15168.6;38947 B15168.7;39592 B15168.8;33139 B15168.37;38442 B15168.38;3602\
      9 B15168.39;40003 B15168.40;43960 B15168.13;44079 B15168.14;44337 B15168.15;44469 B15168\
      .16;37270 B15168.41;41046 B15168.42;41575 B15168.43;45258 B15168.44;41189 B15168.21;4169\
      5 B15168.22;45434 B15168.23;45556 B15168.24;42073 B15168.45;45683 B15168.46;42949 B15168\
      .47;45771 B15168.48;45782 B15168.29;45881 B15168.30;45953 B15168.31;46037 B15168.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-771735) 33554432, degreeTerms% "13011 1;13013 -\
    1;25883 -1;28638 -1;29258 -1;33511 -1;32644 -1;35378 -1;38947 -1;39592 -1;33139 -1;38442 -1;36\
    029 -1;40003 -1;43960 -1;44079 -1;44337 -1;44469 -1;37270 -1;41046 -1;41575 -1;45258 -1;41189 \
    -1;41695 -1;45434 -1;45556 -1;42073 -1;45683 -1;42949 -1;45771 -1;45782 -1;45881 -1;45953 -1;4\
    6037 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13011 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1050307) 33554432, degreeTerms% "13011 1;13012 \
    -1;30450 -1;32412 -1;38493 -1;44862 -1;32853 -1;35522 -1;44896 -1;44994 -1;37270 -2;41046 -2;4\
    1575 -2;45258 -2;41189 -2;41695 -2;45434 -2;45556 -2;42073 -1;45683 -1;42949 -1;45771 -1;4578\
    2 -1;45881 -1;45953 -1;46037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13012 B15168.0;30450 B15168.57;32412 B15168.58;38493 B15168.59;44862 B15168.60;32853 B151\
      68.17;35522 B15168.18;44896 B15168.77;44994 B15168.20;37270 B15168.41;41046 B15168.42;41\
      575 B15168.43;45258 B15168.44;41189 B15168.21;41695 B15168.22;45434 B15168.23;45556 B151\
      68.24;37270 B15168.53;41046 B15168.54;41575 B15168.70;45258 B15168.56;41189 B15168.25;41\
      695 B15168.26;45434 B15168.27;45556 B15168.28;42073 B15168.45;45683 B15168.46;42949 B151\
      68.47;45771 B15168.48;45782 B15168.29;45881 B15168.30;45953 B15168.31;46037 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13017 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1148287) 67108864, degreeTerms% "13017 1;13\
    023 -1;22394 -1;23835 -1;25521 -1;32954 -1;28634 -1;33509 -1;35379 -1;39594 -1;28643 -1;33\
    514 -1;35387 -1;39601 -1;38438 -1;39997 -1;44080 -1;44470 -1;32414 -1;44863 -1;35525 -1;44\
    995 -1;41044 -1;45257 -1;41697 -1;45557 -1;41057 -1;45260 -1;41715 -1;45559 -1;45684 -1;45\
    772 -1;45882 -1;46038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13023 B15168.0;22394 B15168.61;23835 B15168.62;25521 B15168.2;32954 B15168.4;28634 B15168\
      .34;33509 B15168.36;35379 B15168.6;39594 B15168.8;28643 B15168.50;33514 B15168.52;35387 \
      B15168.10;39601 B15168.12;38438 B15168.38;39997 B15168.40;44080 B15168.14;44470 B15168.1\
      6;32414 B15168.58;44863 B15168.60;35525 B15168.18;44995 B15168.20;41044 B15168.42;45257 \
      B15168.44;41697 B15168.22;45557 B15168.24;41057 B15168.54;45260 B15168.56;41715 B15168.2\
      6;45559 B15168.28;45684 B15168.46;45772 B15168.48;45882 B15168.30;46038 B15168.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13017 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1016681) 67108864, degreeTerms% "13017 1;13\
    022 -1;22952 -1;23835 -1;31371 -1;32954 -1;29249 -1;33509 -1;38946 -1;39594 -1;29253 -1;33\
    514 -1;38950 -1;39601 -1;36020 -1;39997 -1;44334 -1;44470 -1;38487 -1;44863 -1;44901 -1;44\
    995 -1;41548 -1;45257 -1;45436 -1;45557 -1;41557 -1;45260 -1;45451 -1;45559 -1;42938 -1;45\
    772 -1;45954 -1;46038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13022 B15168.0;22952 B15168.63;23835 B15168.62;31371 B15168.64;32954 B15168.4;29249 B1516\
      8.35;33509 B15168.36;38946 B15168.75;39594 B15168.8;29253 B15168.51;33514 B15168.52;3895\
      0 B15168.65;39601 B15168.12;36020 B15168.39;39997 B15168.40;44334 B15168.76;44470 B15168\
      .16;38487 B15168.59;44863 B15168.60;44901 B15168.77;44995 B15168.20;41548 B15168.43;4525\
      7 B15168.44;45436 B15168.23;45557 B15168.24;41557 B15168.70;45260 B15168.56;45451 B15168\
      .27;45559 B15168.28;42938 B15168.47;45772 B15168.48;45954 B15168.31;46038 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13017 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-575077) 33554432, degreeTerms% "13017 1;13021 -\
    1;24341 -1;25521 -1;31371 -1;32954 -1;32647 -1;35379 -1;38946 -1;39594 -1;32666 -1;35387 -1;38\
    950 -1;39601 -1;43962 -1;44080 -1;44334 -1;44470 -1;32862 -1;35525 -1;44901 -1;44995 -1;41195 \
    -1;41697 -1;45436 -1;45557 -1;41225 -1;41715 -1;45451 -1;45559 -1;45792 -1;45882 -1;45954 -1;4\
    6038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13021 B15168.0;24341 B15168.1;25521 B15168.2;31371 B15168.64;32954 B15168.4;32647 B15168.5;353\
    79 B15168.6;38946 B15168.75;39594 B15168.8;32666 B15168.9;35387 B15168.10;38950 B15168.65;3960\
    1 B15168.12;43962 B15168.13;44080 B15168.14;44334 B15168.76;44470 B15168.16;32862 B15168.17;35\
    525 B15168.18;44901 B15168.77;44995 B15168.20;41195 B15168.21;41697 B15168.22;45436 B15168.23;\
    45557 B15168.24;41225 B15168.25;41715 B15168.26;45451 B15168.27;45559 B15168.28;45792 B15168.2\
    9;45882 B15168.30;45954 B15168.31;46038 B15168.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13017 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-986333) 67108864, degreeTerms% "13017 1;13020 -\
    1;25876 -1;28634 -1;29249 -1;33509 -1;32647 -1;35379 -1;38946 -1;39594 -1;33121 -1;38438 -1;36\
    020 -1;39997 -1;43962 -1;44080 -1;44334 -1;44470 -1;37262 -1;41044 -1;41548 -1;45257 -1;41195 \
    -1;41697 -1;45436 -1;45557 -1;42060 -1;45684 -1;42938 -1;45772 -1;45792 -1;45882 -1;45954 -1;4\
    6038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13020 B15168.0;25876 B15168.33;28634 B15168.34;29249 B15168.35;33509 B15168.36;32647 B15168.5;\
    35379 B15168.6;38946 B15168.75;39594 B15168.8;33121 B15168.37;38438 B15168.38;36020 B15168.39;\
    39997 B15168.40;43962 B15168.13;44080 B15168.14;44334 B15168.76;44470 B15168.16;37262 B15168.4\
    1;41044 B15168.42;41548 B15168.43;45257 B15168.44;41195 B15168.21;41697 B15168.22;45436 B15168\
    .23;45557 B15168.24;42060 B15168.45;45684 B15168.46;42938 B15168.47;45772 B15168.48;45792 B151\
    68.29;45882 B15168.30;45954 B15168.31;46038 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13017 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1073993) 67108864, degreeTerms% "13017 1;1\
    3019 -1;25891 -1;28643 -1;29253 -1;33514 -1;32666 -1;35387 -1;38950 -1;39601 -1;33121 -1;3\
    8438 -1;36020 -1;39997 -1;43962 -1;44080 -1;44334 -1;44470 -1;37279 -1;41057 -1;41557 -1;4\
    5260 -1;41225 -1;41715 -1;45451 -1;45559 -1;42060 -1;45684 -1;42938 -1;45772 -1;45792 -1;4\
    5882 -1;45954 -1;46038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13019 B15168.0;25891 B15168.49;28643 B15168.50;29253 B15168.51;33514 B15168.52;32666 B15168.9;\
    35387 B15168.10;38950 B15168.65;39601 B15168.12;33121 B15168.37;38438 B15168.38;36020 B15168.3\
    9;39997 B15168.40;43962 B15168.13;44080 B15168.14;44334 B15168.76;44470 B15168.16;37279 B15168\
    .53;41057 B15168.54;41557 B15168.70;45260 B15168.56;41225 B15168.25;41715 B15168.26;45451 B151\
    68.27;45559 B15168.28;42060 B15168.45;45684 B15168.46;42938 B15168.47;45772 B15168.48;45792 B1\
    5168.29;45882 B15168.30;45954 B15168.31;46038 B15168.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13017 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-253647) 33554432, degreeTerms% "13017 1;13\
    018 -1;30452 -1;32414 -1;38487 -1;44863 -1;32862 -1;35525 -1;44901 -1;44995 -1;37262 -1;41\
    044 -1;41548 -1;45257 -1;41195 -1;41697 -1;45436 -1;45557 -1;37279 -1;41057 -1;41557 -1;45\
    260 -1;41225 -1;41715 -1;45451 -1;45559 -1;42060 -1;45684 -1;42938 -1;45772 -1;45792 -1;45\
    882 -1;45954 -1;46038 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13018 B15168.0;30452 B15168.57;32414 B15168.58;38487 B15168.59;44863 B15168.60;32862 B151\
      68.17;35525 B15168.18;44901 B15168.77;44995 B15168.20;37262 B15168.41;41044 B15168.42;41\
      548 B15168.43;45257 B15168.44;41195 B15168.21;41697 B15168.22;45436 B15168.23;45557 B151\
      68.24;37279 B15168.53;41057 B15168.54;41557 B15168.70;45260 B15168.56;41225 B15168.25;41\
      715 B15168.26;45451 B15168.27;45559 B15168.28;42060 B15168.45;45684 B15168.46;42938 B151\
      68.47;45772 B15168.48;45792 B15168.29;45882 B15168.30;45954 B15168.31;46038 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13024 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-542041) 67108864, degreeTerms% "13024 1;13029 \
    -1;22395 -1;23836 -1;25527 -1;32957 -1;28639 -2;33512 -2;35390 -2;39604 -2;38437 -1;39995 -1;4\
    4082 -1;44471 -1;32417 -1;44864 -1;35534 -1;45004 -1;41055 -2;45259 -2;41722 -2;45560 -2;4568\
    5 -1;45773 -1;45883 -1;46039 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13029 B15168.0;22395 B15168.61;23836 B15168.62;25527 B15168.2;32957 B15168.4;28639 B15168\
      .34;33512 B15168.36;35390 B15168.6;39604 B15168.8;28639 B15168.50;33512 B15168.52;35390 \
      B15168.10;39604 B15168.12;38437 B15168.38;39995 B15168.40;44082 B15168.14;44471 B15168.1\
      6;32417 B15168.58;44864 B15168.60;35534 B15168.18;45004 B15168.20;41055 B15168.42;45259 \
      B15168.44;41722 B15168.22;45560 B15168.24;41055 B15168.54;45259 B15168.56;41722 B15168.2\
      6;45560 B15168.28;45685 B15168.46;45773 B15168.48;45883 B15168.30;46039 B15168.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13024 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-553251) 33554432, degreeTerms% "13024 1;13028 \
    -1;22951 -1;23836 -1;31375 -1;32957 -1;29248 -2;33512 -2;38948 -2;39604 -2;36018 -1;39995 -1;4\
    4333 -1;44471 -1;38485 -1;44864 -1;44919 -1;45004 -1;41546 -2;45259 -2;45454 -2;45560 -2;4293\
    6 -1;45773 -1;45955 -1;46039 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13028 B15168.0;22951 B15168.63;23836 B15168.62;31375 B15168.3;32957 B15168.4;29248 B15168.35;3\
    3512 B15168.36;38948 B15168.75;39604 B15168.8;29248 B15168.51;33512 B15168.52;38948 B15168.65;\
    39604 B15168.12;36018 B15168.39;39995 B15168.40;44333 B15168.76;44471 B15168.16;38485 B15168.5\
    9;44864 B15168.60;44919 B15168.19;45004 B15168.20;41546 B15168.43;45259 B15168.44;45454 B15168\
    .23;45560 B15168.24;41546 B15168.70;45259 B15168.56;45454 B15168.27;45560 B15168.28;42936 B151\
    68.47;45773 B15168.48;45955 B15168.31;46039 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13024 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-180889) 16777216, degreeTerms% "13024 1;13027 \
    -1;24363 -1;25527 -1;31375 -1;32957 -1;32687 -2;35390 -2;38948 -2;39604 -2;43968 -1;44082 -1;4\
    4333 -1;44471 -1;32899 -1;35534 -1;44919 -1;45004 -1;41258 -2;41722 -2;45454 -2;45560 -2;4581\
    1 -1;45883 -1;45955 -1;46039 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13027 B15168.0;24363 B15168.1;25527 B15168.2;31375 B15168.3;32957 B15168.4;32687 B15168.5;3539\
    0 B15168.6;38948 B15168.75;39604 B15168.8;32687 B15168.9;35390 B15168.10;38948 B15168.65;3960\
    4 B15168.12;43968 B15168.13;44082 B15168.14;44333 B15168.76;44471 B15168.16;32899 B15168.17;35\
    534 B15168.18;44919 B15168.19;45004 B15168.20;41258 B15168.21;41722 B15168.22;45454 B15168.23;\
    45560 B15168.24;41258 B15168.25;41722 B15168.26;45454 B15168.27;45560 B15168.28;45811 B15168.6\
    9;45883 B15168.30;45955 B15168.31;46039 B15168.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13024 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1112829) 67108864, degreeTerms% "13024 1;1\
    3026 -1;25884 -1;28639 -1;29248 -1;33512 -1;32687 -1;35390 -1;38948 -1;39604 -1;33119 -1;3\
    8437 -1;36018 -1;39995 -1;43968 -1;44082 -1;44333 -1;44471 -1;37271 -1;41055 -1;41546 -1;4\
    5259 -1;41258 -1;41722 -1;45454 -1;45560 -1;42058 -1;45685 -1;42936 -1;45773 -1;45811 -1;4\
    5883 -1;45955 -1;46039 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13026 B15168.74;25884 B15168.33;28639 B15168.34;29248 B15168.35;33512 B15168.36;32687 B15\
      168.5;35390 B15168.6;38948 B15168.75;39604 B15168.8;33119 B15168.37;38437 B15168.38;3601\
      8 B15168.39;39995 B15168.40;43968 B15168.13;44082 B15168.14;44333 B15168.76;44471 B15168\
      .16;37271 B15168.41;41055 B15168.42;41546 B15168.43;45259 B15168.44;41258 B15168.21;4172\
      2 B15168.22;45454 B15168.23;45560 B15168.24;42058 B15168.67;45685 B15168.46;42936 B15168\
      .47;45773 B15168.48;45811 B15168.69;45883 B15168.30;45955 B15168.31;46039 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15280
end
end

/- ENReplay.Batches.Degree.B0239 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15296


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13024 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1112829) 67108864, degreeTerms% "13024 1;13\
    026 -1;25884 -1;28639 -1;29248 -1;33512 -1;32687 -1;35390 -1;38948 -1;39604 -1;33119 -1;38\
    437 -1;36018 -1;39995 -1;43968 -1;44082 -1;44333 -1;44471 -1;37271 -1;41055 -1;41546 -1;45\
    259 -1;41258 -1;41722 -1;45454 -1;45560 -1;42058 -1;45685 -1;42936 -1;45773 -1;45811 -1;45\
    883 -1;45955 -1;46039 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13026 B15168.74;25884 B15168.33;28639 B15168.34;29248 B15168.35;33512 B15168.36;32687 B15\
      168.5;35390 B15168.6;38948 B15168.75;39604 B15168.8;33119 B15168.37;38437 B15168.38;3601\
      8 B15168.39;39995 B15168.40;43968 B15168.13;44082 B15168.14;44333 B15168.76;44471 B15168\
      .16;37271 B15168.41;41055 B15168.42;41546 B15168.43;45259 B15168.44;41258 B15168.21;4172\
      2 B15168.22;45454 B15168.23;45560 B15168.24;42058 B15168.67;45685 B15168.46;42936 B15168\
      .47;45773 B15168.48;45811 B15168.69;45883 B15168.30;45955 B15168.31;46039 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13024 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-210703) 16777216, degreeTerms% "13024 1;13025 -\
    1;30455 -1;32417 -1;38485 -1;44864 -1;32899 -1;35534 -1;44919 -1;45004 -1;37271 -2;41055 -2;41\
    546 -2;45259 -2;41258 -2;41722 -2;45454 -2;45560 -2;42058 -1;45685 -1;42936 -1;45773 -1;45811 \
    -1;45883 -1;45955 -1;46039 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13025 B15168.0;30455 B15168.57;32417 B15168.58;38485 B15168.59;44864 B15168.60;32899 B151\
      68.17;35534 B15168.18;44919 B15168.19;45004 B15168.20;37271 B15168.41;41055 B15168.42;41\
      546 B15168.43;45259 B15168.44;41258 B15168.21;41722 B15168.22;45454 B15168.23;45560 B151\
      68.24;37271 B15168.53;41055 B15168.54;41546 B15168.70;45259 B15168.56;41258 B15168.25;41\
      722 B15168.26;45454 B15168.27;45560 B15168.28;42058 B15168.67;45685 B15168.46;42936 B151\
      68.47;45773 B15168.48;45811 B15168.69;45883 B15168.30;45955 B15168.31;46039 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13030 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1382263) 67108864, degreeTerms% "13030 1;13033 \
    -1;22396 -1;23837 -1;25451 -1;32958 -2;28720 -2;33674 -2;35219 -2;39605 -4;38622 -1;40475 -1;4\
    4084 -1;44472 -2;31674 -1;44823 -1;44926 -1;38954 -2;45171 -2;45347 -2;44339 -1;45823 -1;4607\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13033 B15168.79;22396 B15168.80;23837 B15168.81;25451 B15168.82;32958 B15168.83;28720 B15168.8\
    4;33674 B15168.85;35219 B15168.86;39605 B15168.87;28720 B15168.88;33674 B15168.89;35219 B15168\
    .90;39605 B15168.91;38622 B15168.92;40475 B15168.93;44084 B15168.94;44472 B15168.95;31674 B151\
    68.96;44823 B15168.97;32958 B15168.98;44926 B15168.99;38954 B15168.100;45171 B15168.101;39605 \
    B15168.102;45347 B15168.103;38954 B15168.104;45171 B15168.105;39605 B15168.106;45347 B15168.10\
    7;44339 B15168.108;45823 B15168.109;44472 B15168.110;46070 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13030 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-798823) 33554432, degreeTerms% "13030 1;13031 -\
    1;23262 -1;23837 -1;31674 -1;32958 -1;31753 -2;33674 -2;38954 -2;39605 -2;39925 -1;40475 -1;44\
    339 -1;44472 -1;43854 -1;44823 -2;44926 -1;45108 -2;45171 -4;45347 -2;45774 -1;45823 -2;46070 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13031 B15168.79;23262 B15168.112;23837 B15168.81;31674 B15168.113;32958 B15168.83;31753 B15168\
    .114;33674 B15168.85;38954 B15168.115;39605 B15168.87;31753 B15168.116;33674 B15168.89;38954 B\
    15168.117;39605 B15168.91;39925 B15168.118;40475 B15168.93;44339 B15168.119;44472 B15168.95;43\
    854 B15168.120;44823 B15168.97;44823 B15168.121;44926 B15168.99;45108 B15168.122;45171 B15168.\
    101;45171 B15168.123;45347 B15168.103;45108 B15168.124;45171 B15168.105;45171 B15168.125;4534\
    7 B15168.107;45774 B15168.126;45823 B15168.109;45823 B15168.127;46070 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13030 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1382263) 67108864, degreeTerms% "13030 1;13033 \
    -1;22396 -1;25451 -1;31674 -1;32958 -2;28720 -2;35219 -2;38954 -2;39605 -4;38622 -1;44084 -1;4\
    4339 -1;44472 -2;23837 -1;44823 -1;44926 -1;33674 -2;45171 -2;45347 -2;40475 -1;45823 -1;4607\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13033 B15168.79;22396 B15168.80;23837 B15168.81;25451 B15168.82;32958 B15168.83;28720 B15168.8\
    4;33674 B15168.85;35219 B15168.86;39605 B15168.87;28720 B15168.88;33674 B15168.89;35219 B15168\
    .90;39605 B15168.91;38622 B15168.92;40475 B15168.93;44084 B15168.94;44472 B15168.95;31674 B151\
    68.96;44823 B15168.97;32958 B15168.98;44926 B15168.99;38954 B15168.100;45171 B15168.101;39605 \
    B15168.102;45347 B15168.103;38954 B15168.104;45171 B15168.105;39605 B15168.106;45347 B15168.10\
    7;44339 B15168.108;45823 B15168.109;44472 B15168.110;46070 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13030 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (187433) 67108864, degreeTerms% "13030 1;1303\
    2 -1;26048 -1;28720 -2;31753 -2;33674 -2;35219 -1;38954 -2;39605 -2;37030 -1;38622 -2;3992\
    5 -2;40475 -2;44084 -1;44339 -2;44472 -2;45108 -1;45171 -2;45347 -1;45774 -1;45823 -2;4607\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13032 B15168.128;26048 B15168.129;28720 B15168.84;31753 B15168.114;33674 B15168.85;28720 B1516\
    8.130;35219 B15168.86;38954 B15168.115;39605 B15168.87;37030 B15168.131;38622 B15168.92;39925 \
    B15168.118;40475 B15168.93;38622 B15168.132;44084 B15168.94;44339 B15168.119;44472 B15168.95;3\
    1753 B15168.133;38954 B15168.100;45108 B15168.122;45171 B15168.101;33674 B15168.134;39605 B151\
    68.102;45171 B15168.123;45347 B15168.103;39925 B15168.135;44339 B15168.108;45774 B15168.126;45\
    823 B15168.109;40475 B15168.136;44472 B15168.110;45823 B15168.127;46070 B15168.111"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (187433) 67108864, degreeTerms% "13030 1;1303\
    2 -1;26048 -1;28720 -2;31753 -2;33674 -2;35219 -1;38954 -2;39605 -2;37030 -1;38622 -2;3992\
    5 -2;40475 -2;44084 -1;44339 -2;44472 -2;45108 -1;45171 -2;45347 -1;45774 -1;45823 -2;4607\
    0 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13030 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-798823) 33554432, degreeTerms% "13030 1;13031 -\
    1;23262 -1;31674 -1;43854 -1;44823 -2;23837 -1;32958 -1;44926 -1;31753 -2;38954 -2;45108 -2;45\
    171 -4;33674 -2;39605 -2;45347 -2;39925 -1;44339 -1;45774 -1;45823 -2;40475 -1;44472 -1;46070 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13031 B15168.79;23262 B15168.112;23837 B15168.81;31674 B15168.113;32958 B15168.83;31753 B15168\
    .114;33674 B15168.85;38954 B15168.115;39605 B15168.87;31753 B15168.116;33674 B15168.89;38954 B\
    15168.117;39605 B15168.91;39925 B15168.118;40475 B15168.93;44339 B15168.119;44472 B15168.95;43\
    854 B15168.120;44823 B15168.97;44823 B15168.121;44926 B15168.99;45108 B15168.122;45171 B15168.\
    101;45171 B15168.123;45347 B15168.103;45108 B15168.124;45171 B15168.105;45171 B15168.125;4534\
    7 B15168.107;45774 B15168.126;45823 B15168.109;45823 B15168.127;46070 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13034 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1653375) 67108864, degreeTerms% "13034 1;13\
    040 -1;22397 -1;23838 -1;25452 -1;32959 -1;28710 -1;33663 -1;35220 -1;39606 -1;28721 -1;33\
    675 -1;35222 -1;39608 -1;38612 -1;40468 -1;44085 -1;44474 -1;31675 -1;44824 -1;32965 -1;44\
    927 -1;38961 -1;45172 -1;39613 -1;45348 -1;38963 -1;45175 -1;39615 -1;45351 -1;44346 -1;45\
    824 -1;44480 -1;46071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13040 B15168.137;22397 B15168.80;23838 B15168.81;25452 B15168.82;32959 B15168.83;28710 B15168.\
    84;33663 B15168.85;35220 B15168.86;39606 B15168.87;28721 B15168.88;33675 B15168.89;35222 B1516\
    8.90;39608 B15168.91;38612 B15168.92;40468 B15168.93;44085 B15168.94;44474 B15168.95;31675 B15\
    168.96;44824 B15168.97;32965 B15168.98;44927 B15168.99;38961 B15168.100;45172 B15168.101;3961\
    3 B15168.102;45348 B15168.103;38963 B15168.104;45175 B15168.105;39615 B15168.106;45351 B15168.\
    107;44346 B15168.108;45824 B15168.109;44480 B15168.110;46071 B15168.111"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13034 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-378595) 16777216, degreeTerms% "13034 1;13039 -\
    1;23263 -1;23838 -1;31677 -1;32959 -1;31749 -1;33663 -1;38955 -1;39606 -1;31754 -1;33675 -1;38\
    956 -1;39608 -1;39918 -1;40468 -1;44340 -1;44474 -1;43855 -1;44824 -1;44826 -1;44927 -1;45109 \
    -1;45172 -1;45176 -1;45348 -1;45111 -1;45175 -1;45178 -1;45351 -1;45775 -1;45824 -1;45831 -1;4\
    6071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13039 B15168.137;23263 B15168.112;23838 B15168.81;31677 B15168.113;32959 B15168.83;31749 B1516\
    8.114;33663 B15168.85;38955 B15168.115;39606 B15168.87;31754 B15168.116;33675 B15168.89;38956 \
    B15168.117;39608 B15168.91;39918 B15168.118;40468 B15168.93;44340 B15168.119;44474 B15168.95;4\
    3855 B15168.120;44824 B15168.97;44826 B15168.121;44927 B15168.99;45109 B15168.122;45172 B15168\
    .101;45176 B15168.123;45348 B15168.103;45111 B15168.124;45175 B15168.105;45178 B15168.125;4535\
    1 B15168.107;45775 B15168.126;45824 B15168.109;45831 B15168.127;46071 B15168.111"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13034 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-441573) 16777216, degreeTerms% "13034 1;13\
    038 -1;22402 -1;25452 -1;31677 -1;32959 -1;28724 -1;35220 -1;38955 -1;39606 -1;28729 -1;35\
    222 -1;38956 -1;39608 -1;38628 -1;44085 -1;44340 -1;44474 -1;23842 -1;32965 -1;44826 -1;44\
    927 -1;33681 -1;39613 -1;45176 -1;45348 -1;33684 -1;39615 -1;45178 -1;45351 -1;40482 -1;44\
    480 -1;45831 -1;46071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13038 B15168.137;22402 B15168.138;25452 B15168.82;31677 B15168.113;32959 B15168.83;28724 B1516\
    8.130;35220 B15168.86;38955 B15168.115;39606 B15168.87;28729 B15168.139;35222 B15168.90;38956 \
    B15168.117;39608 B15168.91;38628 B15168.132;44085 B15168.94;44340 B15168.119;44474 B15168.95;2\
    3842 B15168.140;32965 B15168.98;44826 B15168.121;44927 B15168.99;33681 B15168.134;39613 B15168\
    .102;45176 B15168.123;45348 B15168.103;33684 B15168.141;39615 B15168.106;45178 B15168.125;4535\
    1 B15168.107;40482 B15168.136;44480 B15168.110;45831 B15168.127;46071 B15168.111"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13034 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-885307) 33554432, degreeTerms% "13034 1;13\
    037 -1;26031 -1;28710 -1;31749 -1;33663 -1;28724 -1;35220 -1;38955 -1;39606 -1;37021 -1;38\
    612 -1;39918 -1;40468 -1;38628 -1;44085 -1;44340 -1;44474 -1;31756 -1;38961 -1;45109 -1;45\
    172 -1;33681 -1;39613 -1;45176 -1;45348 -1;39928 -1;44346 -1;45775 -1;45824 -1;40482 -1;44\
    480 -1;45831 -1;46071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13037 B15168.137;26031 B15168.129;28710 B15168.84;31749 B15168.114;33663 B15168.85;28724 B1516\
    8.130;35220 B15168.86;38955 B15168.115;39606 B15168.87;37021 B15168.131;38612 B15168.92;39918 \
    B15168.118;40468 B15168.93;38628 B15168.132;44085 B15168.94;44340 B15168.119;44474 B15168.95;3\
    1756 B15168.133;38961 B15168.100;45109 B15168.122;45172 B15168.101;33681 B15168.134;39613 B151\
    68.102;45176 B15168.123;45348 B15168.103;39928 B15168.135;44346 B15168.108;45775 B15168.126;45\
    824 B15168.109;40482 B15168.136;44480 B15168.110;45831 B15168.127;46071 B15168.111"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13034 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-333987) 67108864, degreeTerms% "13034 1;13\
    036 -1;26050 -1;28721 -1;31754 -1;33675 -1;28729 -1;35222 -1;38956 -1;39608 -1;37021 -1;38\
    612 -1;39918 -1;40468 -1;38628 -1;44085 -1;44340 -1;44474 -1;31759 -1;38963 -1;45111 -1;45\
    175 -1;33684 -1;39615 -1;45178 -1;45351 -1;39928 -1;44346 -1;45775 -1;45824 -1;40482 -1;44\
    480 -1;45831 -1;46071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13036 B15168.137;26050 B15168.142;28721 B15168.88;31754 B15168.116;33675 B15168.89;28729 B1516\
    8.139;35222 B15168.90;38956 B15168.117;39608 B15168.91;37021 B15168.131;38612 B15168.92;39918 \
    B15168.118;40468 B15168.93;38628 B15168.132;44085 B15168.94;44340 B15168.119;44474 B15168.95;3\
    1759 B15168.143;38963 B15168.104;45111 B15168.124;45175 B15168.105;33684 B15168.141;39615 B151\
    68.106;45178 B15168.125;45351 B15168.107;39928 B15168.135;44346 B15168.108;45775 B15168.126;45\
    824 B15168.109;40482 B15168.136;44480 B15168.110;45831 B15168.127;46071 B15168.111"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13034 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-380721) 8388608, degreeTerms% "13034 1;13035 -\
    1;23265 -1;31675 -1;43855 -1;44824 -1;23842 -1;32965 -1;44826 -1;44927 -1;31756 -1;38961 -1;45\
    109 -1;45172 -1;33681 -1;39613 -1;45176 -1;45348 -1;31759 -1;38963 -1;45111 -1;45175 -1;33684 \
    -1;39615 -1;45178 -1;45351 -1;39928 -1;44346 -1;45775 -1;45824 -1;40482 -1;44480 -1;45831 -1;4\
    6071 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13035 B15168.137;23265 B15168.144;31675 B15168.96;43855 B15168.120;44824 B15168.97;23842 B1516\
    8.140;32965 B15168.98;44826 B15168.121;44927 B15168.99;31756 B15168.133;38961 B15168.100;4510\
    9 B15168.122;45172 B15168.101;33681 B15168.134;39613 B15168.102;45176 B15168.123;45348 B15168.\
    103;31759 B15168.143;38963 B15168.104;45111 B15168.124;45175 B15168.105;33684 B15168.141;3961\
    5 B15168.106;45178 B15168.125;45351 B15168.107;39928 B15168.135;44346 B15168.108;45775 B15168.\
    126;45824 B15168.109;40482 B15168.136;44480 B15168.110;45831 B15168.127;46071 B15168.111"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13041 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-478049) 67108864, degreeTerms% "13041 1;13046 \
    -1;22398 -1;23839 -1;25453 -1;32961 -1;28722 -2;33677 -2;35221 -2;39609 -2;38624 -1;40477 -1;4\
    4086 -1;44475 -1;31653 -1;44825 -1;32962 -1;44929 -1;38958 -2;45174 -2;39610 -2;45350 -2;4434\
    2 -1;45825 -1;44476 -1;46072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13046 B15168.137;22398 B15168.80;23839 B15168.81;25453 B15168.82;32961 B15168.83;28722 B15168.\
    84;33677 B15168.85;35221 B15168.86;39609 B15168.87;28722 B15168.88;33677 B15168.89;35221 B1516\
    8.90;39609 B15168.91;38624 B15168.92;40477 B15168.93;44086 B15168.94;44475 B15168.95;31653 B15\
    168.96;44825 B15168.97;32962 B15168.98;44929 B15168.99;38958 B15168.100;45174 B15168.101;3961\
    0 B15168.102;45350 B15168.103;38958 B15168.104;45174 B15168.105;39610 B15168.106;45350 B15168.\
    107;44342 B15168.108;45825 B15168.109;44476 B15168.110;46072 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13041 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (226573) 33554432, degreeTerms% "13041 1;13045 -\
    1;23264 -1;23839 -1;31678 -1;32961 -1;31755 -2;33677 -2;38957 -2;39609 -2;39926 -1;40477 -1;44\
    341 -1;44475 -1;43844 -1;44825 -1;44827 -1;44929 -1;45110 -2;45174 -2;45177 -2;45350 -2;45776 \
    -1;45825 -1;45829 -1;46072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13045 B15168.137;23264 B15168.112;23839 B15168.81;31678 B15168.113;32961 B15168.83;31755 B1516\
    8.114;33677 B15168.85;38957 B15168.115;39609 B15168.87;31755 B15168.116;33677 B15168.89;38957 \
    B15168.117;39609 B15168.91;39926 B15168.118;40477 B15168.93;44341 B15168.119;44475 B15168.95;4\
    3844 B15168.145;44825 B15168.97;44827 B15168.121;44929 B15168.99;45110 B15168.122;45174 B15168\
    .101;45177 B15168.123;45350 B15168.103;45110 B15168.124;45174 B15168.105;45177 B15168.125;4535\
    0 B15168.107;45776 B15168.126;45825 B15168.109;45829 B15168.127;46072 B15168.111"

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

end EN.Certificate.ReplayDegreeRows.Rows15296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15312


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13041 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-87881) 33554432, degreeTerms% "13041 1;1304\
    4 -1;22400 -1;25453 -1;31678 -1;32961 -1;28727 -2;35221 -2;38957 -2;39609 -2;38625 -1;4408\
    6 -1;44341 -1;44475 -1;23840 -1;32962 -1;44827 -1;44929 -1;33678 -2;39610 -2;45177 -2;4535\
    0 -2;40478 -1;44476 -1;45829 -1;46072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13044 B15168.137;22400 B15168.138;25453 B15168.82;31678 B15168.113;32961 B15168.83;28727 B1516\
    8.130;35221 B15168.86;38957 B15168.115;39609 B15168.87;28727 B15168.139;35221 B15168.90;38957 \
    B15168.117;39609 B15168.91;38625 B15168.132;44086 B15168.94;44341 B15168.119;44475 B15168.95;2\
    3840 B15168.140;32962 B15168.98;44827 B15168.121;44929 B15168.99;33678 B15168.134;39610 B15168\
    .102;45177 B15168.123;45350 B15168.103;33678 B15168.141;39610 B15168.106;45177 B15168.125;4535\
    0 B15168.107;40478 B15168.136;44476 B15168.110;45829 B15168.127;46072 B15168.111"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13041 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-195879) 67108864, degreeTerms% "13041 1;13043 -\
    1;26049 -1;28722 -1;31755 -1;33677 -1;28727 -1;35221 -1;38957 -1;39609 -1;37031 -1;38624 -1;39\
    926 -1;40477 -1;38625 -1;44086 -1;44341 -1;44475 -1;31734 -1;38958 -1;45110 -1;45174 -1;33678 \
    -1;39610 -1;45177 -1;45350 -1;39896 -1;44342 -1;45776 -1;45825 -1;40478 -1;44476 -1;45829 -1;4\
    6072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13043 B15168.128;26049 B15168.129;28722 B15168.84;31755 B15168.114;33677 B15168.85;28727 B1516\
    8.130;35221 B15168.86;38957 B15168.115;39609 B15168.87;37031 B15168.131;38624 B15168.92;39926 \
    B15168.118;40477 B15168.93;38625 B15168.132;44086 B15168.94;44341 B15168.119;44475 B15168.95;3\
    1734 B15168.133;38958 B15168.100;45110 B15168.122;45174 B15168.101;33678 B15168.134;39610 B151\
    68.102;45177 B15168.123;45350 B15168.103;39896 B15168.135;44342 B15168.108;45776 B15168.126;45\
    825 B15168.109;40478 B15168.136;44476 B15168.110;45829 B15168.127;46072 B15168.111"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-195879) 67108864, degreeTerms% "13041 1;13043 -\
    1;26049 -1;28722 -1;31755 -1;33677 -1;28727 -1;35221 -1;38957 -1;39609 -1;37031 -1;38624 -1;39\
    926 -1;40477 -1;38625 -1;44086 -1;44341 -1;44475 -1;31734 -1;38958 -1;45110 -1;45174 -1;33678 \
    -1;39610 -1;45177 -1;45350 -1;39896 -1;44342 -1;45776 -1;45825 -1;40478 -1;44476 -1;45829 -1;4\
    6072 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13041 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-34115) 8388608, degreeTerms% "13041 1;1304\
    2 -1;23244 -1;31653 -1;43844 -1;44825 -1;23840 -1;32962 -1;44827 -1;44929 -1;31734 -2;3895\
    8 -2;45110 -2;45174 -2;33678 -2;39610 -2;45177 -2;45350 -2;39896 -1;44342 -1;45776 -1;4582\
    5 -1;40478 -1;44476 -1;45829 -1;46072 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13042 B15168.137;23244 B15168.144;31653 B15168.96;43844 B15168.145;44825 B15168.97;23840 B1516\
    8.140;32962 B15168.98;44827 B15168.121;44929 B15168.99;31734 B15168.133;38958 B15168.100;4511\
    0 B15168.122;45174 B15168.101;33678 B15168.134;39610 B15168.102;45177 B15168.123;45350 B15168.\
    103;31734 B15168.143;38958 B15168.104;45110 B15168.124;45174 B15168.105;33678 B15168.141;3961\
    0 B15168.106;45177 B15168.125;45350 B15168.107;39896 B15168.135;44342 B15168.108;45776 B15168.\
    126;45825 B15168.109;40478 B15168.136;44476 B15168.110;45829 B15168.127;46072 B15168.111"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13047 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-114919) 67108864, degreeTerms% "13047 1;13050 -\
    1;22401 -1;23841 -1;25455 -1;32964 -2;28728 -2;33680 -2;35224 -2;39612 -4;38626 -1;40480 -1;44\
    087 -1;44478 -2;31661 -1;44829 -1;44932 -1;38960 -2;45183 -2;45355 -2;44344 -1;45830 -1;46073 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13050 B15168.79;22401 B15168.80;23841 B15168.81;25455 B15168.82;32964 B15168.83;28728 B15168.8\
    4;33680 B15168.85;35224 B15168.86;39612 B15168.87;28728 B15168.88;33680 B15168.89;35224 B15168\
    .90;39612 B15168.91;38626 B15168.92;40480 B15168.93;44087 B15168.94;44478 B15168.95;31661 B151\
    68.96;44829 B15168.97;32964 B15168.98;44932 B15168.99;38960 B15168.100;45183 B15168.101;39612 \
    B15168.102;45355 B15168.103;38960 B15168.104;45183 B15168.105;39612 B15168.106;45355 B15168.10\
    7;44344 B15168.108;45830 B15168.109;44478 B15168.110;46073 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13047 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1182983) 67108864, degreeTerms% "13047 1;13048 \
    -1;23251 -1;23841 -1;31661 -1;32964 -1;31744 -2;33680 -2;38960 -2;39612 -2;39911 -1;40480 -1;4\
    4344 -1;44478 -1;43837 -1;44829 -2;44932 -1;45115 -2;45183 -4;45355 -2;45779 -1;45830 -2;4607\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13048 B15168.79;23251 B15168.112;23841 B15168.81;31661 B15168.113;32964 B15168.83;31744 B15168\
    .146;33680 B15168.85;38960 B15168.115;39612 B15168.87;31744 B15168.147;33680 B15168.89;38960 B\
    15168.117;39612 B15168.91;39911 B15168.118;40480 B15168.93;44344 B15168.119;44478 B15168.95;43\
    837 B15168.120;44829 B15168.97;44829 B15168.121;44932 B15168.99;45115 B15168.122;45183 B15168.\
    101;45183 B15168.123;45355 B15168.103;45115 B15168.124;45183 B15168.105;45183 B15168.125;4535\
    5 B15168.107;45779 B15168.126;45830 B15168.109;45830 B15168.127;46073 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13047 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-114919) 67108864, degreeTerms% "13047 1;13050 -\
    1;22401 -1;25455 -1;31661 -1;32964 -2;28728 -2;35224 -2;38960 -2;39612 -4;38626 -1;44087 -1;44\
    344 -1;44478 -2;23841 -1;44829 -1;44932 -1;33680 -2;45183 -2;45355 -2;40480 -1;45830 -1;46073 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13050 B15168.79;22401 B15168.80;23841 B15168.81;25455 B15168.82;32964 B15168.83;28728 B15168.8\
    4;33680 B15168.85;35224 B15168.86;39612 B15168.87;28728 B15168.88;33680 B15168.89;35224 B15168\
    .90;39612 B15168.91;38626 B15168.92;40480 B15168.93;44087 B15168.94;44478 B15168.95;31661 B151\
    68.96;44829 B15168.97;32964 B15168.98;44932 B15168.99;38960 B15168.100;45183 B15168.101;39612 \
    B15168.102;45355 B15168.103;38960 B15168.104;45183 B15168.105;39612 B15168.106;45355 B15168.10\
    7;44344 B15168.108;45830 B15168.109;44478 B15168.110;46073 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13047 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (108791) 33554432, degreeTerms% "13047 1;1304\
    9 -1;26051 -1;28728 -2;31744 -2;33680 -2;35224 -1;38960 -2;39612 -2;37032 -1;38626 -2;3991\
    1 -2;40480 -2;44087 -1;44344 -2;44478 -2;45115 -1;45183 -2;45355 -1;45779 -1;45830 -2;4607\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13049 B15168.128;26051 B15168.129;28728 B15168.84;31744 B15168.146;33680 B15168.85;28728 B1516\
    8.130;35224 B15168.86;38960 B15168.115;39612 B15168.87;37032 B15168.131;38626 B15168.92;39911 \
    B15168.118;40480 B15168.93;38626 B15168.132;44087 B15168.94;44344 B15168.119;44478 B15168.95;3\
    1744 B15168.148;38960 B15168.100;45115 B15168.122;45183 B15168.101;33680 B15168.134;39612 B151\
    68.102;45183 B15168.123;45355 B15168.103;39911 B15168.135;44344 B15168.108;45779 B15168.126;45\
    830 B15168.109;40480 B15168.136;44478 B15168.110;45830 B15168.127;46073 B15168.111"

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
noncomputable def row8 : WeightedRow := ⟨mkRat (108791) 33554432, degreeTerms% "13047 1;1304\
    9 -1;26051 -1;28728 -2;31744 -2;33680 -2;35224 -1;38960 -2;39612 -2;37032 -1;38626 -2;3991\
    1 -2;40480 -2;44087 -1;44344 -2;44478 -2;45115 -1;45183 -2;45355 -1;45779 -1;45830 -2;4607\
    3 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13047 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1182983) 67108864, degreeTerms% "13047 1;13048 \
    -1;23251 -1;31661 -1;43837 -1;44829 -2;23841 -1;32964 -1;44932 -1;31744 -2;38960 -2;45115 -2;4\
    5183 -4;33680 -2;39612 -2;45355 -2;39911 -1;44344 -1;45779 -1;45830 -2;40480 -1;44478 -1;4607\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13048 B15168.79;23251 B15168.112;23841 B15168.81;31661 B15168.113;32964 B15168.83;31744 B15168\
    .146;33680 B15168.85;38960 B15168.115;39612 B15168.87;31744 B15168.147;33680 B15168.89;38960 B\
    15168.117;39612 B15168.91;39911 B15168.118;40480 B15168.93;44344 B15168.119;44478 B15168.95;43\
    837 B15168.120;44829 B15168.97;44829 B15168.121;44932 B15168.99;45115 B15168.122;45183 B15168.\
    101;45183 B15168.123;45355 B15168.103;45115 B15168.124;45183 B15168.105;45183 B15168.125;4535\
    5 B15168.107;45779 B15168.126;45830 B15168.109;45830 B15168.127;46073 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13051 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-29077) 8388608, degreeTerms% "13051 1;1305\
    4 -1;22403 -1;23843 -1;25456 -1;32967 -2;28725 -2;33682 -2;35223 -2;39617 -4;38627 -1;4048\
    1 -1;44088 -1;44482 -2;31679 -1;44828 -1;44930 -1;38965 -2;45180 -2;45353 -2;44348 -1;4583\
    2 -1;46074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13054 B15168.79;22403 B15168.80;23843 B15168.81;25456 B15168.82;32967 B15168.83;28725 B15168.8\
    4;33682 B15168.85;35223 B15168.86;39617 B15168.87;28725 B15168.88;33682 B15168.89;35223 B15168\
    .90;39617 B15168.91;38627 B15168.92;40481 B15168.93;44088 B15168.94;44482 B15168.95;31679 B151\
    68.96;44828 B15168.97;32967 B15168.98;44930 B15168.99;38965 B15168.100;45180 B15168.101;39617 \
    B15168.102;45353 B15168.103;38965 B15168.104;45180 B15168.105;39617 B15168.106;45353 B15168.10\
    7;44348 B15168.108;45832 B15168.109;44482 B15168.110;46074 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13051 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-467981) 33554432, degreeTerms% "13051 1;13052 \
    -1;23266 -1;23843 -1;31679 -1;32967 -1;31757 -2;33682 -2;38965 -2;39617 -2;39927 -1;40481 -1;4\
    4348 -1;44482 -1;43856 -1;44828 -2;44930 -1;45113 -2;45180 -4;45353 -2;45780 -1;45832 -2;4607\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13052 B15168.79;23266 B15168.112;23843 B15168.81;31679 B15168.113;32967 B15168.83;31757 B15168\
    .114;33682 B15168.85;38965 B15168.115;39617 B15168.87;31757 B15168.116;33682 B15168.89;38965 B\
    15168.117;39617 B15168.91;39927 B15168.118;40481 B15168.93;44348 B15168.119;44482 B15168.95;43\
    856 B15168.120;44828 B15168.97;44828 B15168.121;44930 B15168.99;45113 B15168.122;45180 B15168.\
    101;45180 B15168.123;45353 B15168.103;45113 B15168.124;45180 B15168.105;45180 B15168.125;4535\
    3 B15168.107;45780 B15168.126;45832 B15168.109;45832 B15168.127;46074 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13051 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-29077) 8388608, degreeTerms% "13051 1;1305\
    4 -1;22403 -1;25456 -1;31679 -1;32967 -2;28725 -2;35223 -2;38965 -2;39617 -4;38627 -1;4408\
    8 -1;44348 -1;44482 -2;23843 -1;44828 -1;44930 -1;33682 -2;45180 -2;45353 -2;40481 -1;4583\
    2 -1;46074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13054 B15168.79;22403 B15168.80;23843 B15168.81;25456 B15168.82;32967 B15168.83;28725 B15168.8\
    4;33682 B15168.85;35223 B15168.86;39617 B15168.87;28725 B15168.88;33682 B15168.89;35223 B15168\
    .90;39617 B15168.91;38627 B15168.92;40481 B15168.93;44088 B15168.94;44482 B15168.95;31679 B151\
    68.96;44828 B15168.97;32967 B15168.98;44930 B15168.99;38965 B15168.100;45180 B15168.101;39617 \
    B15168.102;45353 B15168.103;38965 B15168.104;45180 B15168.105;39617 B15168.106;45353 B15168.10\
    7;44348 B15168.108;45832 B15168.109;44482 B15168.110;46074 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13051 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-9671) 2097152, degreeTerms% "13051 1;13053 -1;\
    26039 -1;28725 -2;31757 -2;33682 -2;35223 -1;38965 -2;39617 -2;37012 -1;38627 -2;39927 -2;4048\
    1 -2;44088 -1;44348 -2;44482 -2;45113 -1;45180 -2;45353 -1;45780 -1;45832 -2;46074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13053 B15168.128;26039 B15168.129;28725 B15168.84;31757 B15168.114;33682 B15168.85;28725 B1516\
    8.130;35223 B15168.86;38965 B15168.115;39617 B15168.87;37012 B15168.131;38627 B15168.92;39927 \
    B15168.118;40481 B15168.93;38627 B15168.132;44088 B15168.94;44348 B15168.119;44482 B15168.95;3\
    1757 B15168.133;38965 B15168.100;45113 B15168.122;45180 B15168.101;33682 B15168.134;39617 B151\
    68.102;45180 B15168.123;45353 B15168.103;39927 B15168.135;44348 B15168.108;45780 B15168.126;45\
    832 B15168.109;40481 B15168.136;44482 B15168.110;45832 B15168.127;46074 B15168.111"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-9671) 2097152, degreeTerms% "13051 1;13053 -1;\
    26039 -1;28725 -2;31757 -2;33682 -2;35223 -1;38965 -2;39617 -2;37012 -1;38627 -2;39927 -2;4048\
    1 -2;44088 -1;44348 -2;44482 -2;45113 -1;45180 -2;45353 -1;45780 -1;45832 -2;46074 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13051 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-467981) 33554432, degreeTerms% "13051 1;13052 \
    -1;23266 -1;31679 -1;43856 -1;44828 -2;23843 -1;32967 -1;44930 -1;31757 -2;38965 -2;45113 -2;4\
    5180 -4;33682 -2;39617 -2;45353 -2;39927 -1;44348 -1;45780 -1;45832 -2;40481 -1;44482 -1;4607\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13052 B15168.79;23266 B15168.112;23843 B15168.81;31679 B15168.113;32967 B15168.83;31757 B15168\
    .114;33682 B15168.85;38965 B15168.115;39617 B15168.87;31757 B15168.116;33682 B15168.89;38965 B\
    15168.117;39617 B15168.91;39927 B15168.118;40481 B15168.93;44348 B15168.119;44482 B15168.95;43\
    856 B15168.120;44828 B15168.97;44828 B15168.121;44930 B15168.99;45113 B15168.122;45180 B15168.\
    101;45180 B15168.123;45353 B15168.103;45113 B15168.124;45180 B15168.105;45180 B15168.125;4535\
    3 B15168.107;45780 B15168.126;45832 B15168.109;45832 B15168.127;46074 B15168.111"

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

end EN.Certificate.ReplayDegreeRows.Rows15312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15328


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13055 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-991125) 67108864, degreeTerms% "13055 1;13061 -\
    1;22404 -1;23844 -1;25457 -1;32968 -1;28709 -1;33662 -1;35225 -1;39618 -1;28730 -1;33685 -1;35\
    239 -1;39641 -1;38610 -1;40466 -1;44089 -1;44483 -1;31680 -1;44831 -1;33009 -1;44933 -1;39017 \
    -1;45184 -1;39681 -1;45356 -1;39026 -1;45217 -1;39690 -1;45389 -1;44391 -1;45833 -1;44512 -1;4\
    6075 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13061 B15168.137;22404 B15168.80;23844 B15168.81;25457 B15168.82;32968 B15168.83;28709 B15168.\
    84;33662 B15168.85;35225 B15168.86;39618 B15168.87;28730 B15168.88;33685 B15168.89;35239 B1516\
    8.90;39641 B15168.91;38610 B15168.92;40466 B15168.93;44089 B15168.94;44483 B15168.95;31680 B15\
    168.96;44831 B15168.97;33009 B15168.98;44933 B15168.99;39017 B15168.100;45184 B15168.101;3968\
    1 B15168.102;45356 B15168.103;39026 B15168.104;45217 B15168.105;39690 B15168.106;45389 B15168.\
    107;44391 B15168.108;45833 B15168.109;44512 B15168.110;46075 B15168.111"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13055 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1229655) 67108864, degreeTerms% "13055 1;13\
    060 -1;23267 -1;23844 -1;31691 -1;32968 -1;31748 -1;33662 -1;38966 -1;39618 -1;31760 -1;33\
    685 -1;38977 -1;39641 -1;39916 -1;40466 -1;44349 -1;44483 -1;43857 -1;44831 -1;44848 -1;44\
    933 -1;45108 -1;45184 -1;45226 -1;45356 -1;45122 -1;45217 -1;45241 -1;45389 -1;45781 -1;45\
    833 -1;45880 -1;46075 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13060 B15168.137;23267 B15168.112;23844 B15168.81;31691 B15168.113;32968 B15168.83;31748 B1516\
    8.114;33662 B15168.85;38966 B15168.115;39618 B15168.87;31760 B15168.116;33685 B15168.89;38977 \
    B15168.117;39641 B15168.91;39916 B15168.118;40466 B15168.93;44349 B15168.119;44483 B15168.95;4\
    3857 B15168.120;44831 B15168.97;44848 B15168.121;44933 B15168.99;45108 B15168.149;45184 B15168\
    .101;45226 B15168.123;45356 B15168.103;45122 B15168.124;45217 B15168.105;45241 B15168.125;4538\
    9 B15168.107;45781 B15168.126;45833 B15168.109;45880 B15168.127;46075 B15168.111"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13055 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-469697) 33554432, degreeTerms% "13055 1;13059 -\
    1;22431 -1;25457 -1;31691 -1;32968 -1;28754 -1;35225 -1;38966 -1;39618 -1;28774 -1;35239 -1;38\
    977 -1;39641 -1;38655 -1;44089 -1;44349 -1;44483 -1;23867 -1;33009 -1;44848 -1;44933 -1;33730 \
    -1;39681 -1;45226 -1;45356 -1;33739 -1;39690 -1;45241 -1;45389 -1;40500 -1;44512 -1;45880 -1;4\
    6075 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13059 B15168.137;22431 B15168.138;25457 B15168.82;31691 B15168.113;32968 B15168.83;28754 B1516\
    8.130;35225 B15168.86;38966 B15168.115;39618 B15168.87;28774 B15168.139;35239 B15168.90;38977 \
    B15168.117;39641 B15168.91;38655 B15168.132;44089 B15168.94;44349 B15168.119;44483 B15168.95;2\
    3867 B15168.140;33009 B15168.98;44848 B15168.121;44933 B15168.99;33730 B15168.134;39681 B15168\
    .102;45226 B15168.123;45356 B15168.103;33739 B15168.141;39690 B15168.106;45241 B15168.125;4538\
    9 B15168.107;40500 B15168.136;44512 B15168.110;45880 B15168.127;46075 B15168.111"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13055 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-574647) 33554432, degreeTerms% "13055 1;13058 -\
    1;26027 -1;28709 -1;31748 -1;33662 -1;28754 -1;35225 -1;38966 -1;39618 -1;37015 -1;38610 -1;39\
    916 -1;40466 -1;38655 -1;44089 -1;44349 -1;44483 -1;31753 -1;39017 -1;45108 -1;45184 -1;33730 \
    -1;39681 -1;45226 -1;45356 -1;39937 -1;44391 -1;45781 -1;45833 -1;40500 -1;44512 -1;45880 -1;4\
    6075 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13058 B15168.137;26027 B15168.129;28709 B15168.84;31748 B15168.114;33662 B15168.85;28754 B1516\
    8.130;35225 B15168.86;38966 B15168.115;39618 B15168.87;37015 B15168.131;38610 B15168.92;39916 \
    B15168.118;40466 B15168.93;38655 B15168.132;44089 B15168.94;44349 B15168.119;44483 B15168.95;3\
    1753 B15168.148;39017 B15168.100;45108 B15168.149;45184 B15168.101;33730 B15168.134;39681 B151\
    68.102;45226 B15168.123;45356 B15168.103;39937 B15168.135;44391 B15168.108;45781 B15168.126;45\
    833 B15168.109;40500 B15168.136;44512 B15168.110;45880 B15168.127;46075 B15168.111"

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

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13055 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1016137) 67108864, degreeTerms% "13055 1;13\
    057 -1;26057 -1;28730 -1;31760 -1;33685 -1;28774 -1;35239 -1;38977 -1;39641 -1;37015 -1;38\
    610 -1;39916 -1;40466 -1;38655 -1;44089 -1;44349 -1;44483 -1;31768 -1;39026 -1;45122 -1;45\
    217 -1;33739 -1;39690 -1;45241 -1;45389 -1;39937 -1;44391 -1;45781 -1;45833 -1;40500 -1;44\
    512 -1;45880 -1;46075 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13057 B15168.137;26057 B15168.142;28730 B15168.88;31760 B15168.116;33685 B15168.89;28774 B1516\
    8.139;35239 B15168.90;38977 B15168.117;39641 B15168.91;37015 B15168.131;38610 B15168.92;39916 \
    B15168.118;40466 B15168.93;38655 B15168.132;44089 B15168.94;44349 B15168.119;44483 B15168.95;3\
    1768 B15168.143;39026 B15168.104;45122 B15168.124;45217 B15168.105;33739 B15168.141;39690 B151\
    68.106;45241 B15168.125;45389 B15168.107;39937 B15168.135;44391 B15168.108;45781 B15168.126;45\
    833 B15168.109;40500 B15168.136;44512 B15168.110;45880 B15168.127;46075 B15168.111"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13055 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-653205) 33554432, degreeTerms% "13055 1;13056 -\
    1;23276 -1;31680 -1;43857 -1;44831 -1;23867 -1;33009 -1;44848 -1;44933 -1;31753 -1;39017 -1;45\
    108 -1;45184 -1;33730 -1;39681 -1;45226 -1;45356 -1;31768 -1;39026 -1;45122 -1;45217 -1;33739 \
    -1;39690 -1;45241 -1;45389 -1;39937 -1;44391 -1;45781 -1;45833 -1;40500 -1;44512 -1;45880 -1;4\
    6075 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13056 B15168.137;23276 B15168.144;31680 B15168.96;43857 B15168.120;44831 B15168.97;23867 B1516\
    8.140;33009 B15168.98;44848 B15168.121;44933 B15168.99;31753 B15168.148;39017 B15168.100;4510\
    8 B15168.149;45184 B15168.101;33730 B15168.134;39681 B15168.102;45226 B15168.123;45356 B15168.\
    103;31768 B15168.143;39026 B15168.104;45122 B15168.124;45217 B15168.105;33739 B15168.141;3969\
    0 B15168.106;45241 B15168.125;45389 B15168.107;39937 B15168.135;44391 B15168.108;45781 B15168.\
    126;45833 B15168.109;40500 B15168.136;44512 B15168.110;45880 B15168.127;46075 B15168.111"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13062 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-905997) 33554432, degreeTerms% "13062 1;13067 -\
    1;22405 -1;23845 -1;25458 -1;32969 -1;28711 -2;33664 -2;35227 -2;39620 -2;38611 -1;40467 -1;44\
    090 -1;44484 -1;31681 -1;44833 -1;33010 -1;44936 -1;39019 -2;45187 -2;39683 -2;45359 -2;44392 \
    -1;45834 -1;44513 -1;46076 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13067 B15168.137;22405 B15168.80;23845 B15168.81;25458 B15168.82;32969 B15168.83;28711 B15168.\
    84;33664 B15168.85;35227 B15168.86;39620 B15168.87;28711 B15168.88;33664 B15168.89;35227 B1516\
    8.90;39620 B15168.91;38611 B15168.92;40467 B15168.93;44090 B15168.94;44484 B15168.95;31681 B15\
    168.96;44833 B15168.97;33010 B15168.98;44936 B15168.99;39019 B15168.100;45187 B15168.101;3968\
    3 B15168.102;45359 B15168.103;39019 B15168.104;45187 B15168.105;39683 B15168.106;45359 B15168.\
    107;44392 B15168.108;45834 B15168.109;44513 B15168.110;46076 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13062 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1851355) 67108864, degreeTerms% "13062 1;13066 \
    -1;23268 -1;23845 -1;31692 -1;32969 -1;31750 -2;33664 -2;38967 -2;39620 -2;39917 -1;40467 -1;4\
    4350 -1;44484 -1;43858 -1;44833 -1;44850 -1;44936 -1;45111 -2;45187 -2;45228 -2;45359 -2;4578\
    2 -1;45834 -1;45881 -1;46076 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13066 B15168.137;23268 B15168.112;23845 B15168.81;31692 B15168.113;32969 B15168.83;31750 B1516\
    8.114;33664 B15168.85;38967 B15168.115;39620 B15168.87;31750 B15168.116;33664 B15168.89;38967 \
    B15168.117;39620 B15168.91;39917 B15168.118;40467 B15168.93;44350 B15168.119;44484 B15168.95;4\
    3858 B15168.120;44833 B15168.97;44850 B15168.121;44936 B15168.99;45111 B15168.149;45187 B15168\
    .101;45228 B15168.123;45359 B15168.103;45111 B15168.150;45187 B15168.105;45228 B15168.125;4535\
    9 B15168.107;45782 B15168.126;45834 B15168.109;45881 B15168.127;46076 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13062 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-442685) 16777216, degreeTerms% "13062 1;13065 -\
    1;22432 -1;25458 -1;31692 -1;32969 -1;28759 -2;35227 -2;38967 -2;39620 -2;38657 -1;44090 -1;44\
    350 -1;44484 -1;23868 -1;33010 -1;44850 -1;44936 -1;33733 -2;39683 -2;45228 -2;45359 -2;40502 \
    -1;44513 -1;45881 -1;46076 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13065 B15168.137;22432 B15168.138;25458 B15168.82;31692 B15168.113;32969 B15168.83;28759 B1516\
    8.130;35227 B15168.86;38967 B15168.115;39620 B15168.87;28759 B15168.139;35227 B15168.90;38967 \
    B15168.117;39620 B15168.91;38657 B15168.132;44090 B15168.94;44350 B15168.119;44484 B15168.95;2\
    3868 B15168.140;33010 B15168.98;44850 B15168.121;44936 B15168.99;33733 B15168.134;39683 B15168\
    .102;45228 B15168.123;45359 B15168.103;33733 B15168.141;39683 B15168.106;45228 B15168.125;4535\
    9 B15168.107;40502 B15168.136;44513 B15168.110;45881 B15168.127;46076 B15168.111"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13062 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1509865) 67108864, degreeTerms% "13062 1;13\
    064 -1;26033 -1;28711 -1;31750 -1;33664 -1;28759 -1;35227 -1;38967 -1;39620 -1;37018 -1;38\
    611 -1;39917 -1;40467 -1;38657 -1;44090 -1;44350 -1;44484 -1;31759 -1;39019 -1;45111 -1;45\
    187 -1;33733 -1;39683 -1;45228 -1;45359 -1;39939 -1;44392 -1;45782 -1;45834 -1;40502 -1;44\
    513 -1;45881 -1;46076 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13064 B15168.128;26033 B15168.129;28711 B15168.84;31750 B15168.114;33664 B15168.85;28759 B1516\
    8.130;35227 B15168.86;38967 B15168.115;39620 B15168.87;37018 B15168.131;38611 B15168.92;39917 \
    B15168.118;40467 B15168.93;38657 B15168.132;44090 B15168.94;44350 B15168.119;44484 B15168.95;3\
    1759 B15168.148;39019 B15168.100;45111 B15168.149;45187 B15168.101;33733 B15168.134;39683 B151\
    68.102;45228 B15168.123;45359 B15168.103;39939 B15168.135;44392 B15168.108;45782 B15168.126;45\
    834 B15168.109;40502 B15168.136;44513 B15168.110;45881 B15168.127;46076 B15168.111"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1509865) 67108864, degreeTerms% "13062 1;1\
    3064 -1;26033 -1;28711 -1;31750 -1;33664 -1;28759 -1;35227 -1;38967 -1;39620 -1;37018 -1;3\
    8611 -1;39917 -1;40467 -1;38657 -1;44090 -1;44350 -1;44484 -1;31759 -1;39019 -1;45111 -1;4\
    5187 -1;33733 -1;39683 -1;45228 -1;45359 -1;39939 -1;44392 -1;45782 -1;45834 -1;40502 -1;4\
    4513 -1;45881 -1;46076 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13062 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1397869) 67108864, degreeTerms% "13062 1;1\
    3063 -1;23277 -1;31681 -1;43858 -1;44833 -1;23868 -1;33010 -1;44850 -1;44936 -1;31759 -2;3\
    9019 -2;45111 -2;45187 -2;33733 -2;39683 -2;45228 -2;45359 -2;39939 -1;44392 -1;45782 -1;4\
    5834 -1;40502 -1;44513 -1;45881 -1;46076 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13063 B15168.137;23277 B15168.144;31681 B15168.96;43858 B15168.120;44833 B15168.97;23868 B1516\
    8.140;33010 B15168.98;44850 B15168.121;44936 B15168.99;31759 B15168.148;39019 B15168.100;4511\
    1 B15168.149;45187 B15168.101;33733 B15168.134;39683 B15168.102;45228 B15168.123;45359 B15168.\
    103;31759 B15168.151;39019 B15168.104;45111 B15168.150;45187 B15168.105;33733 B15168.141;3968\
    3 B15168.106;45228 B15168.125;45359 B15168.107;39939 B15168.135;44392 B15168.108;45782 B15168.\
    126;45834 B15168.109;40502 B15168.136;44513 B15168.110;45881 B15168.127;46076 B15168.111"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13068 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (441603) 67108864, degreeTerms% "13068 1;13074 -\
    1;22406 -1;23846 -1;25459 -1;32971 -1;28712 -1;33666 -1;35226 -1;39621 -1;28731 -1;33687 -1;35\
    234 -1;39642 -1;38614 -1;40469 -1;44091 -1;44485 -1;31654 -1;44832 -1;32997 -1;44935 -1;38999 \
    -1;45186 -1;39663 -1;45358 -1;39001 -1;45208 -1;39665 -1;45381 -1;44373 -1;45835 -1;44502 -1;4\
    6077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13074 B15168.137;22406 B15168.80;23846 B15168.81;25459 B15168.82;32971 B15168.83;28712 B15168.\
    84;33666 B15168.85;35226 B15168.86;39621 B15168.87;28731 B15168.88;33687 B15168.89;35234 B1516\
    8.90;39642 B15168.91;38614 B15168.92;40469 B15168.93;44091 B15168.94;44485 B15168.95;31654 B15\
    168.96;44832 B15168.97;32997 B15168.98;44935 B15168.99;38999 B15168.100;45186 B15168.101;3966\
    3 B15168.102;45358 B15168.103;39001 B15168.104;45208 B15168.105;39665 B15168.106;45381 B15168.\
    107;44373 B15168.108;45835 B15168.109;44502 B15168.110;46077 B15168.111"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13068 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (124635) 16777216, degreeTerms% "13068 1;13073 -\
    1;23269 -1;23846 -1;31693 -1;32971 -1;31751 -1;33666 -1;38968 -1;39621 -1;31761 -1;33687 -1;38\
    978 -1;39642 -1;39919 -1;40469 -1;44351 -1;44485 -1;43846 -1;44832 -1;44849 -1;44935 -1;45110 \
    -1;45186 -1;45227 -1;45358 -1;45117 -1;45208 -1;45235 -1;45381 -1;45783 -1;45835 -1;45875 -1;4\
    6077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13073 B15168.137;23269 B15168.112;23846 B15168.81;31693 B15168.113;32971 B15168.83;31751 B1516\
    8.114;33666 B15168.85;38968 B15168.115;39621 B15168.87;31761 B15168.116;33687 B15168.89;38978 \
    B15168.117;39642 B15168.91;39919 B15168.118;40469 B15168.93;44351 B15168.119;44485 B15168.95;4\
    3846 B15168.145;44832 B15168.97;44849 B15168.121;44935 B15168.99;45110 B15168.149;45186 B15168\
    .101;45227 B15168.123;45358 B15168.103;45117 B15168.124;45208 B15168.105;45235 B15168.125;4538\
    1 B15168.107;45783 B15168.126;45835 B15168.109;45875 B15168.127;46077 B15168.111"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13068 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-406945) 16777216, degreeTerms% "13068 1;13\
    072 -1;22426 -1;25459 -1;31693 -1;32971 -1;28757 -1;35226 -1;38968 -1;39621 -1;28771 -1;35\
    234 -1;38978 -1;39642 -1;38646 -1;44091 -1;44351 -1;44485 -1;23861 -1;32997 -1;44849 -1;44\
    935 -1;33715 -1;39663 -1;45227 -1;45358 -1;33718 -1;39665 -1;45235 -1;45381 -1;40493 -1;44\
    502 -1;45875 -1;46077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13072 B15168.137;22426 B15168.138;25459 B15168.82;31693 B15168.113;32971 B15168.83;28757 B1516\
    8.130;35226 B15168.86;38968 B15168.115;39621 B15168.87;28771 B15168.139;35234 B15168.90;38978 \
    B15168.117;39642 B15168.91;38646 B15168.132;44091 B15168.94;44351 B15168.119;44485 B15168.95;2\
    3861 B15168.140;32997 B15168.98;44849 B15168.121;44935 B15168.99;33715 B15168.134;39663 B15168\
    .102;45227 B15168.123;45358 B15168.103;33718 B15168.141;39665 B15168.106;45235 B15168.125;4538\
    1 B15168.107;40493 B15168.136;44502 B15168.110;45875 B15168.127;46077 B15168.111"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13068 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (443703) 67108864, degreeTerms% "13068 1;13071 -\
    1;26032 -1;28712 -1;31751 -1;33666 -1;28757 -1;35226 -1;38968 -1;39621 -1;37022 -1;38614 -1;39\
    919 -1;40469 -1;38646 -1;44091 -1;44351 -1;44485 -1;31734 -1;38999 -1;45110 -1;45186 -1;33715 \
    -1;39663 -1;45227 -1;45358 -1;39899 -1;44373 -1;45783 -1;45835 -1;40493 -1;44502 -1;45875 -1;4\
    6077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13071 B15168.137;26032 B15168.129;28712 B15168.84;31751 B15168.114;33666 B15168.85;28757 B1516\
    8.130;35226 B15168.86;38968 B15168.115;39621 B15168.87;37022 B15168.131;38614 B15168.92;39919 \
    B15168.118;40469 B15168.93;38646 B15168.132;44091 B15168.94;44351 B15168.119;44485 B15168.95;3\
    1734 B15168.148;38999 B15168.100;45110 B15168.149;45186 B15168.101;33715 B15168.134;39663 B151\
    68.102;45227 B15168.123;45358 B15168.103;39899 B15168.135;44373 B15168.108;45783 B15168.126;45\
    835 B15168.109;40493 B15168.136;44502 B15168.110;45875 B15168.127;46077 B15168.111"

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

end EN.Certificate.ReplayDegreeRows.Rows15328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15344


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13068 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-41339) 16777216, degreeTerms% "13068 1;1307\
    0 -1;26053 -1;28731 -1;31761 -1;33687 -1;28771 -1;35234 -1;38978 -1;39642 -1;37022 -1;3861\
    4 -1;39919 -1;40469 -1;38646 -1;44091 -1;44351 -1;44485 -1;31737 -1;39001 -1;45117 -1;4520\
    8 -1;33718 -1;39665 -1;45235 -1;45381 -1;39899 -1;44373 -1;45783 -1;45835 -1;40493 -1;4450\
    2 -1;45875 -1;46077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13070 B15168.137;26053 B15168.142;28731 B15168.88;31761 B15168.116;33687 B15168.89;28771 B1516\
    8.139;35234 B15168.90;38978 B15168.117;39642 B15168.91;37022 B15168.131;38614 B15168.92;39919 \
    B15168.118;40469 B15168.93;38646 B15168.132;44091 B15168.94;44351 B15168.119;44485 B15168.95;3\
    1737 B15168.143;39001 B15168.104;45117 B15168.124;45208 B15168.105;33718 B15168.141;39665 B151\
    68.106;45235 B15168.125;45381 B15168.107;39899 B15168.135;44373 B15168.108;45783 B15168.126;45\
    835 B15168.109;40493 B15168.136;44502 B15168.110;45875 B15168.127;46077 B15168.111"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13068 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (4541) 524288, degreeTerms% "13068 1;13069 -1;232\
    47 -1;31654 -1;43846 -1;44832 -1;23861 -1;32997 -1;44849 -1;44935 -1;31734 -1;38999 -1;45110 -\
    1;45186 -1;33715 -1;39663 -1;45227 -1;45358 -1;31737 -1;39001 -1;45117 -1;45208 -1;33718 -1;39\
    665 -1;45235 -1;45381 -1;39899 -1;44373 -1;45783 -1;45835 -1;40493 -1;44502 -1;45875 -1;46077 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13069 B15168.137;23247 B15168.144;31654 B15168.96;43846 B15168.145;44832 B15168.97;23861 B1516\
    8.140;32997 B15168.98;44849 B15168.121;44935 B15168.99;31734 B15168.148;38999 B15168.100;4511\
    0 B15168.149;45186 B15168.101;33715 B15168.134;39663 B15168.102;45227 B15168.123;45358 B15168.\
    103;31737 B15168.143;39001 B15168.104;45117 B15168.124;45208 B15168.105;33718 B15168.141;3966\
    5 B15168.106;45235 B15168.125;45381 B15168.107;39899 B15168.135;44373 B15168.108;45783 B15168.\
    126;45835 B15168.109;40493 B15168.136;44502 B15168.110;45875 B15168.127;46077 B15168.111"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13075 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1184839) 67108864, degreeTerms% "13075 1;13081 -\
    1;22408 -1;23847 -1;25461 -1;32972 -1;28717 -1;33667 -1;35229 -1;39622 -1;28736 -1;33688 -1;35\
    236 -1;39643 -1;38615 -1;40470 -1;44092 -1;44486 -1;31685 -1;44835 -1;32991 -1;44939 -1;38991 \
    -1;45189 -1;39655 -1;45362 -1;38993 -1;45219 -1;39657 -1;45383 -1;44366 -1;45840 -1;44496 -1;4\
    6078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13081 B15168.137;22408 B15168.80;23847 B15168.81;25461 B15168.82;32972 B15168.83;28717 B15168.\
    84;33667 B15168.85;35229 B15168.86;39622 B15168.87;28736 B15168.88;33688 B15168.89;35236 B1516\
    8.152;39643 B15168.91;38615 B15168.92;40470 B15168.93;44092 B15168.94;44486 B15168.95;31685 B1\
    5168.96;44835 B15168.97;32991 B15168.98;44939 B15168.99;38991 B15168.100;45189 B15168.101;3965\
    5 B15168.102;45362 B15168.103;38993 B15168.104;45219 B15168.105;39657 B15168.106;45383 B15168.\
    153;44366 B15168.108;45840 B15168.109;44496 B15168.110;46078 B15168.111"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13075 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1178489) 67108864, degreeTerms% "13075 1;13\
    080 -1;23245 -1;23847 -1;31656 -1;32972 -1;31733 -1;33667 -1;38969 -1;39622 -1;31735 -1;33\
    688 -1;38979 -1;39643 -1;39895 -1;40470 -1;44352 -1;44486 -1;43845 -1;44835 -1;44842 -1;44\
    939 -1;45112 -1;45189 -1;45209 -1;45362 -1;45119 -1;45219 -1;45211 -1;45383 -1;45788 -1;45\
    840 -1;45851 -1;46078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13080 B15168.137;23245 B15168.112;23847 B15168.81;31656 B15168.113;32972 B15168.83;31733 B1516\
    8.114;33667 B15168.85;38969 B15168.115;39622 B15168.87;31735 B15168.116;33688 B15168.89;38979 \
    B15168.117;39643 B15168.91;39895 B15168.118;40470 B15168.93;44352 B15168.119;44486 B15168.95;4\
    3845 B15168.120;44835 B15168.97;44842 B15168.121;44939 B15168.99;45112 B15168.149;45189 B15168\
    .101;45209 B15168.123;45362 B15168.103;45119 B15168.154;45219 B15168.105;45211 B15168.125;4538\
    3 B15168.153;45788 B15168.126;45840 B15168.109;45851 B15168.127;46078 B15168.111"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13075 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (253555) 67108864, degreeTerms% "13075 1;1307\
    9 -1;22417 -1;25461 -1;31656 -1;32972 -1;28741 -1;35229 -1;38969 -1;39622 -1;28746 -1;3523\
    6 -1;38979 -1;39643 -1;38641 -1;44092 -1;44352 -1;44486 -1;23857 -1;32991 -1;44842 -1;4493\
    9 -1;33708 -1;39655 -1;45209 -1;45362 -1;33711 -1;39657 -1;45211 -1;45383 -1;40488 -1;4449\
    6 -1;45851 -1;46078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13079 B15168.137;22417 B15168.138;25461 B15168.82;31656 B15168.113;32972 B15168.83;28741 \
      B15168.130;35229 B15168.86;38969 B15168.115;39622 B15168.87;28746 B15168.139;35236 B1516\
      8.152;38979 B15168.117;39643 B15168.91;38641 B15168.132;44092 B15168.94;44352 B15168.119\
      \x3b44486 B15168.95;23857 B15168.140;32991 B15168.98;44842 B15168.121;44939 B15168.99;33\
      708 B15168.134;39655 B15168.102;45209 B15168.123;45362 B15168.103;33711 B15168.141;3965\
      7 B15168.106;45211 B15168.125;45383 B15168.153;40488 B15168.136;44496 B15168.110;45851 B\
      15168.127;46078 B15168.111"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13075 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-110199) 8388608, degreeTerms% "13075 1;1307\
    8 -1;26034 -1;28717 -1;31733 -1;33667 -1;28741 -1;35229 -1;38969 -1;39622 -1;37023 -1;3861\
    5 -1;39895 -1;40470 -1;38641 -1;44092 -1;44352 -1;44486 -1;31758 -1;38991 -1;45112 -1;4518\
    9 -1;33708 -1;39655 -1;45209 -1;45362 -1;39932 -1;44366 -1;45788 -1;45840 -1;40488 -1;4449\
    6 -1;45851 -1;46078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13078 B15168.137;26034 B15168.129;28717 B15168.84;31733 B15168.114;33667 B15168.85;28741 B1516\
    8.130;35229 B15168.86;38969 B15168.115;39622 B15168.87;37023 B15168.131;38615 B15168.92;39895 \
    B15168.118;40470 B15168.93;38641 B15168.132;44092 B15168.94;44352 B15168.119;44486 B15168.95;3\
    1758 B15168.148;38991 B15168.100;45112 B15168.149;45189 B15168.101;33708 B15168.134;39655 B151\
    68.102;45209 B15168.123;45362 B15168.103;39932 B15168.135;44366 B15168.108;45788 B15168.126;45\
    840 B15168.109;40488 B15168.136;44496 B15168.110;45851 B15168.127;46078 B15168.111"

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

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13075 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-178667) 33554432, degreeTerms% "13075 1;13077 -\
    1;26055 -1;28736 -1;31735 -1;33688 -1;28746 -1;35236 -1;38979 -1;39643 -1;37023 -1;38615 -1;39\
    895 -1;40470 -1;38641 -1;44092 -1;44352 -1;44486 -1;31767 -1;38993 -1;45119 -1;45219 -1;33711 \
    -1;39657 -1;45211 -1;45383 -1;39932 -1;44366 -1;45788 -1;45840 -1;40488 -1;44496 -1;45851 -1;4\
    6078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13077 B15168.137;26055 B15168.155;28736 B15168.88;31735 B15168.116;33688 B15168.89;28746 \
      B15168.139;35236 B15168.152;38979 B15168.117;39643 B15168.91;37023 B15168.131;38615 B151\
      68.92;39895 B15168.118;40470 B15168.93;38641 B15168.132;44092 B15168.94;44352 B15168.119\
      \x3b44486 B15168.95;31767 B15168.143;38993 B15168.104;45119 B15168.154;45219 B15168.105;\
      33711 B15168.141;39657 B15168.106;45211 B15168.125;45383 B15168.153;39932 B15168.135;443\
      66 B15168.108;45788 B15168.126;45840 B15168.109;40488 B15168.136;44496 B15168.110;45851 \
      B15168.127;46078 B15168.111"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13075 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-951779) 67108864, degreeTerms% "13075 1;13076 -\
    1;23274 -1;31685 -1;43845 -1;44835 -1;23857 -1;32991 -1;44842 -1;44939 -1;31758 -1;38991 -1;45\
    112 -1;45189 -1;33708 -1;39655 -1;45209 -1;45362 -1;31767 -1;38993 -1;45119 -1;45219 -1;33711 \
    -1;39657 -1;45211 -1;45383 -1;39932 -1;44366 -1;45788 -1;45840 -1;40488 -1;44496 -1;45851 -1;4\
    6078 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13076 B15168.137;23274 B15168.144;31685 B15168.96;43845 B15168.120;44835 B15168.97;23857 B1516\
    8.140;32991 B15168.98;44842 B15168.121;44939 B15168.99;31758 B15168.148;38991 B15168.100;4511\
    2 B15168.149;45189 B15168.101;33708 B15168.134;39655 B15168.102;45209 B15168.123;45362 B15168.\
    103;31767 B15168.143;38993 B15168.104;45119 B15168.154;45219 B15168.105;33711 B15168.141;3965\
    7 B15168.106;45211 B15168.125;45383 B15168.153;39932 B15168.135;44366 B15168.108;45788 B15168.\
    126;45840 B15168.109;40488 B15168.136;44496 B15168.110;45851 B15168.127;46078 B15168.111"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13082 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-391021) 33554432, degreeTerms% "13082 1;13088 -\
    1;22409 -1;23848 -1;25465 -1;32974 -1;28718 -1;33669 -1;35232 -1;39624 -1;28737 -1;33690 -1;35\
    245 -1;39645 -1;38616 -1;40471 -1;44093 -1;44487 -1;31662 -1;44838 -1;33006 -1;44944 -1;39012 \
    -1;45195 -1;39676 -1;45368 -1;39014 -1;45225 -1;39678 -1;45395 -1;44384 -1;45841 -1;44507 -1;4\
    6079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13088 B15168.137;22409 B15168.80;23848 B15168.81;25465 B15168.82;32974 B15168.83;28718 B15168.\
    84;33669 B15168.85;35232 B15168.86;39624 B15168.87;28737 B15168.88;33690 B15168.89;35245 B1516\
    8.90;39645 B15168.91;38616 B15168.92;40471 B15168.93;44093 B15168.94;44487 B15168.95;31662 B15\
    168.96;44838 B15168.97;33006 B15168.98;44944 B15168.99;39012 B15168.100;45195 B15168.101;3967\
    6 B15168.102;45368 B15168.103;39014 B15168.104;45225 B15168.105;39678 B15168.106;45395 B15168.\
    107;44384 B15168.108;45841 B15168.109;44507 B15168.110;46079 B15168.111"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13082 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-994751) 67108864, degreeTerms% "13082 1;13087 -\
    1;23252 -1;23848 -1;31664 -1;32974 -1;31740 -1;33669 -1;38971 -1;39624 -1;31745 -1;33690 -1;38\
    981 -1;39645 -1;39910 -1;40471 -1;44354 -1;44487 -1;43838 -1;44838 -1;44852 -1;44944 -1;45114 \
    -1;45195 -1;45233 -1;45368 -1;45125 -1;45225 -1;45246 -1;45395 -1;45789 -1;45841 -1;45878 -1;4\
    6079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13087 B15168.137;23252 B15168.112;23848 B15168.81;31664 B15168.113;32974 B15168.83;31740 B1516\
    8.146;33669 B15168.85;38971 B15168.115;39624 B15168.87;31745 B15168.147;33690 B15168.89;38981 \
    B15168.117;39645 B15168.91;39910 B15168.118;40471 B15168.93;44354 B15168.119;44487 B15168.95;4\
    3838 B15168.120;44838 B15168.97;44852 B15168.121;44944 B15168.99;45114 B15168.156;45195 B15168\
    .101;45233 B15168.123;45368 B15168.103;45125 B15168.150;45225 B15168.105;45246 B15168.125;4539\
    5 B15168.107;45789 B15168.126;45841 B15168.109;45878 B15168.127;46079 B15168.111"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13082 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-413047) 33554432, degreeTerms% "13082 1;13\
    086 -1;22429 -1;25465 -1;31664 -1;32974 -1;28758 -1;35232 -1;38971 -1;39624 -1;28773 -1;35\
    245 -1;38981 -1;39645 -1;38650 -1;44093 -1;44354 -1;44487 -1;23865 -1;33006 -1;44852 -1;44\
    944 -1;33726 -1;39676 -1;45233 -1;45368 -1;33729 -1;39678 -1;45246 -1;45395 -1;40497 -1;44\
    507 -1;45878 -1;46079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13086 B15168.137;22429 B15168.138;25465 B15168.82;31664 B15168.113;32974 B15168.83;28758 B1516\
    8.130;35232 B15168.86;38971 B15168.115;39624 B15168.87;28773 B15168.139;35245 B15168.90;38981 \
    B15168.117;39645 B15168.91;38650 B15168.132;44093 B15168.94;44354 B15168.119;44487 B15168.95;2\
    3865 B15168.140;33006 B15168.98;44852 B15168.121;44944 B15168.99;33726 B15168.134;39676 B15168\
    .102;45233 B15168.123;45368 B15168.103;33729 B15168.141;39678 B15168.106;45246 B15168.125;4539\
    5 B15168.107;40497 B15168.136;44507 B15168.110;45878 B15168.127;46079 B15168.111"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13082 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-786415) 67108864, degreeTerms% "13082 1;13\
    085 -1;26036 -1;28718 -1;31740 -1;33669 -1;28758 -1;35232 -1;38971 -1;39624 -1;37024 -1;38\
    616 -1;39910 -1;40471 -1;38650 -1;44093 -1;44354 -1;44487 -1;31741 -1;39012 -1;45114 -1;45\
    195 -1;33726 -1;39676 -1;45233 -1;45368 -1;39914 -1;44384 -1;45789 -1;45841 -1;40497 -1;44\
    507 -1;45878 -1;46079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13085 B15168.137;26036 B15168.129;28718 B15168.84;31740 B15168.146;33669 B15168.85;28758 B1516\
    8.130;35232 B15168.86;38971 B15168.115;39624 B15168.87;37024 B15168.131;38616 B15168.92;39910 \
    B15168.118;40471 B15168.93;38650 B15168.132;44093 B15168.94;44354 B15168.119;44487 B15168.95;3\
    1741 B15168.148;39012 B15168.100;45114 B15168.156;45195 B15168.101;33726 B15168.134;39676 B151\
    68.102;45233 B15168.123;45368 B15168.103;39914 B15168.135;44384 B15168.108;45789 B15168.126;45\
    841 B15168.109;40497 B15168.136;44507 B15168.110;45878 B15168.127;46079 B15168.111"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13082 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-740827) 33554432, degreeTerms% "13082 1;13\
    084 -1;26059 -1;28737 -1;31745 -1;33690 -1;28773 -1;35245 -1;38981 -1;39645 -1;37024 -1;38\
    616 -1;39910 -1;40471 -1;38650 -1;44093 -1;44354 -1;44487 -1;31747 -1;39014 -1;45125 -1;45\
    225 -1;33729 -1;39678 -1;45246 -1;45395 -1;39914 -1;44384 -1;45789 -1;45841 -1;40497 -1;44\
    507 -1;45878 -1;46079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13084 B15168.137;26059 B15168.142;28737 B15168.88;31745 B15168.147;33690 B15168.89;28773 B1516\
    8.139;35245 B15168.90;38981 B15168.117;39645 B15168.91;37024 B15168.131;38616 B15168.92;39910 \
    B15168.118;40471 B15168.93;38650 B15168.132;44093 B15168.94;44354 B15168.119;44487 B15168.95;3\
    1747 B15168.151;39014 B15168.104;45125 B15168.150;45225 B15168.105;33729 B15168.141;39678 B151\
    68.106;45246 B15168.125;45395 B15168.107;39914 B15168.135;44384 B15168.108;45789 B15168.126;45\
    841 B15168.109;40497 B15168.136;44507 B15168.110;45878 B15168.127;46079 B15168.111"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13082 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-208991) 16777216, degreeTerms% "13082 1;13\
    083 -1;23254 -1;31662 -1;43838 -1;44838 -1;23865 -1;33006 -1;44852 -1;44944 -1;31741 -1;39\
    012 -1;45114 -1;45195 -1;33726 -1;39676 -1;45233 -1;45368 -1;31747 -1;39014 -1;45125 -1;45\
    225 -1;33729 -1;39678 -1;45246 -1;45395 -1;39914 -1;44384 -1;45789 -1;45841 -1;40497 -1;44\
    507 -1;45878 -1;46079 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13083 B15168.137;23254 B15168.144;31662 B15168.96;43838 B15168.120;44838 B15168.97;23865 B1516\
    8.140;33006 B15168.98;44852 B15168.121;44944 B15168.99;31741 B15168.148;39012 B15168.100;4511\
    4 B15168.156;45195 B15168.101;33726 B15168.134;39676 B15168.102;45233 B15168.123;45368 B15168.\
    103;31747 B15168.151;39014 B15168.104;45125 B15168.150;45225 B15168.105;33729 B15168.141;3967\
    8 B15168.106;45246 B15168.125;45395 B15168.107;39914 B15168.135;44384 B15168.108;45789 B15168.\
    126;45841 B15168.109;40497 B15168.136;44507 B15168.110;45878 B15168.127;46079 B15168.111"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05950.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13089 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-39359) 8388608, degreeTerms% "13089 1;1309\
    3 -1;22410 -1;23849 -1;25462 -1;32975 -2;28714 -1;33670 -1;35228 -1;39625 -2;28738 -1;3369\
    4 -1;35241 -1;39648 -2;38618 -1;40473 -1;44094 -1;44489 -2;31683 -1;44834 -1;44937 -1;3897\
    2 -1;45188 -1;45360 -1;38984 -1;45220 -1;45390 -1;44356 -1;45842 -1;46080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13093 B15168.79;22410 B15168.80;23849 B15168.81;25462 B15168.82;32975 B15168.83;28714 B15168.8\
    4;33670 B15168.85;35228 B15168.86;39625 B15168.87;28738 B15168.88;33694 B15168.89;35241 B15168\
    .90;39648 B15168.91;38618 B15168.92;40473 B15168.93;44094 B15168.94;44489 B15168.95;31683 B151\
    68.96;44834 B15168.97;32975 B15168.98;44937 B15168.99;38972 B15168.100;45188 B15168.101;39625 \
    B15168.102;45360 B15168.103;38984 B15168.104;45220 B15168.105;39648 B15168.106;45390 B15168.10\
    7;44356 B15168.108;45842 B15168.109;44489 B15168.110;46080 B15168.111"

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
  DegreeReuse.fromVerified 4 ⟨5950, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13089 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-439611) 67108864, degreeTerms% "13089 1;13090 \
    -1;23270 -1;23849 -1;31683 -1;32975 -1;31749 -1;33670 -1;38972 -1;39625 -1;31764 -1;33694 -1;3\
    8984 -1;39648 -1;39921 -1;40473 -1;44356 -1;44489 -1;43859 -1;44834 -2;44937 -1;45109 -1;4518\
    8 -2;45360 -1;45123 -1;45220 -2;45390 -1;45790 -1;45842 -2;46080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "13090 B15168.79;23270 B15168.112;23849 B15168.81;31683 B15168.113;32975 B15168.83;31749 B15168\
    .146;33670 B15168.85;38972 B15168.115;39625 B15168.87;31764 B15168.116;33694 B15168.89;38984 B\
    15168.117;39648 B15168.91;39921 B15168.118;40473 B15168.93;44356 B15168.119;44489 B15168.95;43\
    859 B15168.120;44834 B15168.97;44834 B15168.121;44937 B15168.99;45109 B15168.156;45188 B15168.\
    101;45188 B15168.123;45360 B15168.103;45123 B15168.124;45220 B15168.105;45220 B15168.125;4539\
    0 B15168.107;45790 B15168.126;45842 B15168.109;45842 B15168.127;46080 B15168.111"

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

end EN.Certificate.ReplayDegreeRows.Rows15344
end
end
