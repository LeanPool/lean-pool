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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows08832
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P034

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/


@[expose] public section

/- ENReplay.Batches.Degree.B0144 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09216


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07749 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1093603) 33554432, degreeTerms% "07749 1;07751 \
    -1;20033 -1;20275 -1;20486 -1;20690 -1;23697 -1;23844 -1;23965 -1;24026 -1;29699 -2;29820 -2;2\
    9988 -2;30079 -2;33529 -2;33685 -2;34038 -2;34220 -2;36140 -1;36182 -1;36251 -1;36301 -1;3639\
    4 -1;36432 -1;36497 -1;36569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07751 B09216.0;20033 B09216.1;20275 B09216.2;20486 B09216.3;20690 B09216.4;23697 B09216.5;2384\
    4 B09216.6;23965 B09216.7;24026 B09216.8;29699 B09216.9;29820 B09216.10;29988 B09216.11;30079 \
    B09216.12;33529 B09216.13;33685 B09216.14;34038 B09216.15;34220 B09216.16;29699 B09216.17;2982\
    0 B09216.18;29988 B09216.19;30079 B09216.20;33529 B09216.21;33685 B09216.22;34038 B09216.23;34\
    220 B09216.24;36140 B09216.25;36182 B09216.26;36251 B09216.27;36301 B09216.28;36394 B09216.29;\
    36432 B09216.30;36497 B09216.31;36569 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07749 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (463131) 33554432, degreeTerms% "07749 1;0775\
    0 -1;24773 -1;24996 -1;25380 -1;25499 -1;27804 -1;28003 -1;29224 -1;29524 -1;29699 -1;2982\
    0 -1;29988 -1;30079 -1;33529 -1;33685 -1;34038 -1;34220 -1;33118 -1;35060 -1;35258 -1;3536\
    0 -1;35761 -1;35791 -1;36005 -1;36052 -1;36140 -1;36182 -1;36251 -1;36301 -1;36394 -1;3643\
    2 -1;36497 -1;36569 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07750 B09216.33;24773 B09216.34;24996 B09216.35;25380 B09216.36;25499 B09216.37;27804 B09216.3\
    8;28003 B09216.39;29224 B09216.40;29524 B09216.41;29699 B09216.9;29820 B09216.10;29988 B09216.\
    11;30079 B09216.12;33529 B09216.13;33685 B09216.14;34038 B09216.15;34220 B09216.16;33118 B0921\
    6.42;35060 B09216.43;35258 B09216.44;35360 B09216.45;35761 B09216.46;35791 B09216.47;36005 B09\
    216.48;36052 B09216.49;36140 B09216.25;36182 B09216.26;36251 B09216.27;36301 B09216.28;36394 B\
    09216.29;36432 B09216.30;36497 B09216.31;36569 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (463131) 33554432, degreeTerms% "07749 1;0775\
    0 -1;24773 -1;24996 -1;25380 -1;25499 -1;27804 -1;28003 -1;29224 -1;29524 -1;29699 -1;2982\
    0 -1;29988 -1;30079 -1;33529 -1;33685 -1;34038 -1;34220 -1;33118 -1;35060 -1;35258 -1;3536\
    0 -1;35761 -1;35791 -1;36005 -1;36052 -1;36140 -1;36182 -1;36251 -1;36301 -1;36394 -1;3643\
    2 -1;36497 -1;36569 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07755 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-185907) 4194304, degreeTerms% "07755 1;0776\
    1 -1;17174 -1;17575 -1;19960 -1;20568 -1;20278 -1;20692 -1;23846 -1;24027 -1;24988 -1;2549\
    1 -1;27979 -1;29515 -1;29822 -1;30081 -1;33686 -1;34221 -1;24998 -1;25500 -1;27996 -1;2952\
    5 -1;29824 -1;30082 -1;33687 -1;34222 -1;35061 -1;35361 -1;35792 -1;36053 -1;36183 -1;3630\
    2 -1;36433 -1;36570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07761 B09216.0;17174 B09216.50;17575 B09216.51;19960 B09216.52;20568 B09216.53;20278 B092\
      16.2;20692 B09216.4;23846 B09216.6;24027 B09216.8;24988 B09216.35;25491 B09216.37;27979 \
      B09216.39;29515 B09216.41;29822 B09216.10;30081 B09216.12;33686 B09216.14;34221 B09216.1\
      6;24998 B09216.54;25500 B09216.55;27996 B09216.56;29525 B09216.57;29824 B09216.18;30082 \
      B09216.20;33687 B09216.22;34222 B09216.24;35061 B09216.43;35361 B09216.45;35792 B09216.4\
      7;36053 B09216.49;36183 B09216.26;36302 B09216.28;36433 B09216.30;36570 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07755 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3062729) 67108864, degreeTerms% "07755 1;07\
    760 -1;17346 -1;17575 -1;20423 -1;20568 -1;20488 -1;20692 -1;23966 -1;24027 -1;25373 -1;25\
    491 -1;29215 -1;29515 -1;29990 -1;30081 -1;34039 -1;34221 -1;25381 -1;25500 -1;29225 -1;29\
    525 -1;29991 -1;30082 -1;34040 -1;34222 -1;35259 -1;35361 -1;36006 -1;36053 -1;36253 -1;36\
    302 -1;36498 -1;36570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07760 B09216.0;17346 B09216.58;17575 B09216.51;20423 B09216.59;20568 B09216.53;20488 B092\
      16.3;20692 B09216.4;23966 B09216.7;24027 B09216.8;25373 B09216.36;25491 B09216.37;29215 \
      B09216.40;29515 B09216.41;29990 B09216.11;30081 B09216.12;34039 B09216.15;34221 B09216.1\
      6;25381 B09216.60;25500 B09216.55;29225 B09216.61;29525 B09216.57;29991 B09216.19;30082 \
      B09216.20;34040 B09216.23;34222 B09216.24;35259 B09216.44;35361 B09216.45;36006 B09216.4\
      8;36053 B09216.49;36253 B09216.27;36302 B09216.28;36498 B09216.31;36570 B09216.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07755 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-525159) 33554432, degreeTerms% "07755 1;07759 -\
    1;19010 -1;19960 -1;20423 -1;20568 -1;23698 -1;23846 -1;23966 -1;24027 -1;27790 -1;27979 -1;29\
    215 -1;29515 -1;33530 -1;33686 -1;34039 -1;34221 -1;27798 -1;27996 -1;29225 -1;29525 -1;33531 \
    -1;33687 -1;34040 -1;34222 -1;35762 -1;35792 -1;36006 -1;36053 -1;36395 -1;36433 -1;36498 -1;3\
    6570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07759 B09216.0;19010 B09216.62;19960 B09216.52;20423 B09216.59;20568 B09216.53;23698 B092\
      16.5;23846 B09216.6;23966 B09216.7;24027 B09216.8;27790 B09216.38;27979 B09216.39;29215 \
      B09216.40;29515 B09216.41;33530 B09216.13;33686 B09216.14;34039 B09216.15;34221 B09216.1\
      6;27798 B09216.63;27996 B09216.56;29225 B09216.61;29525 B09216.57;33531 B09216.21;33687 \
      B09216.22;34040 B09216.23;34222 B09216.24;35762 B09216.46;35792 B09216.47;36006 B09216.4\
      8;36053 B09216.49;36395 B09216.29;36433 B09216.30;36498 B09216.31;36570 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07755 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1782703) 67108864, degreeTerms% "07755 1;07\
    758 -1;20035 -1;20278 -1;20488 -1;20692 -1;23698 -1;23846 -1;23966 -1;24027 -1;29700 -1;29\
    822 -1;29990 -1;30081 -1;33530 -1;33686 -1;34039 -1;34221 -1;29702 -1;29824 -1;29991 -1;30\
    082 -1;33531 -1;33687 -1;34040 -1;34222 -1;36142 -1;36183 -1;36253 -1;36302 -1;36395 -1;36\
    433 -1;36498 -1;36570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07758 B09216.0;20035 B09216.1;20278 B09216.2;20488 B09216.3;20692 B09216.4;23698 B09216.5;2384\
    6 B09216.6;23966 B09216.7;24027 B09216.8;29700 B09216.9;29822 B09216.10;29990 B09216.11;30081 \
    B09216.12;33530 B09216.13;33686 B09216.14;34039 B09216.15;34221 B09216.16;29702 B09216.17;2982\
    4 B09216.18;29991 B09216.19;30082 B09216.20;33531 B09216.21;33687 B09216.22;34040 B09216.23;34\
    222 B09216.24;36142 B09216.25;36183 B09216.26;36253 B09216.27;36302 B09216.28;36395 B09216.29;\
    36433 B09216.30;36498 B09216.31;36570 B09216.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07755 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2389725) 67108864, degreeTerms% "07755 1;07\
    757 -1;24758 -1;24988 -1;25373 -1;25491 -1;27790 -1;27979 -1;29215 -1;29515 -1;29700 -1;29\
    822 -1;29990 -1;30081 -1;33530 -1;33686 -1;34039 -1;34221 -1;33094 -1;35061 -1;35259 -1;35\
    361 -1;35762 -1;35792 -1;36006 -1;36053 -1;36142 -1;36183 -1;36253 -1;36302 -1;36395 -1;36\
    433 -1;36498 -1;36570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07757 B09216.0;24758 B09216.34;24988 B09216.35;25373 B09216.36;25491 B09216.37;27790 B092\
      16.38;27979 B09216.39;29215 B09216.40;29515 B09216.41;29700 B09216.9;29822 B09216.10;299\
      90 B09216.11;30081 B09216.12;33530 B09216.13;33686 B09216.14;34039 B09216.15;34221 B0921\
      6.16;33094 B09216.42;35061 B09216.43;35259 B09216.44;35361 B09216.45;35762 B09216.46;357\
      92 B09216.47;36006 B09216.48;36053 B09216.49;36142 B09216.25;36183 B09216.26;36253 B0921\
      6.27;36302 B09216.28;36395 B09216.29;36433 B09216.30;36498 B09216.31;36570 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07755 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1620895) 67108864, degreeTerms% "07755 1;07\
    756 -1;24774 -1;24998 -1;25381 -1;25500 -1;27798 -1;27996 -1;29225 -1;29525 -1;29702 -1;29\
    824 -1;29991 -1;30082 -1;33531 -1;33687 -1;34040 -1;34222 -1;33094 -1;35061 -1;35259 -1;35\
    361 -1;35762 -1;35792 -1;36006 -1;36053 -1;36142 -1;36183 -1;36253 -1;36302 -1;36395 -1;36\
    433 -1;36498 -1;36570 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07756 B09216.0;24774 B09216.64;24998 B09216.54;25381 B09216.60;25500 B09216.55;27798 B092\
      16.63;27996 B09216.56;29225 B09216.61;29525 B09216.57;29702 B09216.17;29824 B09216.18;29\
      991 B09216.19;30082 B09216.20;33531 B09216.21;33687 B09216.22;34040 B09216.23;34222 B092\
      16.24;33094 B09216.42;35061 B09216.43;35259 B09216.44;35361 B09216.45;35762 B09216.46;35\
      792 B09216.47;36006 B09216.48;36053 B09216.49;36142 B09216.25;36183 B09216.26;36253 B092\
      16.27;36302 B09216.28;36395 B09216.29;36433 B09216.30;36498 B09216.31;36570 B09216.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07762 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1731285) 33554432, degreeTerms% "07762 1;07767 -\
    1;17176 -1;17576 -1;19967 -1;20569 -1;20279 -1;20693 -1;23847 -1;24028 -1;25000 -2;25501 -2;28\
    004 -2;29526 -2;29826 -2;30084 -2;33688 -2;34224 -2;35062 -1;35363 -1;35795 -1;36057 -1;36186 \
    -1;36306 -1;36436 -1;36571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07767 B09216.0;17176 B09216.50;17576 B09216.51;19967 B09216.52;20569 B09216.53;20279 B092\
      16.2;20693 B09216.4;23847 B09216.6;24028 B09216.8;25000 B09216.35;25501 B09216.37;28004 \
      B09216.39;29526 B09216.41;29826 B09216.10;30084 B09216.12;33688 B09216.14;34224 B09216.1\
      6;25000 B09216.54;25501 B09216.55;28004 B09216.56;29526 B09216.57;29826 B09216.18;30084 \
      B09216.20;33688 B09216.22;34224 B09216.24;35062 B09216.43;35363 B09216.45;35795 B09216.4\
      7;36057 B09216.49;36186 B09216.26;36306 B09216.28;36436 B09216.30;36571 B09216.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07762 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-7034713) 67108864, degreeTerms% "07762 1;0\
    7766 -1;17325 -1;17576 -1;20418 -1;20569 -1;20466 -1;20693 -1;23960 -1;24028 -1;25376 -2;2\
    5501 -2;29226 -2;29526 -2;29993 -2;30084 -2;34042 -2;34224 -2;35261 -1;35363 -1;36008 -1;3\
    6057 -1;36255 -1;36306 -1;36499 -1;36571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07766 B09216.0;17325 B09216.58;17576 B09216.51;20418 B09216.65;20569 B09216.53;20466 B09216.3;\
    20693 B09216.4;23960 B09216.66;24028 B09216.8;25376 B09216.67;25501 B09216.37;29226 B09216.40;\
    29526 B09216.41;29993 B09216.11;30084 B09216.12;34042 B09216.15;34224 B09216.16;25376 B09216.6\
    8;25501 B09216.55;29226 B09216.61;29526 B09216.57;29993 B09216.19;30084 B09216.20;34042 B09216\
    .23;34224 B09216.24;35261 B09216.44;35363 B09216.45;36008 B09216.48;36057 B09216.49;36255 B092\
    16.27;36306 B09216.28;36499 B09216.31;36571 B09216.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07762 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (3237517) 67108864, degreeTerms% "07762 1;07765 \
    -1;18997 -1;19967 -1;20418 -1;20569 -1;23699 -1;23847 -1;23960 -1;24028 -1;27793 -2;28004 -2;2\
    9226 -2;29526 -2;33532 -2;33688 -2;34042 -2;34224 -2;35763 -1;35795 -1;36008 -1;36057 -1;3639\
    8 -1;36436 -1;36499 -1;36571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07765 B09216.0;18997 B09216.62;19967 B09216.52;20418 B09216.65;20569 B09216.53;23699 B09216.5;\
    23847 B09216.6;23960 B09216.66;24028 B09216.8;27793 B09216.69;28004 B09216.39;29226 B09216.40;\
    29526 B09216.41;33532 B09216.13;33688 B09216.14;34042 B09216.15;34224 B09216.16;27793 B09216.7\
    0;28004 B09216.56;29226 B09216.61;29526 B09216.57;33532 B09216.21;33688 B09216.22;34042 B09216\
    .23;34224 B09216.24;35763 B09216.46;35795 B09216.47;36008 B09216.48;36057 B09216.49;36398 B092\
    16.29;36436 B09216.30;36499 B09216.31;36571 B09216.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07762 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (287439) 67108864, degreeTerms% "07762 1;07764 -\
    1;20036 -1;20279 -1;20466 -1;20693 -1;23699 -1;23847 -1;23960 -1;24028 -1;29704 -2;29826 -2;29\
    993 -2;30084 -2;33532 -2;33688 -2;34042 -2;34224 -2;36143 -1;36186 -1;36255 -1;36306 -1;36398 \
    -1;36436 -1;36499 -1;36571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07764 B09216.0;20036 B09216.1;20279 B09216.2;20466 B09216.3;20693 B09216.4;23699 B09216.5;2384\
    7 B09216.6;23960 B09216.66;24028 B09216.8;29704 B09216.9;29826 B09216.10;29993 B09216.11;3008\
    4 B09216.12;33532 B09216.13;33688 B09216.14;34042 B09216.15;34224 B09216.16;29704 B09216.17;29\
    826 B09216.18;29993 B09216.19;30084 B09216.20;33532 B09216.21;33688 B09216.22;34042 B09216.23;\
    34224 B09216.24;36143 B09216.25;36186 B09216.26;36255 B09216.27;36306 B09216.28;36398 B09216.2\
    9;36436 B09216.30;36499 B09216.31;36571 B09216.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07762 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-620145) 33554432, degreeTerms% "07762 1;07\
    763 -1;24776 -1;25000 -1;25376 -1;25501 -1;27793 -1;28004 -1;29226 -1;29526 -1;29704 -1;29\
    826 -1;29993 -1;30084 -1;33532 -1;33688 -1;34042 -1;34224 -1;33117 -1;35062 -1;35261 -1;35\
    363 -1;35763 -1;35795 -1;36008 -1;36057 -1;36143 -1;36186 -1;36255 -1;36306 -1;36398 -1;36\
    436 -1;36499 -1;36571 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07763 B09216.33;24776 B09216.34;25000 B09216.35;25376 B09216.67;25501 B09216.37;27793 B09216.6\
    9;28004 B09216.39;29226 B09216.40;29526 B09216.41;29704 B09216.9;29826 B09216.10;29993 B09216.\
    11;30084 B09216.12;33532 B09216.13;33688 B09216.14;34042 B09216.15;34224 B09216.16;33117 B0921\
    6.42;35062 B09216.43;35261 B09216.44;35363 B09216.45;35763 B09216.46;35795 B09216.47;36008 B09\
    216.48;36057 B09216.49;36143 B09216.25;36186 B09216.26;36255 B09216.27;36306 B09216.28;36398 B\
    09216.29;36436 B09216.30;36499 B09216.31;36571 B09216.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-620145) 33554432, degreeTerms% "07762 1;07\
    763 -1;24776 -1;25000 -1;25376 -1;25501 -1;27793 -1;28004 -1;29226 -1;29526 -1;29704 -1;29\
    826 -1;29993 -1;30084 -1;33532 -1;33688 -1;34042 -1;34224 -1;33117 -1;35062 -1;35261 -1;35\
    363 -1;35763 -1;35795 -1;36008 -1;36057 -1;36143 -1;36186 -1;36255 -1;36306 -1;36398 -1;36\
    436 -1;36499 -1;36571 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07768 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-11179) 1048576, degreeTerms% "07768 1;0777\
    4 -1;17177 -1;17577 -1;19970 -1;20571 -1;20280 -1;20694 -1;23848 -1;24029 -1;24999 -1;2550\
    2 -1;28007 -1;29528 -1;29825 -1;30085 -1;33689 -1;34225 -1;25001 -1;25503 -1;28008 -1;2952\
    9 -1;29827 -1;30086 -1;33690 -1;34226 -1;35063 -1;35364 -1;35796 -1;36058 -1;36187 -1;3630\
    7 -1;36437 -1;36572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07774 B09216.0;17177 B09216.50;17577 B09216.51;19970 B09216.52;20571 B09216.53;20280 B092\
      16.2;20694 B09216.4;23848 B09216.6;24029 B09216.8;24999 B09216.35;25502 B09216.37;28007 \
      B09216.39;29528 B09216.41;29825 B09216.10;30085 B09216.12;33689 B09216.14;34225 B09216.1\
      6;25001 B09216.54;25503 B09216.55;28008 B09216.56;29529 B09216.57;29827 B09216.18;30086 \
      B09216.20;33690 B09216.22;34226 B09216.24;35063 B09216.43;35364 B09216.45;35796 B09216.4\
      7;36058 B09216.49;36187 B09216.26;36307 B09216.28;36437 B09216.30;36572 B09216.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09232


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07768 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (2791049) 33554432, degreeTerms% "07768 1;07773 -\
    1;17332 -1;17577 -1;20425 -1;20571 -1;20480 -1;20694 -1;23968 -1;24029 -1;25368 -1;25502 -1;29\
    228 -1;29528 -1;29994 -1;30085 -1;34043 -1;34225 -1;25383 -1;25503 -1;29229 -1;29529 -1;29995 \
    -1;30086 -1;34044 -1;34226 -1;35262 -1;35364 -1;36009 -1;36058 -1;36256 -1;36307 -1;36500 -1;3\
    6572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07773 B09216.0;17332 B09216.58;17577 B09216.51;20425 B09216.59;20571 B09216.53;20480 B092\
      16.3;20694 B09216.4;23968 B09216.7;24029 B09216.8;25368 B09216.67;25502 B09216.37;29228 \
      B09216.40;29528 B09216.41;29994 B09216.11;30085 B09216.12;34043 B09216.15;34225 B09216.1\
      6;25383 B09216.60;25503 B09216.55;29229 B09216.61;29529 B09216.57;29995 B09216.19;30086 \
      B09216.20;34044 B09216.23;34226 B09216.24;35262 B09216.44;35364 B09216.45;36009 B09216.4\
      8;36058 B09216.49;36256 B09216.27;36307 B09216.28;36500 B09216.31;36572 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07768 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1775523) 33554432, degreeTerms% "07768 1;07772 -\
    1;19014 -1;19970 -1;20425 -1;20571 -1;23700 -1;23848 -1;23968 -1;24029 -1;27806 -1;28007 -1;29\
    228 -1;29528 -1;33533 -1;33689 -1;34043 -1;34225 -1;27807 -1;28008 -1;29229 -1;29529 -1;33534 \
    -1;33690 -1;34044 -1;34226 -1;35764 -1;35796 -1;36009 -1;36058 -1;36399 -1;36437 -1;36500 -1;3\
    6572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07772 B09216.0;19014 B09216.62;19970 B09216.52;20425 B09216.59;20571 B09216.53;23700 B092\
      16.5;23848 B09216.6;23968 B09216.7;24029 B09216.8;27806 B09216.38;28007 B09216.39;29228 \
      B09216.40;29528 B09216.41;33533 B09216.13;33689 B09216.14;34043 B09216.15;34225 B09216.1\
      6;27807 B09216.63;28008 B09216.56;29229 B09216.61;29529 B09216.57;33534 B09216.21;33690 \
      B09216.22;34044 B09216.23;34226 B09216.24;35764 B09216.46;35796 B09216.47;36009 B09216.4\
      8;36058 B09216.49;36399 B09216.29;36437 B09216.30;36500 B09216.31;36572 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07768 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2769037) 67108864, degreeTerms% "07768 1;07\
    771 -1;20037 -1;20280 -1;20480 -1;20694 -1;23700 -1;23848 -1;23968 -1;24029 -1;29703 -1;29\
    825 -1;29994 -1;30085 -1;33533 -1;33689 -1;34043 -1;34225 -1;29705 -1;29827 -1;29995 -1;30\
    086 -1;33534 -1;33690 -1;34044 -1;34226 -1;36144 -1;36187 -1;36256 -1;36307 -1;36399 -1;36\
    437 -1;36500 -1;36572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07771 B09216.0;20037 B09216.1;20280 B09216.2;20480 B09216.3;20694 B09216.4;23700 B09216.5;2384\
    8 B09216.6;23968 B09216.7;24029 B09216.8;29703 B09216.9;29825 B09216.10;29994 B09216.11;30085 \
    B09216.12;33533 B09216.13;33689 B09216.14;34043 B09216.15;34225 B09216.16;29705 B09216.17;2982\
    7 B09216.18;29995 B09216.19;30086 B09216.20;33534 B09216.21;33690 B09216.22;34044 B09216.23;34\
    226 B09216.24;36144 B09216.25;36187 B09216.26;36256 B09216.27;36307 B09216.28;36399 B09216.29;\
    36437 B09216.30;36500 B09216.31;36572 B09216.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07768 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5160781) 67108864, degreeTerms% "07768 1;07\
    770 -1;24775 -1;24999 -1;25368 -1;25502 -1;27806 -1;28007 -1;29228 -1;29528 -1;29703 -1;29\
    825 -1;29994 -1;30085 -1;33533 -1;33689 -1;34043 -1;34225 -1;33102 -1;35063 -1;35262 -1;35\
    364 -1;35764 -1;35796 -1;36009 -1;36058 -1;36144 -1;36187 -1;36256 -1;36307 -1;36399 -1;36\
    437 -1;36500 -1;36572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07770 B09216.0;24775 B09216.34;24999 B09216.35;25368 B09216.67;25502 B09216.37;27806 B092\
      16.38;28007 B09216.39;29228 B09216.40;29528 B09216.41;29703 B09216.9;29825 B09216.10;299\
      94 B09216.11;30085 B09216.12;33533 B09216.13;33689 B09216.14;34043 B09216.15;34225 B0921\
      6.16;33102 B09216.42;35063 B09216.43;35262 B09216.44;35364 B09216.45;35764 B09216.46;357\
      96 B09216.47;36009 B09216.48;36058 B09216.49;36144 B09216.25;36187 B09216.26;36256 B0921\
      6.27;36307 B09216.28;36399 B09216.29;36437 B09216.30;36500 B09216.31;36572 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07768 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2506841) 33554432, degreeTerms% "07768 1;07\
    769 -1;24777 -1;25001 -1;25383 -1;25503 -1;27807 -1;28008 -1;29229 -1;29529 -1;29705 -1;29\
    827 -1;29995 -1;30086 -1;33534 -1;33690 -1;34044 -1;34226 -1;33102 -1;35063 -1;35262 -1;35\
    364 -1;35764 -1;35796 -1;36009 -1;36058 -1;36144 -1;36187 -1;36256 -1;36307 -1;36399 -1;36\
    437 -1;36500 -1;36572 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07769 B09216.0;24777 B09216.64;25001 B09216.54;25383 B09216.60;25503 B09216.55;27807 B092\
      16.63;28008 B09216.56;29229 B09216.61;29529 B09216.57;29705 B09216.17;29827 B09216.18;29\
      995 B09216.19;30086 B09216.20;33534 B09216.21;33690 B09216.22;34044 B09216.23;34226 B092\
      16.24;33102 B09216.42;35063 B09216.43;35262 B09216.44;35364 B09216.45;35764 B09216.46;35\
      796 B09216.47;36009 B09216.48;36058 B09216.49;36144 B09216.25;36187 B09216.26;36256 B092\
      16.27;36307 B09216.28;36399 B09216.29;36437 B09216.30;36500 B09216.31;36572 B09216.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07775 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (236129) 67108864, degreeTerms% "07775 1;0778\
    0 -1;17178 -1;17578 -1;19968 -1;20573 -1;20281 -1;20695 -1;23849 -1;24031 -1;25003 -2;2550\
    4 -2;28006 -2;29531 -2;29829 -2;30089 -2;33694 -2;34230 -2;35065 -1;35366 -1;35797 -1;3605\
    9 -1;36188 -1;36308 -1;36438 -1;36573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07780 B09216.0;17178 B09216.50;17578 B09216.51;19968 B09216.52;20573 B09216.53;20281 B092\
      16.2;20695 B09216.4;23849 B09216.6;24031 B09216.8;25003 B09216.35;25504 B09216.37;28006 \
      B09216.39;29531 B09216.41;29829 B09216.10;30089 B09216.12;33694 B09216.14;34230 B09216.1\
      6;25003 B09216.54;25504 B09216.55;28006 B09216.56;29531 B09216.57;29829 B09216.18;30089 \
      B09216.20;33694 B09216.22;34230 B09216.24;35065 B09216.43;35366 B09216.45;35797 B09216.4\
      7;36059 B09216.49;36188 B09216.26;36308 B09216.28;36438 B09216.30;36573 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07775 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2898737) 67108864, degreeTerms% "07775 1;07779 \
    -1;17347 -1;17578 -1;20427 -1;20573 -1;20489 -1;20695 -1;23970 -1;24031 -1;25384 -2;25504 -2;2\
    9231 -2;29531 -2;29998 -2;30089 -2;34048 -2;34230 -2;35264 -1;35366 -1;36010 -1;36059 -1;3625\
    9 -1;36308 -1;36501 -1;36573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07779 B09216.0;17347 B09216.58;17578 B09216.51;20427 B09216.59;20573 B09216.53;20489 B092\
      16.3;20695 B09216.4;23970 B09216.7;24031 B09216.8;25384 B09216.36;25504 B09216.37;29231 \
      B09216.40;29531 B09216.41;29998 B09216.11;30089 B09216.12;34048 B09216.15;34230 B09216.1\
      6;25384 B09216.60;25504 B09216.55;29231 B09216.61;29531 B09216.57;29998 B09216.19;30089 \
      B09216.20;34048 B09216.23;34230 B09216.24;35264 B09216.44;35366 B09216.45;36010 B09216.4\
      8;36059 B09216.49;36259 B09216.27;36308 B09216.28;36501 B09216.31;36573 B09216.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07775 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (280403) 33554432, degreeTerms% "07775 1;0777\
    8 -1;19002 -1;19968 -1;20427 -1;20573 -1;23701 -1;23849 -1;23970 -1;24031 -1;27805 -2;2800\
    6 -2;29231 -2;29531 -2;33538 -2;33694 -2;34048 -2;34230 -2;35765 -1;35797 -1;36010 -1;3605\
    9 -1;36400 -1;36438 -1;36501 -1;36573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07778 B09216.0;19002 B09216.62;19968 B09216.52;20427 B09216.59;20573 B09216.53;23701 B092\
      16.5;23849 B09216.6;23970 B09216.7;24031 B09216.8;27805 B09216.38;28006 B09216.39;29231 \
      B09216.40;29531 B09216.41;33538 B09216.13;33694 B09216.14;34048 B09216.15;34230 B09216.1\
      6;27805 B09216.63;28006 B09216.56;29231 B09216.61;29531 B09216.57;33538 B09216.21;33694 \
      B09216.22;34048 B09216.23;34230 B09216.24;35765 B09216.71;35797 B09216.47;36010 B09216.4\
      8;36059 B09216.49;36400 B09216.29;36438 B09216.30;36501 B09216.31;36573 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07775 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-461407) 33554432, degreeTerms% "07775 1;07777 -\
    1;20038 -1;20281 -1;20489 -1;20695 -1;23701 -1;23849 -1;23970 -1;24031 -1;29707 -2;29829 -2;29\
    998 -2;30089 -2;33538 -2;33694 -2;34048 -2;34230 -2;36147 -1;36188 -1;36259 -1;36308 -1;36400 \
    -1;36438 -1;36501 -1;36573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07777 B09216.0;20038 B09216.1;20281 B09216.2;20489 B09216.3;20695 B09216.4;23701 B09216.5;2384\
    9 B09216.6;23970 B09216.7;24031 B09216.8;29707 B09216.9;29829 B09216.10;29998 B09216.11;30089 \
    B09216.12;33538 B09216.13;33694 B09216.14;34048 B09216.15;34230 B09216.16;29707 B09216.17;2982\
    9 B09216.18;29998 B09216.19;30089 B09216.20;33538 B09216.21;33694 B09216.22;34048 B09216.23;34\
    230 B09216.24;36147 B09216.25;36188 B09216.26;36259 B09216.27;36308 B09216.28;36400 B09216.29;\
    36438 B09216.30;36501 B09216.31;36573 B09216.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07775 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (582285) 67108864, degreeTerms% "07775 1;0777\
    6 -1;24779 -1;25003 -1;25384 -1;25504 -1;27805 -1;28006 -1;29231 -1;29531 -1;29707 -1;2982\
    9 -1;29998 -1;30089 -1;33538 -1;33694 -1;34048 -1;34230 -1;33115 -1;35065 -1;35264 -1;3536\
    6 -1;35765 -1;35797 -1;36010 -1;36059 -1;36147 -1;36188 -1;36259 -1;36308 -1;36400 -1;3643\
    8 -1;36501 -1;36573 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07776 B09216.33;24779 B09216.34;25003 B09216.35;25384 B09216.36;25504 B09216.37;27805 B09216.3\
    8;28006 B09216.39;29231 B09216.40;29531 B09216.41;29707 B09216.9;29829 B09216.10;29998 B09216.\
    11;30089 B09216.12;33538 B09216.13;33694 B09216.14;34048 B09216.15;34230 B09216.16;33115 B0921\
    6.42;35065 B09216.43;35264 B09216.44;35366 B09216.45;35765 B09216.71;35797 B09216.47;36010 B09\
    216.48;36059 B09216.49;36147 B09216.25;36188 B09216.26;36259 B09216.27;36308 B09216.28;36400 B\
    09216.29;36438 B09216.30;36501 B09216.31;36573 B09216.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (582285) 67108864, degreeTerms% "07775 1;07776 -\
    1;24779 -1;25003 -1;25384 -1;25504 -1;27805 -1;28006 -1;29231 -1;29531 -1;29707 -1;29829 -1;29\
    998 -1;30089 -1;33538 -1;33694 -1;34048 -1;34230 -1;33115 -1;35065 -1;35264 -1;35366 -1;35765 \
    -1;35797 -1;36010 -1;36059 -1;36147 -1;36188 -1;36259 -1;36308 -1;36400 -1;36438 -1;36501 -1;3\
    6573 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07781 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-554867) 16777216, degreeTerms% "07781 1;07\
    787 -1;17179 -1;17579 -1;19958 -1;20574 -1;20296 -1;20704 -1;23852 -1;24032 -1;24986 -1;25\
    489 -1;27976 -1;29514 -1;29831 -1;30100 -1;33695 -1;34231 -1;25004 -1;25506 -1;27995 -1;29\
    533 -1;29840 -1;30109 -1;33704 -1;34241 -1;35066 -1;35367 -1;35798 -1;36060 -1;36189 -1;36\
    309 -1;36439 -1;36574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07787 B09216.0;17179 B09216.50;17579 B09216.51;19958 B09216.52;20574 B09216.53;20296 B092\
      16.2;20704 B09216.4;23852 B09216.6;24032 B09216.8;24986 B09216.35;25489 B09216.37;27976 \
      B09216.39;29514 B09216.41;29831 B09216.10;30100 B09216.12;33695 B09216.14;34231 B09216.1\
      6;25004 B09216.72;25506 B09216.55;27995 B09216.56;29533 B09216.57;29840 B09216.18;30109 \
      B09216.20;33704 B09216.22;34241 B09216.24;35066 B09216.43;35367 B09216.45;35798 B09216.4\
      7;36060 B09216.49;36189 B09216.26;36309 B09216.28;36439 B09216.30;36574 B09216.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07781 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1319951) 67108864, degreeTerms% "07781 1;07\
    786 -1;17348 -1;17579 -1;20428 -1;20574 -1;20495 -1;20704 -1;23972 -1;24032 -1;25372 -1;25\
    489 -1;29214 -1;29514 -1;30008 -1;30100 -1;34049 -1;34231 -1;25386 -1;25506 -1;29233 -1;29\
    533 -1;30015 -1;30109 -1;34059 -1;34241 -1;35265 -1;35367 -1;36011 -1;36060 -1;36260 -1;36\
    309 -1;36502 -1;36574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07786 B09216.0;17348 B09216.58;17579 B09216.51;20428 B09216.59;20574 B09216.53;20495 B092\
      16.3;20704 B09216.4;23972 B09216.7;24032 B09216.8;25372 B09216.36;25489 B09216.37;29214 \
      B09216.40;29514 B09216.41;30008 B09216.11;30100 B09216.12;34049 B09216.15;34231 B09216.1\
      6;25386 B09216.60;25506 B09216.55;29233 B09216.61;29533 B09216.57;30015 B09216.19;30109 \
      B09216.20;34059 B09216.23;34241 B09216.24;35265 B09216.44;35367 B09216.45;36011 B09216.4\
      8;36060 B09216.49;36260 B09216.27;36309 B09216.28;36502 B09216.31;36574 B09216.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07781 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (449781) 67108864, degreeTerms% "07781 1;07785 -\
    1;19008 -1;19958 -1;20428 -1;20574 -1;23704 -1;23852 -1;23972 -1;24032 -1;27788 -1;27976 -1;29\
    214 -1;29514 -1;33539 -1;33695 -1;34049 -1;34231 -1;27797 -1;27995 -1;29233 -1;29533 -1;33548 \
    -1;33704 -1;34059 -1;34241 -1;35766 -1;35798 -1;36011 -1;36060 -1;36401 -1;36439 -1;36502 -1;3\
    6574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07785 B09216.0;19008 B09216.62;19958 B09216.52;20428 B09216.59;20574 B09216.53;23704 B092\
      16.5;23852 B09216.6;23972 B09216.7;24032 B09216.8;27788 B09216.38;27976 B09216.39;29214 \
      B09216.40;29514 B09216.41;33539 B09216.13;33695 B09216.14;34049 B09216.15;34231 B09216.1\
      6;27797 B09216.63;27995 B09216.56;29233 B09216.61;29533 B09216.57;33548 B09216.21;33704 \
      B09216.22;34059 B09216.23;34241 B09216.24;35766 B09216.46;35798 B09216.47;36011 B09216.4\
      8;36060 B09216.49;36401 B09216.29;36439 B09216.30;36502 B09216.31;36574 B09216.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07781 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1081263) 16777216, degreeTerms% "07781 1;0\
    7784 -1;20046 -1;20296 -1;20495 -1;20704 -1;23704 -1;23852 -1;23972 -1;24032 -1;29709 -1;2\
    9831 -1;30008 -1;30100 -1;33539 -1;33695 -1;34049 -1;34231 -1;29726 -1;29840 -1;30015 -1;3\
    0109 -1;33548 -1;33704 -1;34059 -1;34241 -1;36148 -1;36189 -1;36260 -1;36309 -1;36401 -1;3\
    6439 -1;36502 -1;36574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07784 B09216.0;20046 B09216.1;20296 B09216.2;20495 B09216.3;20704 B09216.4;23704 B09216.5;2385\
    2 B09216.6;23972 B09216.7;24032 B09216.8;29709 B09216.9;29831 B09216.10;30008 B09216.11;30100 \
    B09216.12;33539 B09216.13;33695 B09216.14;34049 B09216.15;34231 B09216.16;29726 B09216.17;2984\
    0 B09216.18;30015 B09216.19;30109 B09216.20;33548 B09216.21;33704 B09216.22;34059 B09216.23;34\
    241 B09216.24;36148 B09216.25;36189 B09216.26;36260 B09216.27;36309 B09216.28;36401 B09216.29;\
    36439 B09216.30;36502 B09216.31;36574 B09216.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07781 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1386157) 67108864, degreeTerms% "07781 1;07\
    783 -1;24756 -1;24986 -1;25372 -1;25489 -1;27788 -1;27976 -1;29214 -1;29514 -1;29709 -1;29\
    831 -1;30008 -1;30100 -1;33539 -1;33695 -1;34049 -1;34231 -1;33085 -1;35066 -1;35265 -1;35\
    367 -1;35766 -1;35798 -1;36011 -1;36060 -1;36148 -1;36189 -1;36260 -1;36309 -1;36401 -1;36\
    439 -1;36502 -1;36574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07783 B09216.0;24756 B09216.34;24986 B09216.35;25372 B09216.36;25489 B09216.37;27788 B092\
      16.38;27976 B09216.39;29214 B09216.40;29514 B09216.41;29709 B09216.9;29831 B09216.10;300\
      08 B09216.11;30100 B09216.12;33539 B09216.13;33695 B09216.14;34049 B09216.15;34231 B0921\
      6.16;33085 B09216.42;35066 B09216.43;35265 B09216.44;35367 B09216.45;35766 B09216.46;357\
      98 B09216.47;36011 B09216.48;36060 B09216.49;36148 B09216.25;36189 B09216.26;36260 B0921\
      6.27;36309 B09216.28;36401 B09216.29;36439 B09216.30;36502 B09216.31;36574 B09216.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09248


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07781 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (37513) 2097152, degreeTerms% "07781 1;07782 \
    -1;24780 -1;25004 -1;25386 -1;25506 -1;27797 -1;27995 -1;29233 -1;29533 -1;29726 -1;29840 \
    -1;30015 -1;30109 -1;33548 -1;33704 -1;34059 -1;34241 -1;33085 -1;35066 -1;35265 -1;35367 \
    -1;35766 -1;35798 -1;36011 -1;36060 -1;36148 -1;36189 -1;36260 -1;36309 -1;36401 -1;36439 \
    -1;36502 -1;36574 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07782 B09216.0;24780 B09216.64;25004 B09216.72;25386 B09216.60;25506 B09216.55;27797 B092\
      16.63;27995 B09216.56;29233 B09216.61;29533 B09216.57;29726 B09216.17;29840 B09216.18;30\
      015 B09216.19;30109 B09216.20;33548 B09216.21;33704 B09216.22;34059 B09216.23;34241 B092\
      16.24;33085 B09216.42;35066 B09216.43;35265 B09216.44;35367 B09216.45;35766 B09216.46;35\
      798 B09216.47;36011 B09216.48;36060 B09216.49;36148 B09216.25;36189 B09216.26;36260 B092\
      16.27;36309 B09216.28;36401 B09216.29;36439 B09216.30;36502 B09216.31;36574 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07788 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-435317) 67108864, degreeTerms% "07788 1;07793 -\
    1;17180 -1;17580 -1;19959 -1;20575 -1;20297 -1;20705 -1;23853 -1;24033 -1;24990 -2;25492 -2;27\
    978 -2;29516 -2;29833 -2;30101 -2;33696 -2;34232 -2;35067 -1;35368 -1;35799 -1;36061 -1;36190 \
    -1;36310 -1;36440 -1;36575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07793 B09216.0;17180 B09216.50;17580 B09216.51;19959 B09216.52;20575 B09216.53;20297 B092\
      16.2;20705 B09216.4;23853 B09216.6;24033 B09216.8;24990 B09216.35;25492 B09216.37;27978 \
      B09216.39;29516 B09216.41;29833 B09216.10;30101 B09216.12;33696 B09216.14;34232 B09216.1\
      6;24990 B09216.54;25492 B09216.55;27978 B09216.56;29516 B09216.57;29833 B09216.18;30101 \
      B09216.20;33696 B09216.22;34232 B09216.24;35067 B09216.43;35368 B09216.45;35799 B09216.4\
      7;36061 B09216.49;36190 B09216.26;36310 B09216.28;36440 B09216.30;36575 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07788 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (355737) 8388608, degreeTerms% "07788 1;0779\
    2 -1;17349 -1;17580 -1;20429 -1;20575 -1;20496 -1;20705 -1;23973 -1;24033 -1;25374 -2;2549\
    2 -2;29216 -2;29516 -2;30009 -2;30101 -2;34050 -2;34232 -2;35266 -1;35368 -1;36012 -1;3606\
    1 -1;36261 -1;36310 -1;36503 -1;36575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07792 B09216.0;17349 B09216.58;17580 B09216.51;20429 B09216.59;20575 B09216.53;20496 B092\
      16.3;20705 B09216.4;23973 B09216.7;24033 B09216.8;25374 B09216.36;25492 B09216.37;29216 \
      B09216.40;29516 B09216.41;30009 B09216.11;30101 B09216.12;34050 B09216.15;34232 B09216.1\
      6;25374 B09216.60;25492 B09216.55;29216 B09216.61;29516 B09216.57;30009 B09216.19;30101 \
      B09216.20;34050 B09216.23;34232 B09216.24;35266 B09216.44;35368 B09216.45;36012 B09216.4\
      8;36061 B09216.49;36261 B09216.27;36310 B09216.28;36503 B09216.31;36575 B09216.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07788 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-416457) 16777216, degreeTerms% "07788 1;07791 -\
    1;19009 -1;19959 -1;20429 -1;20575 -1;23705 -1;23853 -1;23973 -1;24033 -1;27789 -2;27978 -2;29\
    216 -2;29516 -2;33540 -2;33696 -2;34050 -2;34232 -2;35767 -1;35799 -1;36012 -1;36061 -1;36402 \
    -1;36440 -1;36503 -1;36575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07791 B09216.0;19009 B09216.62;19959 B09216.52;20429 B09216.59;20575 B09216.53;23705 B092\
      16.5;23853 B09216.6;23973 B09216.7;24033 B09216.8;27789 B09216.38;27978 B09216.39;29216 \
      B09216.40;29516 B09216.41;33540 B09216.13;33696 B09216.14;34050 B09216.15;34232 B09216.1\
      6;27789 B09216.63;27978 B09216.56;29216 B09216.61;29516 B09216.57;33540 B09216.21;33696 \
      B09216.22;34050 B09216.23;34232 B09216.24;35767 B09216.46;35799 B09216.47;36012 B09216.4\
      8;36061 B09216.49;36402 B09216.29;36440 B09216.30;36503 B09216.31;36575 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07788 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5745061) 67108864, degreeTerms% "07788 1;07790 \
    -1;20047 -1;20297 -1;20496 -1;20705 -1;23705 -1;23853 -1;23973 -1;24033 -1;29711 -2;29833 -2;3\
    0009 -2;30101 -2;33540 -2;33696 -2;34050 -2;34232 -2;36149 -1;36190 -1;36261 -1;36310 -1;3640\
    2 -1;36440 -1;36503 -1;36575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07790 B09216.0;20047 B09216.1;20297 B09216.2;20496 B09216.3;20705 B09216.4;23705 B09216.5;2385\
    3 B09216.6;23973 B09216.7;24033 B09216.8;29711 B09216.9;29833 B09216.10;30009 B09216.11;30101 \
    B09216.12;33540 B09216.13;33696 B09216.14;34050 B09216.15;34232 B09216.16;29711 B09216.17;2983\
    3 B09216.18;30009 B09216.19;30101 B09216.20;33540 B09216.21;33696 B09216.22;34050 B09216.23;34\
    232 B09216.24;36149 B09216.25;36190 B09216.26;36261 B09216.27;36310 B09216.28;36402 B09216.29;\
    36440 B09216.30;36503 B09216.31;36575 B09216.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07788 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (27479) 8388608, degreeTerms% "07788 1;07789 \
    -1;24759 -1;24990 -1;25374 -1;25492 -1;27789 -1;27978 -1;29216 -1;29516 -1;29711 -1;29833 \
    -1;30009 -1;30101 -1;33540 -1;33696 -1;34050 -1;34232 -1;33088 -1;35067 -1;35266 -1;35368 \
    -1;35767 -1;35799 -1;36012 -1;36061 -1;36149 -1;36190 -1;36261 -1;36310 -1;36402 -1;36440 \
    -1;36503 -1;36575 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07789 B09216.33;24759 B09216.34;24990 B09216.35;25374 B09216.36;25492 B09216.37;27789 B09216.3\
    8;27978 B09216.39;29216 B09216.40;29516 B09216.41;29711 B09216.9;29833 B09216.10;30009 B09216.\
    11;30101 B09216.12;33540 B09216.13;33696 B09216.14;34050 B09216.15;34232 B09216.16;33088 B0921\
    6.42;35067 B09216.43;35266 B09216.44;35368 B09216.45;35767 B09216.46;35799 B09216.47;36012 B09\
    216.48;36061 B09216.49;36149 B09216.25;36190 B09216.26;36261 B09216.27;36310 B09216.28;36402 B\
    09216.29;36440 B09216.30;36503 B09216.31;36575 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (27479) 8388608, degreeTerms% "07788 1;07789 \
    -1;24759 -1;24990 -1;25374 -1;25492 -1;27789 -1;27978 -1;29216 -1;29516 -1;29711 -1;29833 \
    -1;30009 -1;30101 -1;33540 -1;33696 -1;34050 -1;34232 -1;33088 -1;35067 -1;35266 -1;35368 \
    -1;35767 -1;35799 -1;36012 -1;36061 -1;36149 -1;36190 -1;36261 -1;36310 -1;36402 -1;36440 \
    -1;36503 -1;36575 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07794 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (627257) 33554432, degreeTerms% "07794 1;0780\
    0 -1;17182 -1;17581 -1;19961 -1;20576 -1;20298 -1;20706 -1;23854 -1;24034 -1;24992 -1;2549\
    3 -1;27980 -1;29517 -1;29835 -1;30103 -1;33697 -1;34234 -1;25005 -1;25507 -1;27997 -1;2953\
    4 -1;29841 -1;30111 -1;33705 -1;34243 -1;35068 -1;35370 -1;35803 -1;36066 -1;36194 -1;3631\
    5 -1;36443 -1;36576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07800 B09216.0;17182 B09216.50;17581 B09216.51;19961 B09216.52;20576 B09216.53;20298 B092\
      16.2;20706 B09216.4;23854 B09216.6;24034 B09216.8;24992 B09216.35;25493 B09216.37;27980 \
      B09216.39;29517 B09216.41;29835 B09216.10;30103 B09216.12;33697 B09216.14;34234 B09216.1\
      6;25005 B09216.72;25507 B09216.55;27997 B09216.56;29534 B09216.57;29841 B09216.73;30111 \
      B09216.20;33705 B09216.22;34243 B09216.24;35068 B09216.43;35370 B09216.45;35803 B09216.4\
      7;36066 B09216.49;36194 B09216.26;36315 B09216.28;36443 B09216.30;36576 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07794 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-597325) 67108864, degreeTerms% "07794 1;07799 -\
    1;17326 -1;17581 -1;20419 -1;20576 -1;20468 -1;20706 -1;23961 -1;24034 -1;25375 -1;25493 -1;29\
    217 -1;29517 -1;30010 -1;30103 -1;34052 -1;34234 -1;25377 -1;25507 -1;29234 -1;29534 -1;30011 \
    -1;30111 -1;34061 -1;34243 -1;35268 -1;35370 -1;36014 -1;36066 -1;36263 -1;36315 -1;36504 -1;3\
    6576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07799 B09216.0;17326 B09216.58;17581 B09216.51;20419 B09216.65;20576 B09216.53;20468 B09216.3;\
    20706 B09216.4;23961 B09216.66;24034 B09216.8;25375 B09216.36;25493 B09216.37;29217 B09216.40;\
    29517 B09216.41;30010 B09216.11;30103 B09216.12;34052 B09216.15;34234 B09216.16;25377 B09216.6\
    8;25507 B09216.55;29234 B09216.61;29534 B09216.57;30011 B09216.74;30111 B09216.20;34061 B09216\
    .23;34243 B09216.24;35268 B09216.44;35370 B09216.45;36014 B09216.48;36066 B09216.49;36263 B092\
    16.27;36315 B09216.28;36504 B09216.31;36576 B09216.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07794 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (4170155) 67108864, degreeTerms% "07794 1;07798 -\
    1;18996 -1;19961 -1;20419 -1;20576 -1;23706 -1;23854 -1;23961 -1;24034 -1;27791 -1;27980 -1;29\
    217 -1;29517 -1;33541 -1;33697 -1;34052 -1;34234 -1;27792 -1;27997 -1;29234 -1;29534 -1;33549 \
    -1;33705 -1;34061 -1;34243 -1;35768 -1;35803 -1;36014 -1;36066 -1;36405 -1;36443 -1;36504 -1;3\
    6576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07798 B09216.0;18996 B09216.62;19961 B09216.52;20419 B09216.65;20576 B09216.53;23706 B09216.5;\
    23854 B09216.6;23961 B09216.66;24034 B09216.8;27791 B09216.38;27980 B09216.39;29217 B09216.40;\
    29517 B09216.41;33541 B09216.13;33697 B09216.14;34052 B09216.15;34234 B09216.16;27792 B09216.7\
    0;27997 B09216.56;29234 B09216.61;29534 B09216.57;33549 B09216.21;33705 B09216.22;34061 B09216\
    .23;34243 B09216.24;35768 B09216.71;35803 B09216.47;36014 B09216.48;36066 B09216.49;36405 B092\
    16.29;36443 B09216.30;36504 B09216.31;36576 B09216.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07794 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3503079) 33554432, degreeTerms% "07794 1;0\
    7797 -1;20048 -1;20298 -1;20468 -1;20706 -1;23706 -1;23854 -1;23961 -1;24034 -1;29713 -1;2\
    9835 -1;30010 -1;30103 -1;33541 -1;33697 -1;34052 -1;34234 -1;29728 -1;29841 -1;30011 -1;3\
    0111 -1;33549 -1;33705 -1;34061 -1;34243 -1;36150 -1;36194 -1;36263 -1;36315 -1;36405 -1;3\
    6443 -1;36504 -1;36576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07797 B09216.0;20048 B09216.1;20298 B09216.2;20468 B09216.3;20706 B09216.4;23706 B09216.5;2385\
    4 B09216.6;23961 B09216.66;24034 B09216.8;29713 B09216.9;29835 B09216.10;30010 B09216.11;3010\
    3 B09216.12;33541 B09216.13;33697 B09216.14;34052 B09216.15;34234 B09216.16;29728 B09216.17;29\
    841 B09216.73;30011 B09216.74;30111 B09216.20;33549 B09216.21;33705 B09216.22;34061 B09216.23;\
    34243 B09216.24;36150 B09216.25;36194 B09216.26;36263 B09216.27;36315 B09216.28;36405 B09216.2\
    9;36443 B09216.30;36504 B09216.31;36576 B09216.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07794 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (166225) 8388608, degreeTerms% "07794 1;0779\
    6 -1;24761 -1;24992 -1;25375 -1;25493 -1;27791 -1;27980 -1;29217 -1;29517 -1;29713 -1;2983\
    5 -1;30010 -1;30103 -1;33541 -1;33697 -1;34052 -1;34234 -1;33093 -1;35068 -1;35268 -1;3537\
    0 -1;35768 -1;35803 -1;36014 -1;36066 -1;36150 -1;36194 -1;36263 -1;36315 -1;36405 -1;3644\
    3 -1;36504 -1;36576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07796 B09216.0;24761 B09216.34;24992 B09216.35;25375 B09216.36;25493 B09216.37;27791 B092\
      16.38;27980 B09216.39;29217 B09216.40;29517 B09216.41;29713 B09216.9;29835 B09216.10;300\
      10 B09216.11;30103 B09216.12;33541 B09216.13;33697 B09216.14;34052 B09216.15;34234 B0921\
      6.16;33093 B09216.42;35068 B09216.43;35268 B09216.44;35370 B09216.45;35768 B09216.71;358\
      03 B09216.47;36014 B09216.48;36066 B09216.49;36150 B09216.25;36194 B09216.26;36263 B0921\
      6.27;36315 B09216.28;36405 B09216.29;36443 B09216.30;36504 B09216.31;36576 B09216.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07794 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (448339) 8388608, degreeTerms% "07794 1;0779\
    5 -1;24782 -1;25005 -1;25377 -1;25507 -1;27792 -1;27997 -1;29234 -1;29534 -1;29728 -1;2984\
    1 -1;30011 -1;30111 -1;33549 -1;33705 -1;34061 -1;34243 -1;33093 -1;35068 -1;35268 -1;3537\
    0 -1;35768 -1;35803 -1;36014 -1;36066 -1;36150 -1;36194 -1;36263 -1;36315 -1;36405 -1;3644\
    3 -1;36504 -1;36576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07795 B09216.0;24782 B09216.64;25005 B09216.72;25377 B09216.68;25507 B09216.55;27792 B092\
      16.70;27997 B09216.56;29234 B09216.61;29534 B09216.57;29728 B09216.17;29841 B09216.73;30\
      011 B09216.74;30111 B09216.20;33549 B09216.21;33705 B09216.22;34061 B09216.23;34243 B092\
      16.24;33093 B09216.42;35068 B09216.43;35268 B09216.44;35370 B09216.45;35768 B09216.71;35\
      803 B09216.47;36014 B09216.48;36066 B09216.49;36150 B09216.25;36194 B09216.26;36263 B092\
      16.27;36315 B09216.28;36405 B09216.29;36443 B09216.30;36504 B09216.31;36576 B09216.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07801 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (268301) 16777216, degreeTerms% "07801 1;07807 -\
    1;17183 -1;17582 -1;19963 -1;20578 -1;20299 -1;20707 -1;23855 -1;24035 -1;24991 -1;25494 -1;27\
    983 -1;29519 -1;29834 -1;30104 -1;33698 -1;34235 -1;25006 -1;25509 -1;28001 -1;29537 -1;29842 \
    -1;30113 -1;33707 -1;34245 -1;35069 -1;35371 -1;35804 -1;36067 -1;36195 -1;36316 -1;36444 -1;3\
    6577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07807 B09216.0;17183 B09216.50;17582 B09216.51;19963 B09216.52;20578 B09216.53;20299 B092\
      16.2;20707 B09216.4;23855 B09216.6;24035 B09216.8;24991 B09216.35;25494 B09216.37;27983 \
      B09216.39;29519 B09216.41;29834 B09216.10;30104 B09216.12;33698 B09216.14;34235 B09216.1\
      6;25006 B09216.72;25509 B09216.55;28001 B09216.56;29537 B09216.57;29842 B09216.18;30113 \
      B09216.20;33707 B09216.22;34245 B09216.24;35069 B09216.43;35371 B09216.45;35804 B09216.4\
      7;36067 B09216.49;36195 B09216.26;36316 B09216.28;36444 B09216.30;36577 B09216.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07801 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2480893) 67108864, degreeTerms% "07801 1;0\
    7806 -1;17333 -1;17582 -1;20430 -1;20578 -1;20482 -1;20707 -1;23974 -1;24035 -1;25366 -1;2\
    5494 -1;29219 -1;29519 -1;30002 -1;30104 -1;34053 -1;34235 -1;25387 -1;25509 -1;29237 -1;2\
    9537 -1;30016 -1;30113 -1;34063 -1;34245 -1;35269 -1;35371 -1;36015 -1;36067 -1;36264 -1;3\
    6316 -1;36505 -1;36577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07806 B09216.0;17333 B09216.58;17582 B09216.51;20430 B09216.59;20578 B09216.53;20482 B092\
      16.3;20707 B09216.4;23974 B09216.7;24035 B09216.8;25366 B09216.67;25494 B09216.37;29219 \
      B09216.40;29519 B09216.41;30002 B09216.75;30104 B09216.12;34053 B09216.15;34235 B09216.1\
      6;25387 B09216.60;25509 B09216.55;29237 B09216.61;29537 B09216.57;30016 B09216.19;30113 \
      B09216.20;34063 B09216.23;34245 B09216.24;35269 B09216.44;35371 B09216.45;36015 B09216.4\
      8;36067 B09216.49;36264 B09216.27;36316 B09216.28;36505 B09216.31;36577 B09216.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07801 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (68655) 33554432, degreeTerms% "07801 1;0780\
    5 -1;19011 -1;19963 -1;20430 -1;20578 -1;23707 -1;23855 -1;23974 -1;24035 -1;27794 -1;2798\
    3 -1;29219 -1;29519 -1;33542 -1;33698 -1;34053 -1;34235 -1;27802 -1;28001 -1;29237 -1;2953\
    7 -1;33551 -1;33707 -1;34063 -1;34245 -1;35769 -1;35804 -1;36015 -1;36067 -1;36406 -1;3644\
    4 -1;36505 -1;36577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07805 B09216.0;19011 B09216.62;19963 B09216.52;20430 B09216.59;20578 B09216.53;23707 B092\
      16.5;23855 B09216.6;23974 B09216.7;24035 B09216.8;27794 B09216.38;27983 B09216.39;29219 \
      B09216.40;29519 B09216.41;33542 B09216.13;33698 B09216.14;34053 B09216.15;34235 B09216.1\
      6;27802 B09216.63;28001 B09216.56;29237 B09216.61;29537 B09216.57;33551 B09216.21;33707 \
      B09216.22;34063 B09216.23;34245 B09216.24;35769 B09216.46;35804 B09216.47;36015 B09216.4\
      8;36067 B09216.49;36406 B09216.29;36444 B09216.30;36505 B09216.31;36577 B09216.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09264


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07801 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4001933) 67108864, degreeTerms% "07801 1;07\
    804 -1;20049 -1;20299 -1;20482 -1;20707 -1;23707 -1;23855 -1;23974 -1;24035 -1;29712 -1;29\
    834 -1;30002 -1;30104 -1;33542 -1;33698 -1;34053 -1;34235 -1;29729 -1;29842 -1;30016 -1;30\
    113 -1;33551 -1;33707 -1;34063 -1;34245 -1;36151 -1;36195 -1;36264 -1;36316 -1;36406 -1;36\
    444 -1;36505 -1;36577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07804 B09216.0;20049 B09216.1;20299 B09216.2;20482 B09216.3;20707 B09216.4;23707 B09216.5;2385\
    5 B09216.6;23974 B09216.7;24035 B09216.8;29712 B09216.9;29834 B09216.10;30002 B09216.75;30104 \
    B09216.12;33542 B09216.13;33698 B09216.14;34053 B09216.15;34235 B09216.16;29729 B09216.17;2984\
    2 B09216.18;30016 B09216.19;30113 B09216.20;33551 B09216.21;33707 B09216.22;34063 B09216.23;34\
    245 B09216.24;36151 B09216.25;36195 B09216.26;36264 B09216.27;36316 B09216.28;36406 B09216.29;\
    36444 B09216.30;36505 B09216.31;36577 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07801 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1041763) 33554432, degreeTerms% "07801 1;07\
    803 -1;24760 -1;24991 -1;25366 -1;25494 -1;27794 -1;27983 -1;29219 -1;29519 -1;29712 -1;29\
    834 -1;30002 -1;30104 -1;33542 -1;33698 -1;34053 -1;34235 -1;33086 -1;35069 -1;35269 -1;35\
    371 -1;35769 -1;35804 -1;36015 -1;36067 -1;36151 -1;36195 -1;36264 -1;36316 -1;36406 -1;36\
    444 -1;36505 -1;36577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07803 B09216.0;24760 B09216.34;24991 B09216.35;25366 B09216.67;25494 B09216.37;27794 B092\
      16.38;27983 B09216.39;29219 B09216.40;29519 B09216.41;29712 B09216.9;29834 B09216.10;300\
      02 B09216.75;30104 B09216.12;33542 B09216.13;33698 B09216.14;34053 B09216.15;34235 B0921\
      6.16;33086 B09216.42;35069 B09216.43;35269 B09216.44;35371 B09216.45;35769 B09216.46;358\
      04 B09216.47;36015 B09216.48;36067 B09216.49;36151 B09216.25;36195 B09216.26;36264 B0921\
      6.27;36316 B09216.28;36406 B09216.29;36444 B09216.30;36505 B09216.31;36577 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07801 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2810895) 67108864, degreeTerms% "07801 1;07\
    802 -1;24783 -1;25006 -1;25387 -1;25509 -1;27802 -1;28001 -1;29237 -1;29537 -1;29729 -1;29\
    842 -1;30016 -1;30113 -1;33551 -1;33707 -1;34063 -1;34245 -1;33086 -1;35069 -1;35269 -1;35\
    371 -1;35769 -1;35804 -1;36015 -1;36067 -1;36151 -1;36195 -1;36264 -1;36316 -1;36406 -1;36\
    444 -1;36505 -1;36577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07802 B09216.0;24783 B09216.64;25006 B09216.72;25387 B09216.60;25509 B09216.55;27802 B092\
      16.63;28001 B09216.56;29237 B09216.61;29537 B09216.57;29729 B09216.17;29842 B09216.18;30\
      016 B09216.19;30113 B09216.20;33551 B09216.21;33707 B09216.22;34063 B09216.23;34245 B092\
      16.24;33086 B09216.42;35069 B09216.43;35269 B09216.44;35371 B09216.45;35769 B09216.46;35\
      804 B09216.47;36015 B09216.48;36067 B09216.49;36151 B09216.25;36195 B09216.26;36264 B092\
      16.27;36316 B09216.28;36406 B09216.29;36444 B09216.30;36505 B09216.31;36577 B09216.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07808 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1273983) 33554432, degreeTerms% "07808 1;07\
    814 -1;17184 -1;17583 -1;19964 -1;20579 -1;20300 -1;20708 -1;23856 -1;24036 -1;24993 -1;25\
    496 -1;27984 -1;29520 -1;29836 -1;30105 -1;33699 -1;34236 -1;25005 -1;25508 -1;28000 -1;29\
    536 -1;29841 -1;30112 -1;33706 -1;34244 -1;35070 -1;35372 -1;35805 -1;36068 -1;36196 -1;36\
    317 -1;36445 -1;36578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07814 B09216.0;17184 B09216.50;17583 B09216.51;19964 B09216.52;20579 B09216.53;20300 B092\
      16.2;20708 B09216.4;23856 B09216.6;24036 B09216.8;24993 B09216.35;25496 B09216.37;27984 \
      B09216.39;29520 B09216.41;29836 B09216.10;30105 B09216.12;33699 B09216.14;34236 B09216.1\
      6;25005 B09216.54;25508 B09216.55;28000 B09216.56;29536 B09216.57;29841 B09216.18;30112 \
      B09216.20;33706 B09216.22;34244 B09216.24;35070 B09216.43;35372 B09216.45;35805 B09216.4\
      7;36068 B09216.49;36196 B09216.26;36317 B09216.28;36445 B09216.30;36578 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07808 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (414473) 16777216, degreeTerms% "07808 1;0781\
    3 -1;17334 -1;17583 -1;20431 -1;20579 -1;20483 -1;20708 -1;23975 -1;24036 -1;25377 -1;2549\
    6 -1;29220 -1;29520 -1;30011 -1;30105 -1;34054 -1;34236 -1;25369 -1;25508 -1;29236 -1;2953\
    6 -1;30004 -1;30112 -1;34062 -1;34244 -1;35270 -1;35372 -1;36016 -1;36068 -1;36265 -1;3631\
    7 -1;36506 -1;36578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07813 B09216.0;17334 B09216.76;17583 B09216.51;20431 B09216.59;20579 B09216.53;20483 B092\
      16.77;20708 B09216.4;23975 B09216.7;24036 B09216.8;25377 B09216.36;25496 B09216.37;2922\
      0 B09216.40;29520 B09216.41;30011 B09216.11;30105 B09216.12;34054 B09216.15;34236 B09216\
      .16;25369 B09216.68;25508 B09216.55;29236 B09216.61;29536 B09216.57;30004 B09216.74;3011\
      2 B09216.20;34062 B09216.23;34244 B09216.24;35270 B09216.44;35372 B09216.45;36016 B09216\
      .48;36068 B09216.49;36265 B09216.27;36317 B09216.28;36506 B09216.31;36578 B09216.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07808 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1244883) 33554432, degreeTerms% "07808 1;07812 -\
    1;19012 -1;19964 -1;20431 -1;20579 -1;23708 -1;23856 -1;23975 -1;24036 -1;27795 -1;27984 -1;29\
    220 -1;29520 -1;33543 -1;33699 -1;34054 -1;34236 -1;27801 -1;28000 -1;29236 -1;29536 -1;33550 \
    -1;33706 -1;34062 -1;34244 -1;35770 -1;35805 -1;36016 -1;36068 -1;36407 -1;36445 -1;36506 -1;3\
    6578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07812 B09216.0;19012 B09216.62;19964 B09216.52;20431 B09216.59;20579 B09216.53;23708 B092\
      16.5;23856 B09216.6;23975 B09216.7;24036 B09216.8;27795 B09216.38;27984 B09216.39;29220 \
      B09216.40;29520 B09216.41;33543 B09216.13;33699 B09216.14;34054 B09216.15;34236 B09216.1\
      6;27801 B09216.63;28000 B09216.56;29236 B09216.61;29536 B09216.57;33550 B09216.21;33706 \
      B09216.22;34062 B09216.23;34244 B09216.24;35770 B09216.46;35805 B09216.47;36016 B09216.4\
      8;36068 B09216.49;36407 B09216.29;36445 B09216.30;36506 B09216.31;36578 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07808 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (415199) 67108864, degreeTerms% "07808 1;0781\
    1 -1;20050 -1;20300 -1;20483 -1;20708 -1;23708 -1;23856 -1;23975 -1;24036 -1;29714 -1;2983\
    6 -1;30011 -1;30105 -1;33543 -1;33699 -1;34054 -1;34236 -1;29727 -1;29841 -1;30004 -1;3011\
    2 -1;33550 -1;33706 -1;34062 -1;34244 -1;36152 -1;36196 -1;36265 -1;36317 -1;36407 -1;3644\
    5 -1;36506 -1;36578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07811 B09216.0;20050 B09216.1;20300 B09216.2;20483 B09216.77;20708 B09216.4;23708 B09216.5;238\
    56 B09216.6;23975 B09216.7;24036 B09216.8;29714 B09216.9;29836 B09216.10;30011 B09216.11;3010\
    5 B09216.12;33543 B09216.13;33699 B09216.14;34054 B09216.15;34236 B09216.16;29727 B09216.17;29\
    841 B09216.18;30004 B09216.74;30112 B09216.20;33550 B09216.21;33706 B09216.22;34062 B09216.23;\
    34244 B09216.24;36152 B09216.25;36196 B09216.26;36265 B09216.27;36317 B09216.28;36407 B09216.2\
    9;36445 B09216.30;36506 B09216.31;36578 B09216.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07808 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1738299) 67108864, degreeTerms% "07808 1;07\
    810 -1;24762 -1;24993 -1;25377 -1;25496 -1;27795 -1;27984 -1;29220 -1;29520 -1;29714 -1;29\
    836 -1;30011 -1;30105 -1;33543 -1;33699 -1;34054 -1;34236 -1;33089 -1;35070 -1;35270 -1;35\
    372 -1;35770 -1;35805 -1;36016 -1;36068 -1;36152 -1;36196 -1;36265 -1;36317 -1;36407 -1;36\
    445 -1;36506 -1;36578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07810 B09216.0;24762 B09216.34;24993 B09216.35;25377 B09216.36;25496 B09216.37;27795 B092\
      16.38;27984 B09216.39;29220 B09216.40;29520 B09216.41;29714 B09216.9;29836 B09216.10;300\
      11 B09216.11;30105 B09216.12;33543 B09216.13;33699 B09216.14;34054 B09216.15;34236 B0921\
      6.16;33089 B09216.42;35070 B09216.43;35270 B09216.44;35372 B09216.45;35770 B09216.46;358\
      05 B09216.47;36016 B09216.48;36068 B09216.49;36152 B09216.25;36196 B09216.26;36265 B0921\
      6.27;36317 B09216.28;36407 B09216.29;36445 B09216.30;36506 B09216.31;36578 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07808 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-372045) 16777216, degreeTerms% "07808 1;07809 -\
    1;24781 -1;25005 -1;25369 -1;25508 -1;27801 -1;28000 -1;29236 -1;29536 -1;29727 -1;29841 -1;30\
    004 -1;30112 -1;33550 -1;33706 -1;34062 -1;34244 -1;33089 -1;35070 -1;35270 -1;35372 -1;35770 \
    -1;35805 -1;36016 -1;36068 -1;36152 -1;36196 -1;36265 -1;36317 -1;36407 -1;36445 -1;36506 -1;3\
    6578 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07809 B09216.0;24781 B09216.64;25005 B09216.54;25369 B09216.68;25508 B09216.55;27801 B092\
      16.63;28000 B09216.56;29236 B09216.61;29536 B09216.57;29727 B09216.17;29841 B09216.18;30\
      004 B09216.74;30112 B09216.20;33550 B09216.21;33706 B09216.22;34062 B09216.23;34244 B092\
      16.24;33089 B09216.42;35070 B09216.43;35270 B09216.44;35372 B09216.45;35770 B09216.46;35\
      805 B09216.47;36016 B09216.48;36068 B09216.49;36152 B09216.25;36196 B09216.26;36265 B092\
      16.27;36317 B09216.28;36407 B09216.29;36445 B09216.30;36506 B09216.31;36578 B09216.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07815 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1003575) 67108864, degreeTerms% "07815 1;07\
    821 -1;17185 -1;17584 -1;19962 -1;20581 -1;20301 -1;20709 -1;23857 -1;24038 -1;24995 -1;25\
    497 -1;27982 -1;29522 -1;29838 -1;30108 -1;33703 -1;34240 -1;25007 -1;25510 -1;27999 -1;29\
    539 -1;29844 -1;30116 -1;33711 -1;34249 -1;35073 -1;35375 -1;35806 -1;36069 -1;36197 -1;36\
    318 -1;36446 -1;36579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07821 B09216.0;17185 B09216.50;17584 B09216.51;19962 B09216.52;20581 B09216.53;20301 B092\
      16.2;20709 B09216.4;23857 B09216.6;24038 B09216.8;24995 B09216.35;25497 B09216.37;27982 \
      B09216.39;29522 B09216.41;29838 B09216.10;30108 B09216.12;33703 B09216.14;34240 B09216.1\
      6;25007 B09216.72;25510 B09216.55;27999 B09216.56;29539 B09216.57;29844 B09216.18;30116 \
      B09216.20;33711 B09216.22;34249 B09216.24;35073 B09216.43;35375 B09216.45;35806 B09216.4\
      7;36069 B09216.49;36197 B09216.26;36318 B09216.28;36446 B09216.30;36579 B09216.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07815 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3066683) 33554432, degreeTerms% "07815 1;0\
    7820 -1;17350 -1;17584 -1;20433 -1;20581 -1;20497 -1;20709 -1;23977 -1;24038 -1;25378 -1;2\
    5497 -1;29222 -1;29522 -1;30014 -1;30108 -1;34058 -1;34240 -1;25388 -1;25510 -1;29239 -1;2\
    9539 -1;30019 -1;30116 -1;34067 -1;34249 -1;35273 -1;35375 -1;36017 -1;36069 -1;36266 -1;3\
    6318 -1;36507 -1;36579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07820 B09216.0;17350 B09216.58;17584 B09216.51;20433 B09216.59;20581 B09216.53;20497 B092\
      16.3;20709 B09216.4;23977 B09216.7;24038 B09216.8;25378 B09216.36;25497 B09216.37;29222 \
      B09216.40;29522 B09216.41;30014 B09216.11;30108 B09216.12;34058 B09216.15;34240 B09216.1\
      6;25388 B09216.60;25510 B09216.55;29239 B09216.61;29539 B09216.57;30019 B09216.19;30116 \
      B09216.20;34067 B09216.23;34249 B09216.24;35273 B09216.44;35375 B09216.45;36017 B09216.4\
      8;36069 B09216.49;36266 B09216.27;36318 B09216.28;36507 B09216.31;36579 B09216.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07815 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1485595) 33554432, degreeTerms% "07815 1;07\
    819 -1;19001 -1;19962 -1;20433 -1;20581 -1;23709 -1;23857 -1;23977 -1;24038 -1;27793 -1;27\
    982 -1;29222 -1;29522 -1;33547 -1;33703 -1;34058 -1;34240 -1;27800 -1;27999 -1;29239 -1;29\
    539 -1;33555 -1;33711 -1;34067 -1;34249 -1;35763 -1;35806 -1;36017 -1;36069 -1;36408 -1;36\
    446 -1;36507 -1;36579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07819 B09216.0;19001 B09216.62;19962 B09216.52;20433 B09216.59;20581 B09216.53;23709 B092\
      16.5;23857 B09216.6;23977 B09216.7;24038 B09216.8;27793 B09216.38;27982 B09216.39;29222 \
      B09216.40;29522 B09216.41;33547 B09216.13;33703 B09216.14;34058 B09216.15;34240 B09216.1\
      6;27800 B09216.63;27999 B09216.56;29239 B09216.61;29539 B09216.57;33555 B09216.21;33711 \
      B09216.22;34067 B09216.23;34249 B09216.24;35763 B09216.71;35806 B09216.47;36017 B09216.4\
      8;36069 B09216.49;36408 B09216.29;36446 B09216.30;36507 B09216.31;36579 B09216.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07815 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-5193209) 67108864, degreeTerms% "07815 1;0\
    7818 -1;20051 -1;20301 -1;20497 -1;20709 -1;23709 -1;23857 -1;23977 -1;24038 -1;29716 -1;2\
    9838 -1;30014 -1;30108 -1;33547 -1;33703 -1;34058 -1;34240 -1;29731 -1;29844 -1;30019 -1;3\
    0116 -1;33555 -1;33711 -1;34067 -1;34249 -1;36153 -1;36197 -1;36266 -1;36318 -1;36408 -1;3\
    6446 -1;36507 -1;36579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07818 B09216.0;20051 B09216.1;20301 B09216.2;20497 B09216.3;20709 B09216.4;23709 B09216.5;2385\
    7 B09216.6;23977 B09216.7;24038 B09216.8;29716 B09216.9;29838 B09216.10;30014 B09216.11;30108 \
    B09216.12;33547 B09216.13;33703 B09216.14;34058 B09216.15;34240 B09216.16;29731 B09216.17;2984\
    4 B09216.18;30019 B09216.19;30116 B09216.20;33555 B09216.21;33711 B09216.22;34067 B09216.23;34\
    249 B09216.24;36153 B09216.25;36197 B09216.26;36266 B09216.27;36318 B09216.28;36408 B09216.29;\
    36446 B09216.30;36507 B09216.31;36579 B09216.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07815 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1608175) 33554432, degreeTerms% "07815 1;07\
    817 -1;24764 -1;24995 -1;25378 -1;25497 -1;27793 -1;27982 -1;29222 -1;29522 -1;29716 -1;29\
    838 -1;30014 -1;30108 -1;33547 -1;33703 -1;34058 -1;34240 -1;33092 -1;35073 -1;35273 -1;35\
    375 -1;35763 -1;35806 -1;36017 -1;36069 -1;36153 -1;36197 -1;36266 -1;36318 -1;36408 -1;36\
    446 -1;36507 -1;36579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07817 B09216.0;24764 B09216.34;24995 B09216.35;25378 B09216.36;25497 B09216.37;27793 B092\
      16.38;27982 B09216.39;29222 B09216.40;29522 B09216.41;29716 B09216.9;29838 B09216.10;300\
      14 B09216.11;30108 B09216.12;33547 B09216.13;33703 B09216.14;34058 B09216.15;34240 B0921\
      6.16;33092 B09216.42;35073 B09216.43;35273 B09216.44;35375 B09216.45;35763 B09216.71;358\
      06 B09216.47;36017 B09216.48;36069 B09216.49;36153 B09216.25;36197 B09216.26;36266 B0921\
      6.27;36318 B09216.28;36408 B09216.29;36446 B09216.30;36507 B09216.31;36579 B09216.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07815 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1261725) 16777216, degreeTerms% "07815 1;07\
    816 -1;24785 -1;25007 -1;25388 -1;25510 -1;27800 -1;27999 -1;29239 -1;29539 -1;29731 -1;29\
    844 -1;30019 -1;30116 -1;33555 -1;33711 -1;34067 -1;34249 -1;33092 -1;35073 -1;35273 -1;35\
    375 -1;35763 -1;35806 -1;36017 -1;36069 -1;36153 -1;36197 -1;36266 -1;36318 -1;36408 -1;36\
    446 -1;36507 -1;36579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07816 B09216.0;24785 B09216.64;25007 B09216.72;25388 B09216.60;25510 B09216.55;27800 B092\
      16.63;27999 B09216.56;29239 B09216.61;29539 B09216.57;29731 B09216.17;29844 B09216.18;30\
      019 B09216.19;30116 B09216.20;33555 B09216.21;33711 B09216.22;34067 B09216.23;34249 B092\
      16.24;33092 B09216.42;35073 B09216.43;35273 B09216.44;35375 B09216.45;35763 B09216.71;35\
      806 B09216.47;36017 B09216.48;36069 B09216.49;36153 B09216.25;36197 B09216.26;36266 B092\
      16.27;36318 B09216.28;36408 B09216.29;36446 B09216.30;36507 B09216.31;36579 B09216.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07822 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-316365) 33554432, degreeTerms% "07822 1;07827 \
    -1;17190 -1;17585 -1;19971 -1;20582 -1;20303 -1;20710 -1;23859 -1;24039 -1;25008 -2;25512 -2;2\
    8010 -2;29541 -2;29845 -2;30124 -2;33712 -2;34258 -2;35074 -1;35381 -1;35818 -1;36087 -1;3620\
    9 -1;36336 -1;36447 -1;36580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07827 B09216.0;17190 B09216.50;17585 B09216.51;19971 B09216.52;20582 B09216.53;20303 B092\
      16.2;20710 B09216.4;23859 B09216.6;24039 B09216.8;25008 B09216.78;25512 B09216.37;28010 \
      B09216.39;29541 B09216.41;29845 B09216.79;30124 B09216.12;33712 B09216.14;34258 B09216.1\
      6;25008 B09216.72;25512 B09216.55;28010 B09216.56;29541 B09216.57;29845 B09216.73;30124 \
      B09216.20;33712 B09216.22;34258 B09216.24;35074 B09216.43;35381 B09216.45;35818 B09216.4\
      7;36087 B09216.49;36209 B09216.26;36336 B09216.28;36447 B09216.30;36580 B09216.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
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

end EN.Certificate.ReplayDegreeRows.Rows09264
end
end

/- ENReplay.Batches.Degree.B0145 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09280


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07822 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1296843) 33554432, degreeTerms% "07822 1;07826 -\
    1;17321 -1;17585 -1;20414 -1;20582 -1;20463 -1;20710 -1;23956 -1;24039 -1;25372 -2;25512 -2;29\
    241 -2;29541 -2;30008 -2;30124 -2;34076 -2;34258 -2;35279 -1;35381 -1;36022 -1;36087 -1;36271 \
    -1;36336 -1;36508 -1;36580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07826 B09216.0;17321 B09216.58;17585 B09216.51;20414 B09216.65;20582 B09216.53;20463 B09216.3;\
    20710 B09216.4;23956 B09216.66;24039 B09216.8;25372 B09216.67;25512 B09216.37;29241 B09216.40;\
    29541 B09216.41;30008 B09216.75;30124 B09216.12;34076 B09216.15;34258 B09216.16;25372 B09216.6\
    8;25512 B09216.55;29241 B09216.61;29541 B09216.57;30008 B09216.74;30124 B09216.20;34076 B09216\
    .23;34258 B09216.24;35279 B09216.44;35381 B09216.45;36022 B09216.48;36087 B09216.49;36271 B092\
    16.27;36336 B09216.28;36508 B09216.31;36580 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07822 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-308189) 33554432, degreeTerms% "07822 1;07825 -\
    1;18993 -1;19971 -1;20414 -1;20582 -1;23712 -1;23859 -1;23956 -1;24039 -1;27788 -2;28010 -2;29\
    241 -2;29541 -2;33556 -2;33712 -2;34076 -2;34258 -2;35766 -1;35818 -1;36022 -1;36087 -1;36409 \
    -1;36447 -1;36508 -1;36580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07825 B09216.0;18993 B09216.62;19971 B09216.52;20414 B09216.65;20582 B09216.53;23712 B09216.5;\
    23859 B09216.6;23956 B09216.66;24039 B09216.8;27788 B09216.69;28010 B09216.39;29241 B09216.40;\
    29541 B09216.41;33556 B09216.13;33712 B09216.14;34076 B09216.15;34258 B09216.16;27788 B09216.7\
    0;28010 B09216.56;29241 B09216.61;29541 B09216.57;33556 B09216.21;33712 B09216.22;34076 B09216\
    .23;34258 B09216.24;35766 B09216.71;35818 B09216.47;36022 B09216.48;36087 B09216.49;36409 B092\
    16.29;36447 B09216.30;36508 B09216.31;36580 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07822 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-431363) 16777216, degreeTerms% "07822 1;07824 -\
    1;20053 -1;20303 -1;20463 -1;20710 -1;23712 -1;23859 -1;23956 -1;24039 -1;29739 -2;29845 -2;30\
    008 -2;30124 -2;33556 -2;33712 -2;34076 -2;34258 -2;36154 -1;36209 -1;36271 -1;36336 -1;36409 \
    -1;36447 -1;36508 -1;36580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07824 B09216.0;20053 B09216.1;20303 B09216.2;20463 B09216.3;20710 B09216.4;23712 B09216.5;2385\
    9 B09216.6;23956 B09216.66;24039 B09216.8;29739 B09216.9;29845 B09216.79;30008 B09216.75;3012\
    4 B09216.12;33556 B09216.13;33712 B09216.14;34076 B09216.15;34258 B09216.16;29739 B09216.17;29\
    845 B09216.73;30008 B09216.74;30124 B09216.20;33556 B09216.21;33712 B09216.22;34076 B09216.23;\
    34258 B09216.24;36154 B09216.25;36209 B09216.26;36271 B09216.27;36336 B09216.28;36409 B09216.2\
    9;36447 B09216.30;36508 B09216.31;36580 B09216.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07822 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (836219) 67108864, degreeTerms% "07822 1;0782\
    3 -1;24791 -1;25008 -1;25372 -1;25512 -1;27788 -1;28010 -1;29241 -1;29541 -1;29739 -1;2984\
    5 -1;30008 -1;30124 -1;33556 -1;33712 -1;34076 -1;34258 -1;33116 -1;35074 -1;35279 -1;3538\
    1 -1;35766 -1;35818 -1;36022 -1;36087 -1;36154 -1;36209 -1;36271 -1;36336 -1;36409 -1;3644\
    7 -1;36508 -1;36580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07823 B09216.33;24791 B09216.34;25008 B09216.78;25372 B09216.67;25512 B09216.37;27788 B09216.6\
    9;28010 B09216.39;29241 B09216.40;29541 B09216.41;29739 B09216.9;29845 B09216.79;30008 B09216.\
    75;30124 B09216.12;33556 B09216.13;33712 B09216.14;34076 B09216.15;34258 B09216.16;33116 B0921\
    6.42;35074 B09216.43;35279 B09216.44;35381 B09216.45;35766 B09216.71;35818 B09216.47;36022 B09\
    216.48;36087 B09216.49;36154 B09216.25;36209 B09216.26;36271 B09216.27;36336 B09216.28;36409 B\
    09216.29;36447 B09216.30;36508 B09216.31;36580 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (836219) 67108864, degreeTerms% "07822 1;0782\
    3 -1;24791 -1;25008 -1;25372 -1;25512 -1;27788 -1;28010 -1;29241 -1;29541 -1;29739 -1;2984\
    5 -1;30008 -1;30124 -1;33556 -1;33712 -1;34076 -1;34258 -1;33116 -1;35074 -1;35279 -1;3538\
    1 -1;35766 -1;35818 -1;36022 -1;36087 -1;36154 -1;36209 -1;36271 -1;36336 -1;36409 -1;3644\
    7 -1;36508 -1;36580 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07828 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1276235) 33554432, degreeTerms% "07828 1;07834 -\
    1;17191 -1;17586 -1;19973 -1;20584 -1;20304 -1;20712 -1;23860 -1;24041 -1;25009 -1;25513 -1;28\
    013 -1;29543 -1;29846 -1;30125 -1;33713 -1;34259 -1;25010 -1;25514 -1;28014 -1;29544 -1;29847 \
    -1;30126 -1;33714 -1;34260 -1;35075 -1;35382 -1;35819 -1;36088 -1;36210 -1;36337 -1;36448 -1;3\
    6581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07834 B09216.0;17191 B09216.50;17586 B09216.51;19973 B09216.52;20584 B09216.53;20304 B092\
      16.2;20712 B09216.4;23860 B09216.6;24041 B09216.8;25009 B09216.78;25513 B09216.37;28013 \
      B09216.39;29543 B09216.41;29846 B09216.10;30125 B09216.12;33713 B09216.14;34259 B09216.1\
      6;25010 B09216.72;25514 B09216.55;28014 B09216.56;29544 B09216.57;29847 B09216.73;30126 \
      B09216.20;33714 B09216.22;34260 B09216.24;35075 B09216.43;35382 B09216.45;35819 B09216.4\
      7;36088 B09216.49;36210 B09216.26;36337 B09216.28;36448 B09216.30;36581 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07828 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (2298541) 67108864, degreeTerms% "07828 1;07833 -\
    1;17322 -1;17586 -1;20416 -1;20584 -1;20465 -1;20712 -1;23958 -1;24041 -1;25363 -1;25513 -1;29\
    243 -1;29543 -1;30000 -1;30125 -1;34077 -1;34259 -1;25374 -1;25514 -1;29244 -1;29544 -1;30009 \
    -1;30126 -1;34078 -1;34260 -1;35280 -1;35382 -1;36023 -1;36088 -1;36272 -1;36337 -1;36509 -1;3\
    6581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07833 B09216.0;17322 B09216.58;17586 B09216.51;20416 B09216.65;20584 B09216.53;20465 B09216.3;\
    20712 B09216.4;23958 B09216.66;24041 B09216.8;25363 B09216.67;25513 B09216.37;29243 B09216.40;\
    29543 B09216.41;30000 B09216.75;30125 B09216.12;34077 B09216.15;34259 B09216.16;25374 B09216.6\
    8;25514 B09216.55;29244 B09216.61;29544 B09216.57;30009 B09216.74;30126 B09216.20;34078 B09216\
    .23;34260 B09216.24;35280 B09216.44;35382 B09216.45;36023 B09216.48;36088 B09216.49;36272 B092\
    16.27;36337 B09216.28;36509 B09216.31;36581 B09216.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07828 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (597425) 16777216, degreeTerms% "07828 1;0783\
    2 -1;18998 -1;19973 -1;20416 -1;20584 -1;23713 -1;23860 -1;23958 -1;24041 -1;27794 -1;2801\
    3 -1;29243 -1;29543 -1;33557 -1;33713 -1;34077 -1;34259 -1;27796 -1;28014 -1;29244 -1;2954\
    4 -1;33558 -1;33714 -1;34078 -1;34260 -1;35769 -1;35819 -1;36023 -1;36088 -1;36410 -1;3644\
    8 -1;36509 -1;36581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07832 B09216.0;18998 B09216.62;19973 B09216.52;20416 B09216.65;20584 B09216.53;23713 B09216.5;\
    23860 B09216.6;23958 B09216.66;24041 B09216.8;27794 B09216.69;28013 B09216.39;29243 B09216.40;\
    29543 B09216.41;33557 B09216.13;33713 B09216.14;34077 B09216.15;34259 B09216.16;27796 B09216.7\
    0;28014 B09216.56;29244 B09216.61;29544 B09216.57;33558 B09216.21;33714 B09216.22;34078 B09216\
    .23;34260 B09216.24;35769 B09216.71;35819 B09216.47;36023 B09216.48;36088 B09216.49;36410 B092\
    16.29;36448 B09216.30;36509 B09216.31;36581 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07828 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-429629) 16777216, degreeTerms% "07828 1;07831 -\
    1;20054 -1;20304 -1;20465 -1;20712 -1;23713 -1;23860 -1;23958 -1;24041 -1;29734 -1;29846 -1;30\
    000 -1;30125 -1;33557 -1;33713 -1;34077 -1;34259 -1;29740 -1;29847 -1;30009 -1;30126 -1;33558 \
    -1;33714 -1;34078 -1;34260 -1;36155 -1;36210 -1;36272 -1;36337 -1;36410 -1;36448 -1;36509 -1;3\
    6581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07831 B09216.0;20054 B09216.1;20304 B09216.2;20465 B09216.3;20712 B09216.4;23713 B09216.5;2386\
    0 B09216.6;23958 B09216.66;24041 B09216.8;29734 B09216.9;29846 B09216.10;30000 B09216.75;3012\
    5 B09216.12;33557 B09216.13;33713 B09216.14;34077 B09216.15;34259 B09216.16;29740 B09216.17;29\
    847 B09216.73;30009 B09216.74;30126 B09216.20;33558 B09216.21;33714 B09216.22;34078 B09216.23;\
    34260 B09216.24;36155 B09216.25;36210 B09216.26;36272 B09216.27;36337 B09216.28;36410 B09216.2\
    9;36448 B09216.30;36509 B09216.31;36581 B09216.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07828 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1724197) 67108864, degreeTerms% "07828 1;07830 -\
    1;24787 -1;25009 -1;25363 -1;25513 -1;27794 -1;28013 -1;29243 -1;29543 -1;29734 -1;29846 -1;30\
    000 -1;30125 -1;33557 -1;33713 -1;34077 -1;34259 -1;33101 -1;35075 -1;35280 -1;35382 -1;35769 \
    -1;35819 -1;36023 -1;36088 -1;36155 -1;36210 -1;36272 -1;36337 -1;36410 -1;36448 -1;36509 -1;3\
    6581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07830 B09216.0;24787 B09216.34;25009 B09216.78;25363 B09216.67;25513 B09216.37;27794 B092\
      16.69;28013 B09216.39;29243 B09216.40;29543 B09216.41;29734 B09216.9;29846 B09216.10;300\
      00 B09216.75;30125 B09216.12;33557 B09216.13;33713 B09216.14;34077 B09216.15;34259 B0921\
      6.16;33101 B09216.42;35075 B09216.43;35280 B09216.44;35382 B09216.45;35769 B09216.71;358\
      19 B09216.47;36023 B09216.48;36088 B09216.49;36155 B09216.25;36210 B09216.26;36272 B0921\
      6.27;36337 B09216.28;36410 B09216.29;36448 B09216.30;36509 B09216.31;36581 B09216.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07828 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (66329) 4194304, degreeTerms% "07828 1;0782\
    9 -1;24792 -1;25010 -1;25374 -1;25514 -1;27796 -1;28014 -1;29244 -1;29544 -1;29740 -1;2984\
    7 -1;30009 -1;30126 -1;33558 -1;33714 -1;34078 -1;34260 -1;33101 -1;35075 -1;35280 -1;3538\
    2 -1;35769 -1;35819 -1;36023 -1;36088 -1;36155 -1;36210 -1;36272 -1;36337 -1;36410 -1;3644\
    8 -1;36509 -1;36581 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07829 B09216.0;24792 B09216.64;25010 B09216.72;25374 B09216.68;25514 B09216.55;27796 B092\
      16.70;28014 B09216.56;29244 B09216.61;29544 B09216.57;29740 B09216.17;29847 B09216.73;30\
      009 B09216.74;30126 B09216.20;33558 B09216.21;33714 B09216.22;34078 B09216.23;34260 B092\
      16.24;33101 B09216.42;35075 B09216.43;35280 B09216.44;35382 B09216.45;35769 B09216.71;35\
      819 B09216.47;36023 B09216.48;36088 B09216.49;36155 B09216.25;36210 B09216.26;36272 B092\
      16.27;36337 B09216.28;36410 B09216.29;36448 B09216.30;36509 B09216.31;36581 B09216.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07835 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (78737) 33554432, degreeTerms% "07835 1;0784\
    0 -1;17192 -1;17587 -1;19972 -1;20586 -1;20305 -1;20713 -1;23861 -1;24043 -1;25011 -2;2551\
    5 -2;28012 -2;29546 -2;29850 -2;30129 -2;33718 -2;34264 -2;35077 -1;35384 -1;35820 -1;3608\
    9 -1;36211 -1;36338 -1;36449 -1;36582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07840 B09216.0;17192 B09216.50;17587 B09216.51;19972 B09216.52;20586 B09216.53;20305 B092\
      16.2;20713 B09216.4;23861 B09216.6;24043 B09216.8;25011 B09216.78;25515 B09216.37;28012 \
      B09216.39;29546 B09216.41;29850 B09216.79;30129 B09216.12;33718 B09216.14;34264 B09216.1\
      6;25011 B09216.72;25515 B09216.55;28012 B09216.56;29546 B09216.57;29850 B09216.73;30129 \
      B09216.20;33718 B09216.22;34264 B09216.24;35077 B09216.43;35384 B09216.45;35820 B09216.4\
      7;36089 B09216.49;36211 B09216.26;36338 B09216.28;36449 B09216.30;36582 B09216.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07835 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1903773) 67108864, degreeTerms% "07835 1;0\
    7839 -1;17327 -1;17587 -1;20420 -1;20586 -1;20469 -1;20713 -1;23962 -1;24043 -1;25379 -2;2\
    5515 -2;29246 -2;29546 -2;30013 -2;30129 -2;34082 -2;34264 -2;35282 -1;35384 -1;36026 -1;3\
    6089 -1;36275 -1;36338 -1;36510 -1;36582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07839 B09216.0;17327 B09216.58;17587 B09216.51;20420 B09216.65;20586 B09216.53;20469 B09216.3;\
    20713 B09216.4;23962 B09216.66;24043 B09216.8;25379 B09216.67;25515 B09216.37;29246 B09216.40;\
    29546 B09216.41;30013 B09216.75;30129 B09216.12;34082 B09216.15;34264 B09216.16;25379 B09216.6\
    8;25515 B09216.55;29246 B09216.61;29546 B09216.57;30013 B09216.74;30129 B09216.20;34082 B09216\
    .23;34264 B09216.24;35282 B09216.44;35384 B09216.45;36026 B09216.48;36089 B09216.49;36275 B092\
    16.27;36338 B09216.28;36510 B09216.31;36582 B09216.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07835 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1020061) 67108864, degreeTerms% "07835 1;07838 \
    -1;18994 -1;19972 -1;20420 -1;20586 -1;23714 -1;23861 -1;23962 -1;24043 -1;27790 -2;28012 -2;2\
    9246 -2;29546 -2;33562 -2;33718 -2;34082 -2;34264 -2;35762 -1;35820 -1;36026 -1;36089 -1;3641\
    1 -1;36449 -1;36510 -1;36582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07838 B09216.0;18994 B09216.62;19972 B09216.52;20420 B09216.65;20586 B09216.53;23714 B09216.5;\
    23861 B09216.6;23962 B09216.66;24043 B09216.8;27790 B09216.69;28012 B09216.39;29246 B09216.40;\
    29546 B09216.41;33562 B09216.13;33718 B09216.14;34082 B09216.15;34264 B09216.16;27790 B09216.7\
    0;28012 B09216.56;29246 B09216.61;29546 B09216.57;33562 B09216.21;33718 B09216.22;34082 B09216\
    .23;34264 B09216.24;35762 B09216.71;35820 B09216.47;36026 B09216.48;36089 B09216.49;36411 B092\
    16.29;36449 B09216.30;36510 B09216.31;36582 B09216.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07835 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-405705) 33554432, degreeTerms% "07835 1;07837 \
    -1;20055 -1;20305 -1;20469 -1;20713 -1;23714 -1;23861 -1;23962 -1;24043 -1;29742 -2;29850 -2;3\
    0013 -2;30129 -2;33562 -2;33718 -2;34082 -2;34264 -2;36158 -1;36211 -1;36275 -1;36338 -1;3641\
    1 -1;36449 -1;36510 -1;36582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07837 B09216.0;20055 B09216.1;20305 B09216.2;20469 B09216.3;20713 B09216.4;23714 B09216.5;2386\
    1 B09216.6;23962 B09216.66;24043 B09216.8;29742 B09216.9;29850 B09216.79;30013 B09216.75;3012\
    9 B09216.12;33562 B09216.13;33718 B09216.14;34082 B09216.15;34264 B09216.16;29742 B09216.17;29\
    850 B09216.73;30013 B09216.74;30129 B09216.20;33562 B09216.21;33718 B09216.22;34082 B09216.23;\
    34264 B09216.24;36158 B09216.25;36211 B09216.26;36275 B09216.27;36338 B09216.28;36411 B09216.2\
    9;36449 B09216.30;36510 B09216.31;36582 B09216.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07835 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-120585) 16777216, degreeTerms% "07835 1;07\
    836 -1;24794 -1;25011 -1;25379 -1;25515 -1;27790 -1;28012 -1;29246 -1;29546 -1;29742 -1;29\
    850 -1;30013 -1;30129 -1;33562 -1;33718 -1;34082 -1;34264 -1;33114 -1;35077 -1;35282 -1;35\
    384 -1;35762 -1;35820 -1;36026 -1;36089 -1;36158 -1;36211 -1;36275 -1;36338 -1;36411 -1;36\
    449 -1;36510 -1;36582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07836 B09216.33;24794 B09216.34;25011 B09216.78;25379 B09216.67;25515 B09216.37;27790 B09216.6\
    9;28012 B09216.39;29246 B09216.40;29546 B09216.41;29742 B09216.9;29850 B09216.79;30013 B09216.\
    75;30129 B09216.12;33562 B09216.13;33718 B09216.14;34082 B09216.15;34264 B09216.16;33114 B0921\
    6.42;35077 B09216.43;35282 B09216.44;35384 B09216.45;35762 B09216.71;35820 B09216.47;36026 B09\
    216.48;36089 B09216.49;36158 B09216.25;36211 B09216.26;36275 B09216.27;36338 B09216.28;36411 B\
    09216.29;36449 B09216.30;36510 B09216.31;36582 B09216.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09296


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07835 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-120585) 16777216, degreeTerms% "07835 1;07836 -\
    1;24794 -1;25011 -1;25379 -1;25515 -1;27790 -1;28012 -1;29246 -1;29546 -1;29742 -1;29850 -1;30\
    013 -1;30129 -1;33562 -1;33718 -1;34082 -1;34264 -1;33114 -1;35077 -1;35282 -1;35384 -1;35762 \
    -1;35820 -1;36026 -1;36089 -1;36158 -1;36211 -1;36275 -1;36338 -1;36411 -1;36449 -1;36510 -1;3\
    6582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07836 B09216.33;24794 B09216.34;25011 B09216.78;25379 B09216.67;25515 B09216.37;27790 B09216.6\
    9;28012 B09216.39;29246 B09216.40;29546 B09216.41;29742 B09216.9;29850 B09216.79;30013 B09216.\
    75;30129 B09216.12;33562 B09216.13;33718 B09216.14;34082 B09216.15;34264 B09216.16;33114 B0921\
    6.42;35077 B09216.43;35282 B09216.44;35384 B09216.45;35762 B09216.71;35820 B09216.47;36026 B09\
    216.48;36089 B09216.49;36158 B09216.25;36211 B09216.26;36275 B09216.27;36338 B09216.28;36411 B\
    09216.29;36449 B09216.30;36510 B09216.31;36582 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07841 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (576829) 16777216, degreeTerms% "07841 1;0784\
    7 -1;17193 -1;17588 -1;19977 -1;20591 -1;20307 -1;20715 -1;23863 -1;24045 -1;25008 -1;2551\
    7 -1;28025 -1;29554 -1;29845 -1;30130 -1;33719 -1;34265 -1;25013 -1;25522 -1;28028 -1;2955\
    9 -1;29851 -1;30135 -1;33725 -1;34271 -1;35078 -1;35385 -1;35821 -1;36090 -1;36212 -1;3633\
    9 -1;36450 -1;36583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07847 B09216.0;17193 B09216.50;17588 B09216.51;19977 B09216.52;20591 B09216.53;20307 B092\
      16.2;20715 B09216.4;23863 B09216.6;24045 B09216.8;25008 B09216.35;25517 B09216.37;28025 \
      B09216.39;29554 B09216.41;29845 B09216.10;30130 B09216.12;33719 B09216.14;34265 B09216.1\
      6;25013 B09216.72;25522 B09216.55;28028 B09216.56;29559 B09216.57;29851 B09216.18;30135 \
      B09216.20;33725 B09216.22;34271 B09216.24;35078 B09216.43;35385 B09216.45;35821 B09216.4\
      7;36090 B09216.49;36212 B09216.26;36339 B09216.28;36450 B09216.30;36583 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07841 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1451) 33554432, degreeTerms% "07841 1;07846 \
    -1;17328 -1;17588 -1;20428 -1;20591 -1;20478 -1;20715 -1;23972 -1;24045 -1;25362 -1;25517 \
    -1;29254 -1;29554 -1;29999 -1;30130 -1;34083 -1;34265 -1;25386 -1;25522 -1;29259 -1;29559 \
    -1;30015 -1;30135 -1;34089 -1;34271 -1;35283 -1;35385 -1;36027 -1;36090 -1;36276 -1;36339 \
    -1;36511 -1;36583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07846 B09216.0;17328 B09216.58;17588 B09216.51;20428 B09216.65;20591 B09216.53;20478 B09216.3;\
    20715 B09216.4;23972 B09216.66;24045 B09216.8;25362 B09216.67;25517 B09216.37;29254 B09216.40;\
    29554 B09216.41;29999 B09216.75;30130 B09216.12;34083 B09216.15;34265 B09216.16;25386 B09216.6\
    8;25522 B09216.55;29259 B09216.61;29559 B09216.57;30015 B09216.74;30135 B09216.20;34089 B09216\
    .23;34271 B09216.24;35283 B09216.44;35385 B09216.45;36027 B09216.48;36090 B09216.49;36276 B092\
    16.27;36339 B09216.28;36511 B09216.31;36583 B09216.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07841 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (2047567) 67108864, degreeTerms% "07841 1;07845 -\
    1;19015 -1;19977 -1;20428 -1;20591 -1;23717 -1;23863 -1;23972 -1;24045 -1;27809 -1;28025 -1;29\
    254 -1;29554 -1;33563 -1;33719 -1;34083 -1;34265 -1;27811 -1;28028 -1;29259 -1;29559 -1;33569 \
    -1;33725 -1;34089 -1;34271 -1;35771 -1;35821 -1;36027 -1;36090 -1;36412 -1;36450 -1;36511 -1;3\
    6583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07845 B09216.0;19015 B09216.62;19977 B09216.52;20428 B09216.65;20591 B09216.53;23717 B09216.5;\
    23863 B09216.6;23972 B09216.66;24045 B09216.8;27809 B09216.38;28025 B09216.39;29254 B09216.40;\
    29554 B09216.41;33563 B09216.13;33719 B09216.14;34083 B09216.15;34265 B09216.16;27811 B09216.6\
    3;28028 B09216.56;29259 B09216.61;29559 B09216.57;33569 B09216.21;33725 B09216.22;34089 B09216\
    .23;34271 B09216.24;35771 B09216.71;35821 B09216.47;36027 B09216.48;36090 B09216.49;36412 B092\
    16.29;36450 B09216.30;36511 B09216.31;36583 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07841 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-126525) 8388608, degreeTerms% "07841 1;0784\
    4 -1;20057 -1;20307 -1;20478 -1;20715 -1;23717 -1;23863 -1;23972 -1;24045 -1;29733 -1;2984\
    5 -1;29999 -1;30130 -1;33563 -1;33719 -1;34083 -1;34265 -1;29744 -1;29851 -1;30015 -1;3013\
    5 -1;33569 -1;33725 -1;34089 -1;34271 -1;36159 -1;36212 -1;36276 -1;36339 -1;36412 -1;3645\
    0 -1;36511 -1;36583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07844 B09216.0;20057 B09216.1;20307 B09216.2;20478 B09216.3;20715 B09216.4;23717 B09216.5;2386\
    3 B09216.6;23972 B09216.66;24045 B09216.8;29733 B09216.9;29845 B09216.10;29999 B09216.75;3013\
    0 B09216.12;33563 B09216.13;33719 B09216.14;34083 B09216.15;34265 B09216.16;29744 B09216.17;29\
    851 B09216.18;30015 B09216.74;30135 B09216.20;33569 B09216.21;33725 B09216.22;34089 B09216.23;\
    34271 B09216.24;36159 B09216.25;36212 B09216.26;36276 B09216.27;36339 B09216.28;36412 B09216.2\
    9;36450 B09216.30;36511 B09216.31;36583 B09216.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07841 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2263813) 33554432, degreeTerms% "07841 1;07843 -\
    1;24786 -1;25008 -1;25362 -1;25517 -1;27809 -1;28025 -1;29254 -1;29554 -1;29733 -1;29845 -1;29\
    999 -1;30130 -1;33563 -1;33719 -1;34083 -1;34265 -1;33095 -1;35078 -1;35283 -1;35385 -1;35771 \
    -1;35821 -1;36027 -1;36090 -1;36159 -1;36212 -1;36276 -1;36339 -1;36412 -1;36450 -1;36511 -1;3\
    6583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07843 B09216.0;24786 B09216.34;25008 B09216.35;25362 B09216.67;25517 B09216.37;27809 B092\
      16.38;28025 B09216.39;29254 B09216.40;29554 B09216.41;29733 B09216.9;29845 B09216.10;299\
      99 B09216.75;30130 B09216.12;33563 B09216.13;33719 B09216.14;34083 B09216.15;34265 B0921\
      6.16;33095 B09216.42;35078 B09216.43;35283 B09216.44;35385 B09216.45;35771 B09216.71;358\
      21 B09216.47;36027 B09216.48;36090 B09216.49;36159 B09216.25;36212 B09216.26;36276 B0921\
      6.27;36339 B09216.28;36412 B09216.29;36450 B09216.30;36511 B09216.31;36583 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07841 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-254969) 16777216, degreeTerms% "07841 1;07842 -\
    1;24795 -1;25013 -1;25386 -1;25522 -1;27811 -1;28028 -1;29259 -1;29559 -1;29744 -1;29851 -1;30\
    015 -1;30135 -1;33569 -1;33725 -1;34089 -1;34271 -1;33095 -1;35078 -1;35283 -1;35385 -1;35771 \
    -1;35821 -1;36027 -1;36090 -1;36159 -1;36212 -1;36276 -1;36339 -1;36412 -1;36450 -1;36511 -1;3\
    6583 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07842 B09216.0;24795 B09216.64;25013 B09216.72;25386 B09216.68;25522 B09216.55;27811 B092\
      16.63;28028 B09216.56;29259 B09216.61;29559 B09216.57;29744 B09216.17;29851 B09216.18;30\
      015 B09216.74;30135 B09216.20;33569 B09216.21;33725 B09216.22;34089 B09216.23;34271 B092\
      16.24;33095 B09216.42;35078 B09216.43;35283 B09216.44;35385 B09216.45;35771 B09216.71;35\
      821 B09216.47;36027 B09216.48;36090 B09216.49;36159 B09216.25;36212 B09216.26;36276 B092\
      16.27;36339 B09216.28;36412 B09216.29;36450 B09216.30;36511 B09216.31;36583 B09216.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07848 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5228715) 67108864, degreeTerms% "07848 1;07853 \
    -1;17194 -1;17589 -1;19978 -1;20592 -1;20308 -1;20716 -1;23864 -1;24046 -1;25010 -2;25519 -2;2\
    8026 -2;29555 -2;29847 -2;30131 -2;33720 -2;34266 -2;35079 -1;35386 -1;35822 -1;36091 -1;3621\
    3 -1;36340 -1;36451 -1;36584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07853 B09216.0;17194 B09216.50;17589 B09216.51;19978 B09216.52;20592 B09216.53;20308 B092\
      16.2;20716 B09216.4;23864 B09216.6;24046 B09216.8;25010 B09216.35;25519 B09216.37;28026 \
      B09216.39;29555 B09216.41;29847 B09216.10;30131 B09216.12;33720 B09216.14;34266 B09216.1\
      6;25010 B09216.54;25519 B09216.55;28026 B09216.56;29555 B09216.57;29847 B09216.18;30131 \
      B09216.20;33720 B09216.22;34266 B09216.24;35079 B09216.43;35386 B09216.45;35822 B09216.4\
      7;36091 B09216.49;36213 B09216.26;36340 B09216.28;36451 B09216.30;36584 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07848 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-350271) 8388608, degreeTerms% "07848 1;0785\
    2 -1;17329 -1;17589 -1;20429 -1;20592 -1;20479 -1;20716 -1;23973 -1;24046 -1;25365 -2;2551\
    9 -2;29255 -2;29555 -2;30001 -2;30131 -2;34084 -2;34266 -2;35284 -1;35386 -1;36028 -1;3609\
    1 -1;36277 -1;36340 -1;36512 -1;36584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07852 B09216.0;17329 B09216.58;17589 B09216.51;20429 B09216.65;20592 B09216.53;20479 B09216.3;\
    20716 B09216.4;23973 B09216.66;24046 B09216.8;25365 B09216.67;25519 B09216.37;29255 B09216.40;\
    29555 B09216.41;30001 B09216.75;30131 B09216.12;34084 B09216.15;34266 B09216.16;25365 B09216.6\
    8;25519 B09216.55;29255 B09216.61;29555 B09216.57;30001 B09216.74;30131 B09216.20;34084 B09216\
    .23;34266 B09216.24;35284 B09216.44;35386 B09216.45;36028 B09216.48;36091 B09216.49;36277 B092\
    16.27;36340 B09216.28;36512 B09216.31;36584 B09216.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07848 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1062237) 33554432, degreeTerms% "07848 1;07851 -\
    1;19016 -1;19978 -1;20429 -1;20592 -1;23718 -1;23864 -1;23973 -1;24046 -1;27810 -2;28026 -2;29\
    255 -2;29555 -2;33564 -2;33720 -2;34084 -2;34266 -2;35772 -1;35822 -1;36028 -1;36091 -1;36413 \
    -1;36451 -1;36512 -1;36584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07851 B09216.0;19016 B09216.62;19978 B09216.52;20429 B09216.65;20592 B09216.53;23718 B09216.5;\
    23864 B09216.6;23973 B09216.66;24046 B09216.8;27810 B09216.38;28026 B09216.39;29255 B09216.40;\
    29555 B09216.41;33564 B09216.13;33720 B09216.14;34084 B09216.15;34266 B09216.16;27810 B09216.6\
    3;28026 B09216.56;29255 B09216.61;29555 B09216.57;33564 B09216.21;33720 B09216.22;34084 B09216\
    .23;34266 B09216.24;35772 B09216.46;35822 B09216.47;36028 B09216.48;36091 B09216.49;36413 B092\
    16.29;36451 B09216.30;36512 B09216.31;36584 B09216.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07848 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (738981) 16777216, degreeTerms% "07848 1;07850 -\
    1;20058 -1;20308 -1;20479 -1;20716 -1;23718 -1;23864 -1;23973 -1;24046 -1;29735 -2;29847 -2;30\
    001 -2;30131 -2;33564 -2;33720 -2;34084 -2;34266 -2;36160 -1;36213 -1;36277 -1;36340 -1;36413 \
    -1;36451 -1;36512 -1;36584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07850 B09216.0;20058 B09216.1;20308 B09216.2;20479 B09216.3;20716 B09216.4;23718 B09216.5;2386\
    4 B09216.6;23973 B09216.66;24046 B09216.8;29735 B09216.9;29847 B09216.10;30001 B09216.75;3013\
    1 B09216.12;33564 B09216.13;33720 B09216.14;34084 B09216.15;34266 B09216.16;29735 B09216.17;29\
    847 B09216.18;30001 B09216.74;30131 B09216.20;33564 B09216.21;33720 B09216.22;34084 B09216.23;\
    34266 B09216.24;36160 B09216.25;36213 B09216.26;36277 B09216.27;36340 B09216.28;36413 B09216.2\
    9;36451 B09216.30;36512 B09216.31;36584 B09216.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07848 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2760221) 33554432, degreeTerms% "07848 1;0\
    7849 -1;24788 -1;25010 -1;25365 -1;25519 -1;27810 -1;28026 -1;29255 -1;29555 -1;29735 -1;2\
    9847 -1;30001 -1;30131 -1;33564 -1;33720 -1;34084 -1;34266 -1;33097 -1;35079 -1;35284 -1;3\
    5386 -1;35772 -1;35822 -1;36028 -1;36091 -1;36160 -1;36213 -1;36277 -1;36340 -1;36413 -1;3\
    6451 -1;36512 -1;36584 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07849 B09216.33;24788 B09216.34;25010 B09216.35;25365 B09216.67;25519 B09216.37;27810 B09216.3\
    8;28026 B09216.39;29255 B09216.40;29555 B09216.41;29735 B09216.9;29847 B09216.10;30001 B09216.\
    75;30131 B09216.12;33564 B09216.13;33720 B09216.14;34084 B09216.15;34266 B09216.16;33097 B0921\
    6.42;35079 B09216.43;35284 B09216.44;35386 B09216.45;35772 B09216.46;35822 B09216.47;36028 B09\
    216.48;36091 B09216.49;36160 B09216.25;36213 B09216.26;36277 B09216.27;36340 B09216.28;36413 B\
    09216.29;36451 B09216.30;36512 B09216.31;36584 B09216.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2760221) 33554432, degreeTerms% "07848 1;0\
    7849 -1;24788 -1;25010 -1;25365 -1;25519 -1;27810 -1;28026 -1;29255 -1;29555 -1;29735 -1;2\
    9847 -1;30001 -1;30131 -1;33564 -1;33720 -1;34084 -1;34266 -1;33097 -1;35079 -1;35284 -1;3\
    5386 -1;35772 -1;35822 -1;36028 -1;36091 -1;36160 -1;36213 -1;36277 -1;36340 -1;36413 -1;3\
    6451 -1;36512 -1;36584 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07854 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2613031) 67108864, degreeTerms% "07854 1;0\
    7860 -1;17195 -1;17590 -1;19976 -1;20594 -1;20309 -1;20717 -1;23865 -1;24048 -1;25012 -1;2\
    5520 -1;28022 -1;29557 -1;29849 -1;30134 -1;33724 -1;34270 -1;25014 -1;25523 -1;28023 -1;2\
    9561 -1;29853 -1;30138 -1;33729 -1;34275 -1;35082 -1;35389 -1;35823 -1;36092 -1;36214 -1;3\
    6341 -1;36452 -1;36585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07860 B09216.0;17195 B09216.50;17590 B09216.51;19976 B09216.52;20594 B09216.53;20309 B092\
      16.2;20717 B09216.4;23865 B09216.6;24048 B09216.8;25012 B09216.35;25520 B09216.37;28022 \
      B09216.39;29557 B09216.41;29849 B09216.10;30134 B09216.12;33724 B09216.14;34270 B09216.1\
      6;25014 B09216.72;25523 B09216.55;28023 B09216.56;29561 B09216.57;29853 B09216.18;30138 \
      B09216.20;33729 B09216.22;34275 B09216.24;35082 B09216.43;35389 B09216.45;35823 B09216.4\
      7;36092 B09216.49;36214 B09216.26;36341 B09216.28;36452 B09216.30;36585 B09216.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07854 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-136251) 33554432, degreeTerms% "07854 1;07\
    859 -1;17335 -1;17590 -1;20432 -1;20594 -1;20484 -1;20717 -1;23976 -1;24048 -1;25371 -1;25\
    520 -1;29257 -1;29557 -1;30006 -1;30134 -1;34088 -1;34270 -1;25389 -1;25523 -1;29261 -1;29\
    561 -1;30018 -1;30138 -1;34093 -1;34275 -1;35287 -1;35389 -1;36031 -1;36092 -1;36280 -1;36\
    341 -1;36513 -1;36585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07859 B09216.0;17335 B09216.58;17590 B09216.51;20432 B09216.65;20594 B09216.53;20484 B09216.3;\
    20717 B09216.4;23976 B09216.66;24048 B09216.8;25371 B09216.67;25520 B09216.37;29257 B09216.40;\
    29557 B09216.41;30006 B09216.75;30134 B09216.12;34088 B09216.15;34270 B09216.16;25389 B09216.6\
    8;25523 B09216.55;29261 B09216.61;29561 B09216.57;30018 B09216.74;30138 B09216.20;34093 B09216\
    .23;34275 B09216.24;35287 B09216.44;35389 B09216.45;36031 B09216.48;36092 B09216.49;36280 B092\
    16.27;36341 B09216.28;36513 B09216.31;36585 B09216.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07854 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-175207) 8388608, degreeTerms% "07854 1;07858 -\
    1;19003 -1;19976 -1;20432 -1;20594 -1;23719 -1;23865 -1;23976 -1;24048 -1;27806 -1;28022 -1;29\
    257 -1;29557 -1;33568 -1;33724 -1;34088 -1;34270 -1;27808 -1;28023 -1;29261 -1;29561 -1;33573 \
    -1;33729 -1;34093 -1;34275 -1;35764 -1;35823 -1;36031 -1;36092 -1;36414 -1;36452 -1;36513 -1;3\
    6585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07858 B09216.0;19003 B09216.62;19976 B09216.52;20432 B09216.65;20594 B09216.53;23719 B09216.5;\
    23865 B09216.6;23976 B09216.66;24048 B09216.8;27806 B09216.69;28022 B09216.39;29257 B09216.40;\
    29557 B09216.41;33568 B09216.13;33724 B09216.14;34088 B09216.15;34270 B09216.16;27808 B09216.7\
    0;28023 B09216.56;29261 B09216.61;29561 B09216.57;33573 B09216.21;33729 B09216.22;34093 B09216\
    .23;34275 B09216.24;35764 B09216.71;35823 B09216.47;36031 B09216.48;36092 B09216.49;36414 B092\
    16.29;36452 B09216.30;36513 B09216.31;36585 B09216.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09312


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07854 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (108281) 8388608, degreeTerms% "07854 1;0785\
    7 -1;20059 -1;20309 -1;20484 -1;20717 -1;23719 -1;23865 -1;23976 -1;24048 -1;29737 -1;2984\
    9 -1;30006 -1;30134 -1;33568 -1;33724 -1;34088 -1;34270 -1;29746 -1;29853 -1;30018 -1;3013\
    8 -1;33573 -1;33729 -1;34093 -1;34275 -1;36163 -1;36214 -1;36280 -1;36341 -1;36414 -1;3645\
    2 -1;36513 -1;36585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07857 B09216.0;20059 B09216.1;20309 B09216.2;20484 B09216.3;20717 B09216.4;23719 B09216.5;2386\
    5 B09216.6;23976 B09216.66;24048 B09216.8;29737 B09216.9;29849 B09216.10;30006 B09216.75;3013\
    4 B09216.12;33568 B09216.13;33724 B09216.14;34088 B09216.15;34270 B09216.16;29746 B09216.17;29\
    853 B09216.18;30018 B09216.74;30138 B09216.20;33573 B09216.21;33729 B09216.22;34093 B09216.23;\
    34275 B09216.24;36163 B09216.25;36214 B09216.26;36280 B09216.27;36341 B09216.28;36414 B09216.2\
    9;36452 B09216.30;36513 B09216.31;36585 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07854 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (3476531) 67108864, degreeTerms% "07854 1;07856 -\
    1;24790 -1;25012 -1;25371 -1;25520 -1;27806 -1;28022 -1;29257 -1;29557 -1;29737 -1;29849 -1;30\
    006 -1;30134 -1;33568 -1;33724 -1;34088 -1;34270 -1;33100 -1;35082 -1;35287 -1;35389 -1;35764 \
    -1;35823 -1;36031 -1;36092 -1;36163 -1;36214 -1;36280 -1;36341 -1;36414 -1;36452 -1;36513 -1;3\
    6585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07856 B09216.0;24790 B09216.34;25012 B09216.35;25371 B09216.67;25520 B09216.37;27806 B092\
      16.69;28022 B09216.39;29257 B09216.40;29557 B09216.41;29737 B09216.9;29849 B09216.10;300\
      06 B09216.75;30134 B09216.12;33568 B09216.13;33724 B09216.14;34088 B09216.15;34270 B0921\
      6.16;33100 B09216.42;35082 B09216.43;35287 B09216.44;35389 B09216.45;35764 B09216.71;358\
      23 B09216.47;36031 B09216.48;36092 B09216.49;36163 B09216.25;36214 B09216.26;36280 B0921\
      6.27;36341 B09216.28;36414 B09216.29;36452 B09216.30;36513 B09216.31;36585 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07854 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (306473) 33554432, degreeTerms% "07854 1;0785\
    5 -1;24797 -1;25014 -1;25389 -1;25523 -1;27808 -1;28023 -1;29261 -1;29561 -1;29746 -1;2985\
    3 -1;30018 -1;30138 -1;33573 -1;33729 -1;34093 -1;34275 -1;33100 -1;35082 -1;35287 -1;3538\
    9 -1;35764 -1;35823 -1;36031 -1;36092 -1;36163 -1;36214 -1;36280 -1;36341 -1;36414 -1;3645\
    2 -1;36513 -1;36585 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07855 B09216.0;24797 B09216.64;25014 B09216.72;25389 B09216.68;25523 B09216.55;27808 B092\
      16.70;28023 B09216.56;29261 B09216.61;29561 B09216.57;29746 B09216.17;29853 B09216.18;30\
      018 B09216.74;30138 B09216.20;33573 B09216.21;33729 B09216.22;34093 B09216.23;34275 B092\
      16.24;33100 B09216.42;35082 B09216.43;35287 B09216.44;35389 B09216.45;35764 B09216.71;35\
      823 B09216.47;36031 B09216.48;36092 B09216.49;36163 B09216.25;36214 B09216.26;36280 B092\
      16.27;36341 B09216.28;36414 B09216.29;36452 B09216.30;36513 B09216.31;36585 B09216.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07861 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (204057) 67108864, degreeTerms% "07861 1;0786\
    6 -1;17196 -1;17591 -1;19974 -1;20597 -1;20311 -1;20718 -1;23867 -1;24051 -1;25015 -2;2552\
    5 -2;28021 -2;29566 -2;29856 -2;30144 -2;33739 -2;34285 -2;35086 -1;35393 -1;35824 -1;3609\
    3 -1;36215 -1;36342 -1;36453 -1;36586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07866 B09216.0;17196 B09216.50;17591 B09216.51;19974 B09216.52;20597 B09216.53;20311 B092\
      16.2;20718 B09216.4;23867 B09216.6;24051 B09216.8;25015 B09216.78;25525 B09216.37;28021 \
      B09216.39;29566 B09216.41;29856 B09216.10;30144 B09216.12;33739 B09216.14;34285 B09216.1\
      6;25015 B09216.72;25525 B09216.55;28021 B09216.56;29566 B09216.57;29856 B09216.18;30144 \
      B09216.20;33739 B09216.22;34285 B09216.24;35086 B09216.43;35393 B09216.45;35824 B09216.4\
      7;36093 B09216.49;36215 B09216.26;36342 B09216.28;36453 B09216.30;36586 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07861 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1423395) 67108864, degreeTerms% "07861 1;07865 \
    -1;17351 -1;17591 -1;20434 -1;20597 -1;20499 -1;20718 -1;23979 -1;24051 -1;25390 -2;25525 -2;2\
    9266 -2;29566 -2;30022 -2;30144 -2;34103 -2;34285 -2;35291 -1;35393 -1;36032 -1;36093 -1;3628\
    1 -1;36342 -1;36514 -1;36586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07865 B09216.0;17351 B09216.58;17591 B09216.51;20434 B09216.65;20597 B09216.53;20499 B09216.3;\
    20718 B09216.4;23979 B09216.66;24051 B09216.8;25390 B09216.36;25525 B09216.37;29266 B09216.40;\
    29566 B09216.41;30022 B09216.75;30144 B09216.12;34103 B09216.15;34285 B09216.16;25390 B09216.6\
    0;25525 B09216.55;29266 B09216.61;29566 B09216.57;30022 B09216.74;30144 B09216.20;34103 B09216\
    .23;34285 B09216.24;35291 B09216.44;35393 B09216.45;36032 B09216.48;36093 B09216.49;36281 B092\
    16.27;36342 B09216.28;36514 B09216.31;36586 B09216.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07861 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1118297) 67108864, degreeTerms% "07861 1;07864 \
    -1;18999 -1;19974 -1;20434 -1;20597 -1;23722 -1;23867 -1;23979 -1;24051 -1;27804 -2;28021 -2;2\
    9266 -2;29566 -2;33583 -2;33739 -2;34103 -2;34285 -2;35761 -1;35824 -1;36032 -1;36093 -1;3641\
    5 -1;36453 -1;36514 -1;36586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07864 B09216.0;18999 B09216.62;19974 B09216.52;20434 B09216.65;20597 B09216.53;23722 B09216.5;\
    23867 B09216.6;23979 B09216.66;24051 B09216.8;27804 B09216.69;28021 B09216.39;29266 B09216.40;\
    29566 B09216.41;33583 B09216.13;33739 B09216.14;34103 B09216.15;34285 B09216.16;27804 B09216.7\
    0;28021 B09216.56;29266 B09216.61;29566 B09216.57;33583 B09216.21;33739 B09216.22;34103 B09216\
    .23;34285 B09216.24;35761 B09216.71;35824 B09216.47;36032 B09216.48;36093 B09216.49;36415 B092\
    16.29;36453 B09216.30;36514 B09216.31;36586 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07861 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-148675) 8388608, degreeTerms% "07861 1;0786\
    3 -1;20061 -1;20311 -1;20499 -1;20718 -1;23722 -1;23867 -1;23979 -1;24051 -1;29751 -2;2985\
    6 -2;30022 -2;30144 -2;33583 -2;33739 -2;34103 -2;34285 -2;36164 -1;36215 -1;36281 -1;3634\
    2 -1;36415 -1;36453 -1;36514 -1;36586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07863 B09216.0;20061 B09216.1;20311 B09216.2;20499 B09216.3;20718 B09216.4;23722 B09216.5;2386\
    7 B09216.6;23979 B09216.66;24051 B09216.8;29751 B09216.9;29856 B09216.10;30022 B09216.75;3014\
    4 B09216.12;33583 B09216.13;33739 B09216.14;34103 B09216.15;34285 B09216.16;29751 B09216.17;29\
    856 B09216.18;30022 B09216.74;30144 B09216.20;33583 B09216.21;33739 B09216.22;34103 B09216.23;\
    34285 B09216.24;36164 B09216.25;36215 B09216.26;36281 B09216.27;36342 B09216.28;36415 B09216.2\
    9;36453 B09216.30;36514 B09216.31;36586 B09216.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07861 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1028253) 33554432, degreeTerms% "07861 1;07862 -\
    1;24800 -1;25015 -1;25390 -1;25525 -1;27804 -1;28021 -1;29266 -1;29566 -1;29751 -1;29856 -1;30\
    022 -1;30144 -1;33583 -1;33739 -1;34103 -1;34285 -1;33113 -1;35086 -1;35291 -1;35393 -1;35761 \
    -1;35824 -1;36032 -1;36093 -1;36164 -1;36215 -1;36281 -1;36342 -1;36415 -1;36453 -1;36514 -1;3\
    6586 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07862 B09216.33;24800 B09216.34;25015 B09216.78;25390 B09216.36;25525 B09216.37;27804 B09216.6\
    9;28021 B09216.39;29266 B09216.40;29566 B09216.41;29751 B09216.9;29856 B09216.10;30022 B09216.\
    75;30144 B09216.12;33583 B09216.13;33739 B09216.14;34103 B09216.15;34285 B09216.16;33113 B0921\
    6.42;35086 B09216.43;35291 B09216.44;35393 B09216.45;35761 B09216.71;35824 B09216.47;36032 B09\
    216.48;36093 B09216.49;36164 B09216.25;36215 B09216.26;36281 B09216.27;36342 B09216.28;36415 B\
    09216.29;36453 B09216.30;36514 B09216.31;36586 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1028253) 33554432, degreeTerms% "07861 1;07862 -\
    1;24800 -1;25015 -1;25390 -1;25525 -1;27804 -1;28021 -1;29266 -1;29566 -1;29751 -1;29856 -1;30\
    022 -1;30144 -1;33583 -1;33739 -1;34103 -1;34285 -1;33113 -1;35086 -1;35291 -1;35393 -1;35761 \
    -1;35824 -1;36032 -1;36093 -1;36164 -1;36215 -1;36281 -1;36342 -1;36415 -1;36453 -1;36514 -1;3\
    6586 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07867 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-203807) 8388608, degreeTerms% "07867 1;0787\
    2 -1;17197 -1;17592 -1;19979 -1;20598 -1;20314 -1;20720 -1;23871 -1;24053 -1;25017 -2;2552\
    8 -2;28031 -2;29569 -2;29858 -2;30145 -2;33740 -2;34286 -2;35087 -1;35394 -1;35825 -1;3609\
    4 -1;36216 -1;36343 -1;36526 -1;36637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07872 B09216.80;17197 B09216.81;17592 B09216.82;19979 B09216.83;20598 B09216.84;20314 B09216.8\
    5;20720 B09216.86;23871 B09216.87;24053 B09216.88;25017 B09216.89;25528 B09216.90;28031 B09216\
    .91;29569 B09216.92;29858 B09216.93;30145 B09216.94;33740 B09216.95;34286 B09216.96;25017 B092\
    16.97;25528 B09216.98;28031 B09216.99;29569 B09216.100;29858 B09216.101;30145 B09216.102;3374\
    0 B09216.103;34286 B09216.104;35087 B09216.105;35394 B09216.106;35825 B09216.107;36094 B09216.\
    108;36216 B09216.109;36343 B09216.110;36526 B09216.111;36637 B09216.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07867 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-61193) 2097152, degreeTerms% "07867 1;0787\
    1 -1;17352 -1;17592 -1;20436 -1;20598 -1;20502 -1;20720 -1;23983 -1;24053 -1;25392 -2;2552\
    8 -2;29269 -2;29569 -2;30024 -2;30145 -2;34104 -2;34286 -2;35292 -1;35394 -1;36033 -1;3609\
    4 -1;36282 -1;36343 -1;36587 -1;36637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07871 B09216.80;17352 B09216.113;17592 B09216.82;20436 B09216.114;20598 B09216.84;20502 B09216\
    .115;20720 B09216.86;23983 B09216.116;24053 B09216.88;25392 B09216.117;25528 B09216.90;29269 B\
    09216.118;29569 B09216.92;30024 B09216.119;30145 B09216.94;34104 B09216.120;34286 B09216.96;25\
    392 B09216.121;25528 B09216.98;29269 B09216.122;29569 B09216.100;30024 B09216.123;30145 B09216\
    .102;34104 B09216.124;34286 B09216.104;35292 B09216.125;35394 B09216.106;36033 B09216.126;3609\
    4 B09216.108;36282 B09216.127;36343 B09216.110;36587 B09216.128;36637 B09216.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07867 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-519195) 16777216, degreeTerms% "07867 1;07870 \
    -1;19492 -1;19979 -1;20436 -1;20598 -1;23728 -1;23871 -1;23983 -1;24053 -1;27879 -2;28031 -2;2\
    9269 -2;29569 -2;33584 -2;33740 -2;34104 -2;34286 -2;35774 -1;35825 -1;36033 -1;36094 -1;3645\
    4 -1;36526 -1;36587 -1;36637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07870 B09216.80;19492 B09216.129;19979 B09216.83;20436 B09216.114;20598 B09216.84;23728 B09216\
    .130;23871 B09216.87;23983 B09216.116;24053 B09216.88;27879 B09216.131;28031 B09216.91;29269 B\
    09216.118;29569 B09216.92;33584 B09216.132;33740 B09216.95;34104 B09216.120;34286 B09216.96;27\
    879 B09216.133;28031 B09216.99;29269 B09216.122;29569 B09216.100;33584 B09216.134;33740 B09216\
    .103;34104 B09216.124;34286 B09216.104;35774 B09216.135;35825 B09216.107;36033 B09216.126;3609\
    4 B09216.108;36454 B09216.136;36526 B09216.111;36587 B09216.128;36637 B09216.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07867 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1881603) 67108864, degreeTerms% "07867 1;0\
    7869 -1;20064 -1;20314 -1;20502 -1;20720 -1;23728 -1;23871 -1;23983 -1;24053 -1;29754 -2;2\
    9858 -2;30024 -2;30145 -2;33584 -2;33740 -2;34104 -2;34286 -2;36165 -1;36216 -1;36282 -1;3\
    6343 -1;36454 -1;36526 -1;36587 -1;36637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07869 B09216.80;20064 B09216.137;20314 B09216.85;20502 B09216.115;20720 B09216.86;23728 B09216\
    .130;23871 B09216.87;23983 B09216.116;24053 B09216.88;29754 B09216.138;29858 B09216.93;30024 B\
    09216.119;30145 B09216.94;33584 B09216.132;33740 B09216.95;34104 B09216.120;34286 B09216.96;29\
    754 B09216.139;29858 B09216.101;30024 B09216.123;30145 B09216.102;33584 B09216.134;33740 B0921\
    6.103;34104 B09216.124;34286 B09216.104;36165 B09216.140;36216 B09216.109;36282 B09216.127;363\
    43 B09216.110;36454 B09216.136;36526 B09216.111;36587 B09216.128;36637 B09216.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07867 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1714435) 67108864, degreeTerms% "07867 1;0\
    7868 -1;24801 -1;25017 -1;25392 -1;25528 -1;27879 -1;28031 -1;29269 -1;29569 -1;29754 -1;2\
    9858 -1;30024 -1;30145 -1;33584 -1;33740 -1;34104 -1;34286 -1;35003 -1;35087 -1;35292 -1;3\
    5394 -1;35774 -1;35825 -1;36033 -1;36094 -1;36165 -1;36216 -1;36282 -1;36343 -1;36454 -1;3\
    6526 -1;36587 -1;36637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07868 B09216.141;24801 B09216.142;25017 B09216.89;25392 B09216.117;25528 B09216.90;27879 B0921\
    6.131;28031 B09216.91;29269 B09216.118;29569 B09216.92;29754 B09216.138;29858 B09216.93;30024 \
    B09216.119;30145 B09216.94;33584 B09216.132;33740 B09216.95;34104 B09216.120;34286 B09216.96;3\
    5003 B09216.143;35087 B09216.105;35292 B09216.125;35394 B09216.106;35774 B09216.135;35825 B092\
    16.107;36033 B09216.126;36094 B09216.108;36165 B09216.140;36216 B09216.109;36282 B09216.127;36\
    343 B09216.110;36454 B09216.136;36526 B09216.111;36587 B09216.128;36637 B09216.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1714435) 67108864, degreeTerms% "07867 1;0\
    7868 -1;24801 -1;25017 -1;25392 -1;25528 -1;27879 -1;28031 -1;29269 -1;29569 -1;29754 -1;2\
    9858 -1;30024 -1;30145 -1;33584 -1;33740 -1;34104 -1;34286 -1;35003 -1;35087 -1;35292 -1;3\
    5394 -1;35774 -1;35825 -1;36033 -1;36094 -1;36165 -1;36216 -1;36282 -1;36343 -1;36454 -1;3\
    6526 -1;36587 -1;36637 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07873 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-968875) 67108864, degreeTerms% "07873 1;07878 \
    -1;17198 -1;17593 -1;19980 -1;20599 -1;20316 -1;20722 -1;23872 -1;24054 -1;25018 -2;25529 -2;2\
    8032 -2;29570 -2;29860 -2;30148 -2;33742 -2;34288 -2;35089 -1;35396 -1;35827 -1;36096 -1;3621\
    9 -1;36346 -1;36527 -1;36638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07878 B09216.80;17198 B09216.81;17593 B09216.82;19980 B09216.83;20599 B09216.84;20316 B09216.8\
    5;20722 B09216.86;23872 B09216.87;24054 B09216.88;25018 B09216.89;25529 B09216.90;28032 B09216\
    .91;29570 B09216.92;29860 B09216.144;30148 B09216.94;33742 B09216.95;34288 B09216.96;25018 B09\
    216.97;25529 B09216.98;28032 B09216.99;29570 B09216.100;29860 B09216.145;30148 B09216.102;3374\
    2 B09216.103;34288 B09216.104;35089 B09216.105;35396 B09216.106;35827 B09216.107;36096 B09216.\
    108;36219 B09216.109;36346 B09216.110;36527 B09216.111;36638 B09216.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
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

end EN.Certificate.ReplayDegreeRows.Rows09312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09328


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07873 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-66369) 67108864, degreeTerms% "07873 1;0787\
    7 -1;17356 -1;17593 -1;20437 -1;20599 -1;20507 -1;20722 -1;23984 -1;24054 -1;25393 -2;2552\
    9 -2;29270 -2;29570 -2;30026 -2;30148 -2;34105 -2;34288 -2;35293 -1;35396 -1;36034 -1;3609\
    6 -1;36284 -1;36346 -1;36588 -1;36638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07877 B09216.80;17356 B09216.113;17593 B09216.82;20437 B09216.114;20599 B09216.84;20507 B09216\
    .115;20722 B09216.86;23984 B09216.116;24054 B09216.88;25393 B09216.117;25529 B09216.90;29270 B\
    09216.118;29570 B09216.92;30026 B09216.119;30148 B09216.94;34105 B09216.120;34288 B09216.96;25\
    393 B09216.121;25529 B09216.98;29270 B09216.122;29570 B09216.100;30026 B09216.123;30148 B09216\
    .102;34105 B09216.124;34288 B09216.104;35293 B09216.125;35396 B09216.106;36034 B09216.126;3609\
    6 B09216.108;36284 B09216.127;36346 B09216.110;36588 B09216.128;36638 B09216.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07873 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-739499) 67108864, degreeTerms% "07873 1;07876 -\
    1;19470 -1;19980 -1;20437 -1;20599 -1;23729 -1;23872 -1;23984 -1;24054 -1;27869 -2;28032 -2;29\
    270 -2;29570 -2;33585 -2;33742 -2;34105 -2;34288 -2;35775 -1;35827 -1;36034 -1;36096 -1;36455 \
    -1;36527 -1;36588 -1;36638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07876 B09216.80;19470 B09216.129;19980 B09216.83;20437 B09216.114;20599 B09216.84;23729 B09216\
    .130;23872 B09216.87;23984 B09216.116;24054 B09216.88;27869 B09216.131;28032 B09216.91;29270 B\
    09216.118;29570 B09216.92;33585 B09216.132;33742 B09216.95;34105 B09216.120;34288 B09216.96;27\
    869 B09216.133;28032 B09216.99;29270 B09216.122;29570 B09216.100;33585 B09216.134;33742 B09216\
    .103;34105 B09216.124;34288 B09216.104;35775 B09216.135;35827 B09216.107;36034 B09216.126;3609\
    6 B09216.108;36455 B09216.136;36527 B09216.111;36588 B09216.128;36638 B09216.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07873 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-274471) 33554432, degreeTerms% "07873 1;07875 -\
    1;20066 -1;20316 -1;20507 -1;20722 -1;23729 -1;23872 -1;23984 -1;24054 -1;29757 -2;29860 -2;30\
    026 -2;30148 -2;33585 -2;33742 -2;34105 -2;34288 -2;36167 -1;36219 -1;36284 -1;36346 -1;36455 \
    -1;36527 -1;36588 -1;36638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07875 B09216.80;20066 B09216.137;20316 B09216.85;20507 B09216.115;20722 B09216.86;23729 B09216\
    .130;23872 B09216.87;23984 B09216.116;24054 B09216.88;29757 B09216.138;29860 B09216.144;30026 \
    B09216.119;30148 B09216.94;33585 B09216.132;33742 B09216.95;34105 B09216.120;34288 B09216.96;2\
    9757 B09216.139;29860 B09216.145;30026 B09216.123;30148 B09216.102;33585 B09216.134;33742 B092\
    16.103;34105 B09216.124;34288 B09216.104;36167 B09216.140;36219 B09216.109;36284 B09216.127;36\
    346 B09216.110;36455 B09216.136;36527 B09216.111;36588 B09216.128;36638 B09216.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07873 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1376683) 67108864, degreeTerms% "07873 1;07\
    874 -1;24803 -1;25018 -1;25393 -1;25529 -1;27869 -1;28032 -1;29270 -1;29570 -1;29757 -1;29\
    860 -1;30026 -1;30148 -1;33585 -1;33742 -1;34105 -1;34288 -1;35004 -1;35089 -1;35293 -1;35\
    396 -1;35775 -1;35827 -1;36034 -1;36096 -1;36167 -1;36219 -1;36284 -1;36346 -1;36455 -1;36\
    527 -1;36588 -1;36638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07874 B09216.141;24803 B09216.142;25018 B09216.89;25393 B09216.117;25529 B09216.90;27869 \
      B09216.131;28032 B09216.91;29270 B09216.118;29570 B09216.92;29757 B09216.138;29860 B0921\
      6.144;30026 B09216.119;30148 B09216.94;33585 B09216.132;33742 B09216.95;34105 B09216.120\
      \x3b34288 B09216.96;35004 B09216.143;35089 B09216.105;35293 B09216.125;35396 B09216.106;\
      35775 B09216.135;35827 B09216.107;36034 B09216.126;36096 B09216.108;36167 B09216.140;362\
      19 B09216.109;36284 B09216.127;36346 B09216.110;36455 B09216.136;36527 B09216.111;36588 \
      B09216.128;36638 B09216.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1376683) 67108864, degreeTerms% "07873 1;07\
    874 -1;24803 -1;25018 -1;25393 -1;25529 -1;27869 -1;28032 -1;29270 -1;29570 -1;29757 -1;29\
    860 -1;30026 -1;30148 -1;33585 -1;33742 -1;34105 -1;34288 -1;35004 -1;35089 -1;35293 -1;35\
    396 -1;35775 -1;35827 -1;36034 -1;36096 -1;36167 -1;36219 -1;36284 -1;36346 -1;36455 -1;36\
    527 -1;36588 -1;36638 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07879 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-371755) 33554432, degreeTerms% "07879 1;07884 -\
    1;17199 -1;17594 -1;19981 -1;20601 -1;20315 -1;20721 -1;23873 -1;24055 -1;25019 -2;25531 -2;28\
    035 -2;29573 -2;29859 -2;30147 -2;33743 -2;34289 -2;35090 -1;35397 -1;35828 -1;36097 -1;36218 \
    -1;36345 -1;36528 -1;36639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07884 B09216.80;17199 B09216.81;17594 B09216.82;19981 B09216.83;20601 B09216.84;20315 B09216.8\
    5;20721 B09216.86;23873 B09216.87;24055 B09216.88;25019 B09216.146;25531 B09216.90;28035 B0921\
    6.91;29573 B09216.92;29859 B09216.93;30147 B09216.94;33743 B09216.95;34289 B09216.96;25019 B09\
    216.147;25531 B09216.98;28035 B09216.99;29573 B09216.100;29859 B09216.101;30147 B09216.102;337\
    43 B09216.103;34289 B09216.104;35090 B09216.105;35397 B09216.106;35828 B09216.107;36097 B09216\
    .108;36218 B09216.109;36345 B09216.110;36528 B09216.111;36639 B09216.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07879 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-81643) 8388608, degreeTerms% "07879 1;0788\
    3 -1;17357 -1;17594 -1;20438 -1;20601 -1;20506 -1;20721 -1;23985 -1;24055 -1;25395 -2;2553\
    1 -2;29272 -2;29573 -2;30025 -2;30147 -2;34106 -2;34289 -2;35294 -1;35397 -1;36035 -1;3609\
    7 -1;36283 -1;36345 -1;36589 -1;36639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07883 B09216.80;17357 B09216.113;17594 B09216.82;20438 B09216.114;20601 B09216.84;20506 B09216\
    .115;20721 B09216.86;23985 B09216.116;24055 B09216.88;25395 B09216.117;25531 B09216.90;29272 B\
    09216.118;29573 B09216.92;30025 B09216.119;30147 B09216.94;34106 B09216.120;34289 B09216.96;25\
    395 B09216.121;25531 B09216.98;29272 B09216.122;29573 B09216.100;30025 B09216.123;30147 B09216\
    .102;34106 B09216.124;34289 B09216.104;35294 B09216.125;35397 B09216.106;36035 B09216.126;3609\
    7 B09216.108;36283 B09216.127;36345 B09216.110;36589 B09216.128;36639 B09216.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07879 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-589257) 67108864, degreeTerms% "07879 1;07882 -\
    1;19494 -1;19981 -1;20438 -1;20601 -1;23730 -1;23873 -1;23985 -1;24055 -1;27882 -2;28035 -2;29\
    272 -2;29573 -2;33586 -2;33743 -2;34106 -2;34289 -2;35776 -1;35828 -1;36035 -1;36097 -1;36456 \
    -1;36528 -1;36589 -1;36639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07882 B09216.80;19494 B09216.129;19981 B09216.83;20438 B09216.114;20601 B09216.84;23730 B09216\
    .130;23873 B09216.87;23985 B09216.116;24055 B09216.88;27882 B09216.131;28035 B09216.91;29272 B\
    09216.118;29573 B09216.92;33586 B09216.132;33743 B09216.95;34106 B09216.120;34289 B09216.96;27\
    882 B09216.133;28035 B09216.99;29272 B09216.122;29573 B09216.100;33586 B09216.134;33743 B09216\
    .103;34106 B09216.124;34289 B09216.104;35776 B09216.135;35828 B09216.107;36035 B09216.126;3609\
    7 B09216.108;36456 B09216.136;36528 B09216.111;36589 B09216.128;36639 B09216.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07879 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-210395) 33554432, degreeTerms% "07879 1;07881 -\
    1;20065 -1;20315 -1;20506 -1;20721 -1;23730 -1;23873 -1;23985 -1;24055 -1;29755 -2;29859 -2;30\
    025 -2;30147 -2;33586 -2;33743 -2;34106 -2;34289 -2;36166 -1;36218 -1;36283 -1;36345 -1;36456 \
    -1;36528 -1;36589 -1;36639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07881 B09216.80;20065 B09216.137;20315 B09216.85;20506 B09216.115;20721 B09216.86;23730 B09216\
    .130;23873 B09216.87;23985 B09216.116;24055 B09216.88;29755 B09216.138;29859 B09216.93;30025 B\
    09216.119;30147 B09216.94;33586 B09216.132;33743 B09216.95;34106 B09216.120;34289 B09216.96;29\
    755 B09216.139;29859 B09216.101;30025 B09216.123;30147 B09216.102;33586 B09216.134;33743 B0921\
    6.103;34106 B09216.124;34289 B09216.104;36166 B09216.140;36218 B09216.109;36283 B09216.127;363\
    45 B09216.110;36456 B09216.136;36528 B09216.111;36589 B09216.128;36639 B09216.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07879 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-410375) 67108864, degreeTerms% "07879 1;07880 -\
    1;24804 -1;25019 -1;25395 -1;25531 -1;27882 -1;28035 -1;29272 -1;29573 -1;29755 -1;29859 -1;30\
    025 -1;30147 -1;33586 -1;33743 -1;34106 -1;34289 -1;35005 -1;35090 -1;35294 -1;35397 -1;35776 \
    -1;35828 -1;36035 -1;36097 -1;36166 -1;36218 -1;36283 -1;36345 -1;36456 -1;36528 -1;36589 -1;3\
    6639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07880 B09216.141;24804 B09216.142;25019 B09216.146;25395 B09216.117;25531 B09216.90;2788\
      2 B09216.131;28035 B09216.91;29272 B09216.118;29573 B09216.92;29755 B09216.138;29859 B09\
      216.93;30025 B09216.119;30147 B09216.94;33586 B09216.132;33743 B09216.95;34106 B09216.12\
      0;34289 B09216.96;35005 B09216.143;35090 B09216.105;35294 B09216.125;35397 B09216.106;35\
      776 B09216.135;35828 B09216.107;36035 B09216.126;36097 B09216.108;36166 B09216.140;3621\
      8 B09216.109;36283 B09216.127;36345 B09216.110;36456 B09216.136;36528 B09216.111;36589 B\
      09216.128;36639 B09216.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-410375) 67108864, degreeTerms% "07879 1;07\
    880 -1;24804 -1;25019 -1;25395 -1;25531 -1;27882 -1;28035 -1;29272 -1;29573 -1;29755 -1;29\
    859 -1;30025 -1;30147 -1;33586 -1;33743 -1;34106 -1;34289 -1;35005 -1;35090 -1;35294 -1;35\
    397 -1;35776 -1;35828 -1;36035 -1;36097 -1;36166 -1;36218 -1;36283 -1;36345 -1;36456 -1;36\
    528 -1;36589 -1;36639 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07885 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1016645) 67108864, degreeTerms% "07885 1;0\
    7891 -1;17200 -1;17595 -1;19982 -1;20602 -1;20318 -1;20723 -1;23874 -1;24056 -1;25018 -1;2\
    5530 -1;28034 -1;29572 -1;29860 -1;30149 -1;33744 -1;34290 -1;25020 -1;25532 -1;28036 -1;2\
    9574 -1;29861 -1;30150 -1;33745 -1;34291 -1;35091 -1;35398 -1;35829 -1;36098 -1;36220 -1;3\
    6347 -1;36529 -1;36640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07891 B09216.80;17200 B09216.81;17595 B09216.82;19982 B09216.83;20602 B09216.84;20318 B09216.8\
    5;20723 B09216.86;23874 B09216.87;24056 B09216.88;25018 B09216.146;25530 B09216.90;28034 B0921\
    6.91;29572 B09216.92;29860 B09216.93;30149 B09216.94;33744 B09216.95;34290 B09216.96;25020 B09\
    216.97;25532 B09216.98;28036 B09216.99;29574 B09216.100;29861 B09216.101;30150 B09216.102;3374\
    5 B09216.103;34291 B09216.104;35091 B09216.105;35398 B09216.106;35829 B09216.107;36098 B09216.\
    108;36220 B09216.109;36347 B09216.110;36529 B09216.111;36640 B09216.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07885 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-856123) 67108864, degreeTerms% "07885 1;07\
    890 -1;17358 -1;17595 -1;20439 -1;20602 -1;20508 -1;20723 -1;23986 -1;24056 -1;25394 -1;25\
    530 -1;29271 -1;29572 -1;30027 -1;30149 -1;34107 -1;34290 -1;25396 -1;25532 -1;29273 -1;29\
    574 -1;30028 -1;30150 -1;34108 -1;34291 -1;35295 -1;35398 -1;36036 -1;36098 -1;36285 -1;36\
    347 -1;36590 -1;36640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07890 B09216.80;17358 B09216.113;17595 B09216.82;20439 B09216.114;20602 B09216.84;20508 B09216\
    .115;20723 B09216.86;23986 B09216.116;24056 B09216.88;25394 B09216.117;25530 B09216.90;29271 B\
    09216.118;29572 B09216.92;30027 B09216.119;30149 B09216.94;34107 B09216.120;34290 B09216.96;25\
    396 B09216.121;25532 B09216.98;29273 B09216.122;29574 B09216.100;30028 B09216.123;30150 B09216\
    .102;34108 B09216.124;34291 B09216.104;35295 B09216.125;35398 B09216.106;36036 B09216.126;3609\
    8 B09216.108;36285 B09216.127;36347 B09216.110;36590 B09216.128;36640 B09216.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07885 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-582905) 33554432, degreeTerms% "07885 1;07\
    889 -1;19493 -1;19982 -1;20439 -1;20602 -1;23731 -1;23874 -1;23986 -1;24056 -1;27880 -1;28\
    034 -1;29271 -1;29572 -1;33587 -1;33744 -1;34107 -1;34290 -1;27881 -1;28036 -1;29273 -1;29\
    574 -1;33588 -1;33745 -1;34108 -1;34291 -1;35777 -1;35829 -1;36036 -1;36098 -1;36457 -1;36\
    529 -1;36590 -1;36640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07889 B09216.80;19493 B09216.129;19982 B09216.83;20439 B09216.114;20602 B09216.84;23731 B09216\
    .130;23874 B09216.87;23986 B09216.116;24056 B09216.88;27880 B09216.131;28034 B09216.91;29271 B\
    09216.118;29572 B09216.92;33587 B09216.132;33744 B09216.95;34107 B09216.120;34290 B09216.96;27\
    881 B09216.133;28036 B09216.99;29273 B09216.122;29574 B09216.100;33588 B09216.134;33745 B09216\
    .103;34108 B09216.124;34291 B09216.104;35777 B09216.135;35829 B09216.107;36036 B09216.126;3609\
    8 B09216.108;36457 B09216.136;36529 B09216.111;36590 B09216.128;36640 B09216.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07885 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1539723) 67108864, degreeTerms% "07885 1;0\
    7888 -1;20067 -1;20318 -1;20508 -1;20723 -1;23731 -1;23874 -1;23986 -1;24056 -1;29756 -1;2\
    9860 -1;30027 -1;30149 -1;33587 -1;33744 -1;34107 -1;34290 -1;29758 -1;29861 -1;30028 -1;3\
    0150 -1;33588 -1;33745 -1;34108 -1;34291 -1;36168 -1;36220 -1;36285 -1;36347 -1;36457 -1;3\
    6529 -1;36590 -1;36640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07888 B09216.80;20067 B09216.137;20318 B09216.85;20508 B09216.115;20723 B09216.86;23731 B09216\
    .130;23874 B09216.87;23986 B09216.116;24056 B09216.88;29756 B09216.138;29860 B09216.93;30027 B\
    09216.119;30149 B09216.94;33587 B09216.132;33744 B09216.95;34107 B09216.120;34290 B09216.96;29\
    758 B09216.139;29861 B09216.101;30028 B09216.123;30150 B09216.102;33588 B09216.134;33745 B0921\
    6.103;34108 B09216.124;34291 B09216.104;36168 B09216.140;36220 B09216.109;36285 B09216.127;363\
    47 B09216.110;36457 B09216.136;36529 B09216.111;36590 B09216.128;36640 B09216.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07885 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-432711) 33554432, degreeTerms% "07885 1;07\
    887 -1;24802 -1;25018 -1;25394 -1;25530 -1;27880 -1;28034 -1;29271 -1;29572 -1;29756 -1;29\
    860 -1;30027 -1;30149 -1;33587 -1;33744 -1;34107 -1;34290 -1;35006 -1;35091 -1;35295 -1;35\
    398 -1;35777 -1;35829 -1;36036 -1;36098 -1;36168 -1;36220 -1;36285 -1;36347 -1;36457 -1;36\
    529 -1;36590 -1;36640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07887 B09216.80;24802 B09216.142;25018 B09216.146;25394 B09216.117;25530 B09216.90;27880 B0921\
    6.131;28034 B09216.91;29271 B09216.118;29572 B09216.92;29756 B09216.138;29860 B09216.93;30027 \
    B09216.119;30149 B09216.94;33587 B09216.132;33744 B09216.95;34107 B09216.120;34290 B09216.96;3\
    5006 B09216.143;35091 B09216.105;35295 B09216.125;35398 B09216.106;35777 B09216.135;35829 B092\
    16.107;36036 B09216.126;36098 B09216.108;36168 B09216.140;36220 B09216.109;36285 B09216.127;36\
    347 B09216.110;36457 B09216.136;36529 B09216.111;36590 B09216.128;36640 B09216.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09328
end
end

/- ENReplay.Batches.Degree.B0146 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09344


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07885 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1005109) 67108864, degreeTerms% "07885 1;07\
    886 -1;24805 -1;25020 -1;25396 -1;25532 -1;27881 -1;28036 -1;29273 -1;29574 -1;29758 -1;29\
    861 -1;30028 -1;30150 -1;33588 -1;33745 -1;34108 -1;34291 -1;35006 -1;35091 -1;35295 -1;35\
    398 -1;35777 -1;35829 -1;36036 -1;36098 -1;36168 -1;36220 -1;36285 -1;36347 -1;36457 -1;36\
    529 -1;36590 -1;36640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07886 B09216.80;24805 B09216.148;25020 B09216.97;25396 B09216.121;25532 B09216.98;27881 B09216\
    .133;28036 B09216.99;29273 B09216.122;29574 B09216.100;29758 B09216.139;29861 B09216.101;3002\
    8 B09216.123;30150 B09216.102;33588 B09216.134;33745 B09216.103;34108 B09216.124;34291 B09216.\
    104;35006 B09216.143;35091 B09216.105;35295 B09216.125;35398 B09216.106;35777 B09216.135;3582\
    9 B09216.107;36036 B09216.126;36098 B09216.108;36168 B09216.140;36220 B09216.109;36285 B09216.\
    127;36347 B09216.110;36457 B09216.136;36529 B09216.111;36590 B09216.128;36640 B09216.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07892 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-24209) 4194304, degreeTerms% "07892 1;0789\
    7 -1;17202 -1;17596 -1;19983 -1;20603 -1;20319 -1;20724 -1;23875 -1;24057 -1;25021 -2;2553\
    3 -2;28037 -2;29575 -2;29862 -2;30152 -2;33746 -2;34293 -2;35092 -1;35400 -1;35830 -1;3610\
    0 -1;36221 -1;36349 -1;36533 -1;36645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07897 B09216.80;17202 B09216.81;17596 B09216.82;19983 B09216.83;20603 B09216.84;20319 B09216.8\
    5;20724 B09216.86;23875 B09216.87;24057 B09216.88;25021 B09216.89;25533 B09216.90;28037 B09216\
    .91;29575 B09216.92;29862 B09216.144;30152 B09216.94;33746 B09216.95;34293 B09216.96;25021 B09\
    216.97;25533 B09216.98;28037 B09216.99;29575 B09216.100;29862 B09216.145;30152 B09216.102;3374\
    6 B09216.103;34293 B09216.104;35092 B09216.105;35400 B09216.106;35830 B09216.107;36100 B09216.\
    108;36221 B09216.109;36349 B09216.110;36533 B09216.111;36645 B09216.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07892 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-135881) 33554432, degreeTerms% "07892 1;07896 -\
    1;17353 -1;17596 -1;20437 -1;20603 -1;20503 -1;20724 -1;23984 -1;24057 -1;25394 -2;25533 -2;29\
    274 -2;29575 -2;30027 -2;30152 -2;34110 -2;34293 -2;35297 -1;35400 -1;36038 -1;36100 -1;36287 \
    -1;36349 -1;36595 -1;36645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07896 B09216.80;17353 B09216.113;17596 B09216.82;20437 B09216.149;20603 B09216.84;20503 B09216\
    .115;20724 B09216.86;23984 B09216.150;24057 B09216.88;25394 B09216.151;25533 B09216.90;29274 B\
    09216.118;29575 B09216.92;30027 B09216.152;30152 B09216.94;34110 B09216.120;34293 B09216.96;25\
    394 B09216.153;25533 B09216.98;29274 B09216.122;29575 B09216.100;30027 B09216.154;30152 B09216\
    .102;34110 B09216.124;34293 B09216.104;35297 B09216.125;35400 B09216.106;36038 B09216.126;3610\
    0 B09216.108;36287 B09216.127;36349 B09216.110;36595 B09216.128;36645 B09216.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07892 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1114699) 67108864, degreeTerms% "07892 1;07895 \
    -1;19477 -1;19983 -1;20437 -1;20603 -1;23732 -1;23875 -1;23984 -1;24057 -1;27883 -2;28037 -2;2\
    9274 -2;29575 -2;33589 -2;33746 -2;34110 -2;34293 -2;35778 -1;35830 -1;36038 -1;36100 -1;3646\
    1 -1;36533 -1;36595 -1;36645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07895 B09216.80;19477 B09216.129;19983 B09216.83;20437 B09216.149;20603 B09216.84;23732 B09216\
    .130;23875 B09216.87;23984 B09216.150;24057 B09216.88;27883 B09216.131;28037 B09216.91;29274 B\
    09216.118;29575 B09216.92;33589 B09216.132;33746 B09216.95;34110 B09216.120;34293 B09216.96;27\
    883 B09216.133;28037 B09216.99;29274 B09216.122;29575 B09216.100;33589 B09216.134;33746 B09216\
    .103;34110 B09216.124;34293 B09216.104;35778 B09216.135;35830 B09216.107;36038 B09216.126;3610\
    0 B09216.108;36461 B09216.136;36533 B09216.111;36595 B09216.128;36645 B09216.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07892 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-96485) 16777216, degreeTerms% "07892 1;0789\
    4 -1;20068 -1;20319 -1;20503 -1;20724 -1;23732 -1;23875 -1;23984 -1;24057 -1;29760 -2;2986\
    2 -2;30027 -2;30152 -2;33589 -2;33746 -2;34110 -2;34293 -2;36169 -1;36221 -1;36287 -1;3634\
    9 -1;36461 -1;36533 -1;36595 -1;36645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07894 B09216.80;20068 B09216.137;20319 B09216.85;20503 B09216.115;20724 B09216.86;23732 B09216\
    .130;23875 B09216.87;23984 B09216.150;24057 B09216.88;29760 B09216.138;29862 B09216.144;30027 \
    B09216.152;30152 B09216.94;33589 B09216.132;33746 B09216.95;34110 B09216.120;34293 B09216.96;2\
    9760 B09216.139;29862 B09216.145;30027 B09216.154;30152 B09216.102;33589 B09216.134;33746 B092\
    16.103;34110 B09216.124;34293 B09216.104;36169 B09216.140;36221 B09216.109;36287 B09216.127;36\
    349 B09216.110;36461 B09216.136;36533 B09216.111;36595 B09216.128;36645 B09216.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07892 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-109535) 8388608, degreeTerms% "07892 1;0789\
    3 -1;24807 -1;25021 -1;25394 -1;25533 -1;27883 -1;28037 -1;29274 -1;29575 -1;29760 -1;2986\
    2 -1;30027 -1;30152 -1;33589 -1;33746 -1;34110 -1;34293 -1;35007 -1;35092 -1;35297 -1;3540\
    0 -1;35778 -1;35830 -1;36038 -1;36100 -1;36169 -1;36221 -1;36287 -1;36349 -1;36461 -1;3653\
    3 -1;36595 -1;36645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07893 B09216.141;24807 B09216.142;25021 B09216.89;25394 B09216.151;25533 B09216.90;27883 \
      B09216.131;28037 B09216.91;29274 B09216.118;29575 B09216.92;29760 B09216.138;29862 B0921\
      6.144;30027 B09216.152;30152 B09216.94;33589 B09216.132;33746 B09216.95;34110 B09216.120\
      \x3b34293 B09216.96;35007 B09216.143;35092 B09216.105;35297 B09216.125;35400 B09216.106;\
      35778 B09216.135;35830 B09216.107;36038 B09216.126;36100 B09216.108;36169 B09216.140;362\
      21 B09216.109;36287 B09216.127;36349 B09216.110;36461 B09216.136;36533 B09216.111;36595 \
      B09216.128;36645 B09216.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-109535) 8388608, degreeTerms% "07892 1;0789\
    3 -1;24807 -1;25021 -1;25394 -1;25533 -1;27883 -1;28037 -1;29274 -1;29575 -1;29760 -1;2986\
    2 -1;30027 -1;30152 -1;33589 -1;33746 -1;34110 -1;34293 -1;35007 -1;35092 -1;35297 -1;3540\
    0 -1;35778 -1;35830 -1;36038 -1;36100 -1;36169 -1;36221 -1;36287 -1;36349 -1;36461 -1;3653\
    3 -1;36595 -1;36645 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07898 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-316203) 33554432, degreeTerms% "07898 1;07904 -\
    1;17203 -1;17597 -1;19984 -1;20605 -1;20320 -1;20725 -1;23876 -1;24058 -1;25021 -1;25534 -1;28\
    038 -1;29577 -1;29862 -1;30153 -1;33747 -1;34294 -1;25022 -1;25535 -1;28039 -1;29578 -1;29863 \
    -1;30154 -1;33748 -1;34295 -1;35093 -1;35401 -1;35831 -1;36101 -1;36222 -1;36350 -1;36534 -1;3\
    6646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07904 B09216.80;17203 B09216.81;17597 B09216.82;19984 B09216.83;20605 B09216.84;20320 B09216.8\
    5;20725 B09216.86;23876 B09216.87;24058 B09216.88;25021 B09216.146;25534 B09216.90;28038 B0921\
    6.91;29577 B09216.92;29862 B09216.93;30153 B09216.94;33747 B09216.95;34294 B09216.96;25022 B09\
    216.97;25535 B09216.98;28039 B09216.99;29578 B09216.100;29863 B09216.101;30154 B09216.102;3374\
    8 B09216.103;34295 B09216.104;35093 B09216.105;35401 B09216.106;35831 B09216.107;36101 B09216.\
    108;36222 B09216.109;36350 B09216.110;36534 B09216.111;36646 B09216.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07898 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-925433) 67108864, degreeTerms% "07898 1;07903 -\
    1;17354 -1;17597 -1;20439 -1;20605 -1;20505 -1;20725 -1;23986 -1;24058 -1;25393 -1;25534 -1;29\
    276 -1;29577 -1;30026 -1;30153 -1;34111 -1;34294 -1;25396 -1;25535 -1;29277 -1;29578 -1;30028 \
    -1;30154 -1;34112 -1;34295 -1;35298 -1;35401 -1;36039 -1;36101 -1;36288 -1;36350 -1;36596 -1;3\
    6646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07903 B09216.80;17354 B09216.113;17597 B09216.82;20439 B09216.149;20605 B09216.84;20505 B09216\
    .115;20725 B09216.86;23986 B09216.150;24058 B09216.88;25393 B09216.151;25534 B09216.90;29276 B\
    09216.118;29577 B09216.92;30026 B09216.152;30153 B09216.94;34111 B09216.120;34294 B09216.96;25\
    396 B09216.153;25535 B09216.98;29277 B09216.122;29578 B09216.100;30028 B09216.154;30154 B09216\
    .102;34112 B09216.124;34295 B09216.104;35298 B09216.125;35401 B09216.106;36039 B09216.126;3610\
    1 B09216.108;36288 B09216.127;36350 B09216.110;36596 B09216.128;36646 B09216.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07898 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-512093) 67108864, degreeTerms% "07898 1;07902 -\
    1;19495 -1;19984 -1;20439 -1;20605 -1;23733 -1;23876 -1;23986 -1;24058 -1;27886 -1;28038 -1;29\
    276 -1;29577 -1;33590 -1;33747 -1;34111 -1;34294 -1;27887 -1;28039 -1;29277 -1;29578 -1;33591 \
    -1;33748 -1;34112 -1;34295 -1;35779 -1;35831 -1;36039 -1;36101 -1;36462 -1;36534 -1;36596 -1;3\
    6646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07902 B09216.80;19495 B09216.129;19984 B09216.83;20439 B09216.149;20605 B09216.84;23733 B09216\
    .130;23876 B09216.87;23986 B09216.150;24058 B09216.88;27886 B09216.131;28038 B09216.91;29276 B\
    09216.118;29577 B09216.92;33590 B09216.132;33747 B09216.95;34111 B09216.120;34294 B09216.96;27\
    887 B09216.133;28039 B09216.99;29277 B09216.122;29578 B09216.100;33591 B09216.134;33748 B09216\
    .103;34112 B09216.124;34295 B09216.104;35779 B09216.135;35831 B09216.107;36039 B09216.126;3610\
    1 B09216.108;36462 B09216.136;36534 B09216.111;36596 B09216.128;36646 B09216.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07898 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-287175) 33554432, degreeTerms% "07898 1;07\
    901 -1;20069 -1;20320 -1;20505 -1;20725 -1;23733 -1;23876 -1;23986 -1;24058 -1;29759 -1;29\
    862 -1;30026 -1;30153 -1;33590 -1;33747 -1;34111 -1;34294 -1;29761 -1;29863 -1;30028 -1;30\
    154 -1;33591 -1;33748 -1;34112 -1;34295 -1;36170 -1;36222 -1;36288 -1;36350 -1;36462 -1;36\
    534 -1;36596 -1;36646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07901 B09216.80;20069 B09216.137;20320 B09216.85;20505 B09216.115;20725 B09216.86;23733 B09216\
    .130;23876 B09216.87;23986 B09216.150;24058 B09216.88;29759 B09216.138;29862 B09216.93;30026 B\
    09216.152;30153 B09216.94;33590 B09216.132;33747 B09216.95;34111 B09216.120;34294 B09216.96;29\
    761 B09216.139;29863 B09216.101;30028 B09216.154;30154 B09216.102;33591 B09216.134;33748 B0921\
    6.103;34112 B09216.124;34295 B09216.104;36170 B09216.140;36222 B09216.109;36288 B09216.127;363\
    50 B09216.110;36462 B09216.136;36534 B09216.111;36596 B09216.128;36646 B09216.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07898 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-129197) 16777216, degreeTerms% "07898 1;07\
    900 -1;24806 -1;25021 -1;25393 -1;25534 -1;27886 -1;28038 -1;29276 -1;29577 -1;29759 -1;29\
    862 -1;30026 -1;30153 -1;33590 -1;33747 -1;34111 -1;34294 -1;35008 -1;35093 -1;35298 -1;35\
    401 -1;35779 -1;35831 -1;36039 -1;36101 -1;36170 -1;36222 -1;36288 -1;36350 -1;36462 -1;36\
    534 -1;36596 -1;36646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07900 B09216.80;24806 B09216.142;25021 B09216.146;25393 B09216.151;25534 B09216.90;27886 B0921\
    6.131;28038 B09216.91;29276 B09216.118;29577 B09216.92;29759 B09216.138;29862 B09216.93;30026 \
    B09216.152;30153 B09216.94;33590 B09216.132;33747 B09216.95;34111 B09216.120;34294 B09216.96;3\
    5008 B09216.143;35093 B09216.105;35298 B09216.125;35401 B09216.106;35779 B09216.135;35831 B092\
    16.107;36039 B09216.126;36101 B09216.108;36170 B09216.140;36222 B09216.109;36288 B09216.127;36\
    350 B09216.110;36462 B09216.136;36534 B09216.111;36596 B09216.128;36646 B09216.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07898 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-434939) 67108864, degreeTerms% "07898 1;07\
    899 -1;24808 -1;25022 -1;25396 -1;25535 -1;27887 -1;28039 -1;29277 -1;29578 -1;29761 -1;29\
    863 -1;30028 -1;30154 -1;33591 -1;33748 -1;34112 -1;34295 -1;35008 -1;35093 -1;35298 -1;35\
    401 -1;35779 -1;35831 -1;36039 -1;36101 -1;36170 -1;36222 -1;36288 -1;36350 -1;36462 -1;36\
    534 -1;36596 -1;36646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07899 B09216.80;24808 B09216.148;25022 B09216.97;25396 B09216.153;25535 B09216.98;27887 B09216\
    .133;28039 B09216.99;29277 B09216.122;29578 B09216.100;29761 B09216.139;29863 B09216.101;3002\
    8 B09216.154;30154 B09216.102;33591 B09216.134;33748 B09216.103;34112 B09216.124;34295 B09216.\
    104;35008 B09216.143;35093 B09216.105;35298 B09216.125;35401 B09216.106;35779 B09216.135;3583\
    1 B09216.107;36039 B09216.126;36101 B09216.108;36170 B09216.140;36222 B09216.109;36288 B09216.\
    127;36350 B09216.110;36462 B09216.136;36534 B09216.111;36596 B09216.128;36646 B09216.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07905 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-445629) 33554432, degreeTerms% "07905 1;07910 \
    -1;17204 -1;17598 -1;19985 -1;20607 -1;20321 -1;20726 -1;23877 -1;24060 -1;25023 -2;25536 -2;2\
    8041 -2;29580 -2;29865 -2;30157 -2;33752 -2;34299 -2;35095 -1;35403 -1;35834 -1;36104 -1;3622\
    5 -1;36353 -1;36535 -1;36647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07910 B09216.80;17204 B09216.81;17598 B09216.82;19985 B09216.83;20607 B09216.84;20321 B09216.8\
    5;20726 B09216.86;23877 B09216.87;24060 B09216.88;25023 B09216.89;25536 B09216.90;28041 B09216\
    .91;29580 B09216.92;29865 B09216.93;30157 B09216.94;33752 B09216.95;34299 B09216.96;25023 B092\
    16.97;25536 B09216.98;28041 B09216.99;29580 B09216.100;29865 B09216.101;30157 B09216.102;3375\
    2 B09216.103;34299 B09216.104;35095 B09216.105;35403 B09216.106;35834 B09216.107;36104 B09216.\
    108;36225 B09216.109;36353 B09216.110;36535 B09216.111;36647 B09216.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07905 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1072511) 67108864, degreeTerms% "07905 1;0\
    7909 -1;17359 -1;17598 -1;20440 -1;20607 -1;20509 -1;20726 -1;23987 -1;24060 -1;25397 -2;2\
    5536 -2;29279 -2;29580 -2;30030 -2;30157 -2;34116 -2;34299 -2;35300 -1;35403 -1;36042 -1;3\
    6104 -1;36291 -1;36353 -1;36597 -1;36647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07909 B09216.80;17359 B09216.113;17598 B09216.82;20440 B09216.149;20607 B09216.84;20509 B09216\
    .115;20726 B09216.86;23987 B09216.150;24060 B09216.88;25397 B09216.117;25536 B09216.90;29279 B\
    09216.118;29580 B09216.92;30030 B09216.152;30157 B09216.94;34116 B09216.120;34299 B09216.96;25\
    397 B09216.121;25536 B09216.98;29279 B09216.122;29580 B09216.100;30030 B09216.154;30157 B09216\
    .102;34116 B09216.124;34299 B09216.104;35300 B09216.125;35403 B09216.106;36042 B09216.126;3610\
    4 B09216.108;36291 B09216.127;36353 B09216.110;36597 B09216.128;36647 B09216.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07905 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-106151) 16777216, degreeTerms% "07905 1;07908 \
    -1;19483 -1;19985 -1;20440 -1;20607 -1;23734 -1;23877 -1;23987 -1;24060 -1;27885 -2;28041 -2;2\
    9279 -2;29580 -2;33595 -2;33752 -2;34116 -2;34299 -2;35782 -1;35834 -1;36042 -1;36104 -1;3646\
    3 -1;36535 -1;36597 -1;36647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07908 B09216.80;19483 B09216.129;19985 B09216.83;20440 B09216.149;20607 B09216.84;23734 B09216\
    .130;23877 B09216.87;23987 B09216.150;24060 B09216.88;27885 B09216.131;28041 B09216.91;29279 B\
    09216.118;29580 B09216.92;33595 B09216.132;33752 B09216.95;34116 B09216.120;34299 B09216.96;27\
    885 B09216.133;28041 B09216.99;29279 B09216.122;29580 B09216.100;33595 B09216.134;33752 B09216\
    .103;34116 B09216.124;34299 B09216.104;35782 B09216.135;35834 B09216.107;36042 B09216.126;3610\
    4 B09216.108;36463 B09216.136;36535 B09216.111;36597 B09216.128;36647 B09216.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09360


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07905 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-229297) 8388608, degreeTerms% "07905 1;0790\
    7 -1;20070 -1;20321 -1;20509 -1;20726 -1;23734 -1;23877 -1;23987 -1;24060 -1;29763 -2;2986\
    5 -2;30030 -2;30157 -2;33595 -2;33752 -2;34116 -2;34299 -2;36173 -1;36225 -1;36291 -1;3635\
    3 -1;36463 -1;36535 -1;36597 -1;36647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07907 B09216.80;20070 B09216.137;20321 B09216.85;20509 B09216.115;20726 B09216.86;23734 B09216\
    .130;23877 B09216.87;23987 B09216.150;24060 B09216.88;29763 B09216.138;29865 B09216.93;30030 B\
    09216.152;30157 B09216.94;33595 B09216.132;33752 B09216.95;34116 B09216.120;34299 B09216.96;29\
    763 B09216.139;29865 B09216.101;30030 B09216.154;30157 B09216.102;33595 B09216.134;33752 B0921\
    6.103;34116 B09216.124;34299 B09216.104;36173 B09216.140;36225 B09216.109;36291 B09216.127;363\
    53 B09216.110;36463 B09216.136;36535 B09216.111;36597 B09216.128;36647 B09216.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07905 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-362099) 67108864, degreeTerms% "07905 1;07906 -\
    1;24810 -1;25023 -1;25397 -1;25536 -1;27885 -1;28041 -1;29279 -1;29580 -1;29763 -1;29865 -1;30\
    030 -1;30157 -1;33595 -1;33752 -1;34116 -1;34299 -1;35010 -1;35095 -1;35300 -1;35403 -1;35782 \
    -1;35834 -1;36042 -1;36104 -1;36173 -1;36225 -1;36291 -1;36353 -1;36463 -1;36535 -1;36597 -1;3\
    6647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07906 B09216.141;24810 B09216.142;25023 B09216.89;25397 B09216.117;25536 B09216.90;27885 B0921\
    6.131;28041 B09216.91;29279 B09216.118;29580 B09216.92;29763 B09216.138;29865 B09216.93;30030 \
    B09216.152;30157 B09216.94;33595 B09216.132;33752 B09216.95;34116 B09216.120;34299 B09216.96;3\
    5010 B09216.143;35095 B09216.105;35300 B09216.125;35403 B09216.106;35782 B09216.135;35834 B092\
    16.107;36042 B09216.126;36104 B09216.108;36173 B09216.140;36225 B09216.109;36291 B09216.127;36\
    353 B09216.110;36463 B09216.136;36535 B09216.111;36597 B09216.128;36647 B09216.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-362099) 67108864, degreeTerms% "07905 1;07906 -\
    1;24810 -1;25023 -1;25397 -1;25536 -1;27885 -1;28041 -1;29279 -1;29580 -1;29763 -1;29865 -1;30\
    030 -1;30157 -1;33595 -1;33752 -1;34116 -1;34299 -1;35010 -1;35095 -1;35300 -1;35403 -1;35782 \
    -1;35834 -1;36042 -1;36104 -1;36173 -1;36225 -1;36291 -1;36353 -1;36463 -1;36535 -1;36597 -1;3\
    6647 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07911 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1015179) 67108864, degreeTerms% "07911 1;07916 \
    -1;17205 -1;17599 -1;19979 -1;20608 -1;20331 -1;20733 -1;23879 -1;24061 -1;25024 -2;25538 -2;2\
    8031 -2;29582 -2;29877 -2;30181 -2;33765 -2;34313 -2;35104 -1;35413 -1;35835 -1;36105 -1;3622\
    6 -1;36354 -1;36536 -1;36648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07916 B09216.80;17205 B09216.81;17599 B09216.82;19979 B09216.155;20608 B09216.84;20331 B09216.\
    85;20733 B09216.86;23879 B09216.87;24061 B09216.88;25024 B09216.89;25538 B09216.90;28031 B0921\
    6.156;29582 B09216.92;29877 B09216.144;30181 B09216.94;33765 B09216.95;34313 B09216.96;25024 B\
    09216.97;25538 B09216.98;28031 B09216.157;29582 B09216.100;29877 B09216.145;30181 B09216.102;3\
    3765 B09216.103;34313 B09216.104;35104 B09216.105;35413 B09216.106;35835 B09216.107;36105 B092\
    16.108;36226 B09216.158;36354 B09216.159;36536 B09216.111;36648 B09216.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07911 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1178745) 67108864, degreeTerms% "07911 1;07915 \
    -1;17380 -1;17599 -1;20441 -1;20608 -1;20539 -1;20733 -1;23989 -1;24061 -1;25398 -2;25538 -2;2\
    9281 -2;29582 -2;30042 -2;30181 -2;34117 -2;34313 -2;35301 -1;35413 -1;36043 -1;36105 -1;3630\
    1 -1;36354 -1;36598 -1;36648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07915 B09216.80;17380 B09216.113;17599 B09216.82;20441 B09216.114;20608 B09216.84;20539 B09216\
    .115;20733 B09216.86;23989 B09216.116;24061 B09216.88;25398 B09216.117;25538 B09216.90;29281 B\
    09216.118;29582 B09216.92;30042 B09216.119;30181 B09216.94;34117 B09216.120;34313 B09216.96;25\
    398 B09216.121;25538 B09216.98;29281 B09216.122;29582 B09216.100;30042 B09216.123;30181 B09216\
    .102;34117 B09216.124;34313 B09216.104;35301 B09216.125;35413 B09216.106;36043 B09216.126;3610\
    5 B09216.108;36301 B09216.127;36354 B09216.159;36598 B09216.128;36648 B09216.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07911 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1567625) 67108864, degreeTerms% "07911 1;07914 \
    -1;19466 -1;19979 -1;20441 -1;20608 -1;23737 -1;23879 -1;23989 -1;24061 -1;27868 -2;28031 -2;2\
    9281 -2;29582 -2;33596 -2;33765 -2;34117 -2;34313 -2;35783 -1;35835 -1;36043 -1;36105 -1;3646\
    4 -1;36536 -1;36598 -1;36648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07914 B09216.80;19466 B09216.129;19979 B09216.155;20441 B09216.114;20608 B09216.84;23737 \
      B09216.130;23879 B09216.87;23989 B09216.116;24061 B09216.88;27868 B09216.131;28031 B0921\
      6.156;29281 B09216.118;29582 B09216.92;33596 B09216.132;33765 B09216.95;34117 B09216.120\
      \x3b34313 B09216.96;27868 B09216.133;28031 B09216.157;29281 B09216.122;29582 B09216.100;\
      33596 B09216.134;33765 B09216.103;34117 B09216.124;34313 B09216.104;35783 B09216.135;358\
      35 B09216.107;36043 B09216.126;36105 B09216.108;36464 B09216.136;36536 B09216.111;36598 \
      B09216.128;36648 B09216.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07911 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-863243) 67108864, degreeTerms% "07911 1;07913 -\
    1;20079 -1;20331 -1;20539 -1;20733 -1;23737 -1;23879 -1;23989 -1;24061 -1;29784 -2;29877 -2;30\
    042 -2;30181 -2;33596 -2;33765 -2;34117 -2;34313 -2;36182 -1;36226 -1;36301 -1;36354 -1;36464 \
    -1;36536 -1;36598 -1;36648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07913 B09216.80;20079 B09216.137;20331 B09216.85;20539 B09216.115;20733 B09216.86;23737 B09216\
    .130;23879 B09216.87;23989 B09216.116;24061 B09216.88;29784 B09216.138;29877 B09216.144;30042 \
    B09216.119;30181 B09216.94;33596 B09216.132;33765 B09216.95;34117 B09216.120;34313 B09216.96;2\
    9784 B09216.139;29877 B09216.145;30042 B09216.123;30181 B09216.102;33596 B09216.134;33765 B092\
    16.103;34117 B09216.124;34313 B09216.104;36182 B09216.140;36226 B09216.158;36301 B09216.127;36\
    354 B09216.159;36464 B09216.136;36536 B09216.111;36598 B09216.128;36648 B09216.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07911 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-467451) 33554432, degreeTerms% "07911 1;07912 -\
    1;24820 -1;25024 -1;25398 -1;25538 -1;27868 -1;28031 -1;29281 -1;29582 -1;29784 -1;29877 -1;30\
    042 -1;30181 -1;33596 -1;33765 -1;34117 -1;34313 -1;35011 -1;35104 -1;35301 -1;35413 -1;35783 \
    -1;35835 -1;36043 -1;36105 -1;36182 -1;36226 -1;36301 -1;36354 -1;36464 -1;36536 -1;36598 -1;3\
    6648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07912 B09216.141;24820 B09216.142;25024 B09216.89;25398 B09216.117;25538 B09216.90;27868 \
      B09216.131;28031 B09216.156;29281 B09216.118;29582 B09216.92;29784 B09216.138;29877 B092\
      16.144;30042 B09216.119;30181 B09216.94;33596 B09216.132;33765 B09216.95;34117 B09216.12\
      0;34313 B09216.96;35011 B09216.143;35104 B09216.105;35301 B09216.125;35413 B09216.106;35\
      783 B09216.135;35835 B09216.107;36043 B09216.126;36105 B09216.108;36182 B09216.140;3622\
      6 B09216.158;36301 B09216.127;36354 B09216.159;36464 B09216.136;36536 B09216.111;36598 B\
      09216.128;36648 B09216.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-467451) 33554432, degreeTerms% "07911 1;07912 -\
    1;24820 -1;25024 -1;25398 -1;25538 -1;27868 -1;28031 -1;29281 -1;29582 -1;29784 -1;29877 -1;30\
    042 -1;30181 -1;33596 -1;33765 -1;34117 -1;34313 -1;35011 -1;35104 -1;35301 -1;35413 -1;35783 \
    -1;35835 -1;36043 -1;36105 -1;36182 -1;36226 -1;36301 -1;36354 -1;36464 -1;36536 -1;36598 -1;3\
    6648 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07917 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-292825) 33554432, degreeTerms% "07917 1;07922 -\
    1;17206 -1;17600 -1;19982 -1;20610 -1;20324 -1;20728 -1;23880 -1;24063 -1;25027 -2;25540 -2;28\
    036 -2;29585 -2;29869 -2;30171 -2;33766 -2;34314 -2;35105 -1;35414 -1;35836 -1;36106 -1;36227 \
    -1;36355 -1;36537 -1;36649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07922 B09216.80;17206 B09216.81;17600 B09216.82;19982 B09216.155;20610 B09216.84;20324 B09216.\
    85;20728 B09216.86;23880 B09216.87;24063 B09216.88;25027 B09216.89;25540 B09216.90;28036 B0921\
    6.156;29585 B09216.92;29869 B09216.93;30171 B09216.94;33766 B09216.95;34314 B09216.96;25027 B0\
    9216.97;25540 B09216.98;28036 B09216.157;29585 B09216.100;29869 B09216.101;30171 B09216.102;33\
    766 B09216.103;34314 B09216.104;35105 B09216.105;35414 B09216.106;35836 B09216.107;36106 B0921\
    6.108;36227 B09216.109;36355 B09216.110;36537 B09216.111;36649 B09216.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07917 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1956469) 67108864, degreeTerms% "07917 1;0\
    7921 -1;17381 -1;17600 -1;20442 -1;20610 -1;20535 -1;20728 -1;23990 -1;24063 -1;25400 -2;2\
    5540 -2;29283 -2;29585 -2;30032 -2;30171 -2;34118 -2;34314 -2;35302 -1;35414 -1;36044 -1;3\
    6106 -1;36293 -1;36355 -1;36599 -1;36649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07921 B09216.80;17381 B09216.113;17600 B09216.82;20442 B09216.114;20610 B09216.84;20535 B09216\
    .115;20728 B09216.86;23990 B09216.116;24063 B09216.88;25400 B09216.117;25540 B09216.90;29283 B\
    09216.118;29585 B09216.92;30032 B09216.119;30171 B09216.94;34118 B09216.120;34314 B09216.96;25\
    400 B09216.121;25540 B09216.98;29283 B09216.122;29585 B09216.100;30032 B09216.123;30171 B09216\
    .102;34118 B09216.124;34314 B09216.104;35302 B09216.125;35414 B09216.106;36044 B09216.126;3610\
    6 B09216.108;36293 B09216.127;36355 B09216.110;36599 B09216.128;36649 B09216.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07917 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-927169) 67108864, degreeTerms% "07917 1;07920 \
    -1;19472 -1;19982 -1;20442 -1;20610 -1;23738 -1;23880 -1;23990 -1;24063 -1;27872 -2;28036 -2;2\
    9283 -2;29585 -2;33597 -2;33766 -2;34118 -2;34314 -2;35784 -1;35836 -1;36044 -1;36106 -1;3646\
    5 -1;36537 -1;36599 -1;36649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07920 B09216.80;19472 B09216.129;19982 B09216.155;20442 B09216.114;20610 B09216.84;23738 \
      B09216.130;23880 B09216.87;23990 B09216.116;24063 B09216.88;27872 B09216.131;28036 B0921\
      6.156;29283 B09216.118;29585 B09216.92;33597 B09216.132;33766 B09216.95;34118 B09216.120\
      \x3b34314 B09216.96;27872 B09216.133;28036 B09216.157;29283 B09216.122;29585 B09216.100;\
      33597 B09216.134;33766 B09216.103;34118 B09216.124;34314 B09216.104;35784 B09216.135;358\
      36 B09216.107;36044 B09216.126;36106 B09216.108;36465 B09216.136;36537 B09216.111;36599 \
      B09216.128;36649 B09216.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07917 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-436353) 33554432, degreeTerms% "07917 1;07919 \
    -1;20073 -1;20324 -1;20535 -1;20728 -1;23738 -1;23880 -1;23990 -1;24063 -1;29767 -2;29869 -2;3\
    0032 -2;30171 -2;33597 -2;33766 -2;34118 -2;34314 -2;36175 -1;36227 -1;36293 -1;36355 -1;3646\
    5 -1;36537 -1;36599 -1;36649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07919 B09216.80;20073 B09216.137;20324 B09216.85;20535 B09216.115;20728 B09216.86;23738 B09216\
    .130;23880 B09216.87;23990 B09216.116;24063 B09216.88;29767 B09216.138;29869 B09216.93;30032 B\
    09216.119;30171 B09216.94;33597 B09216.132;33766 B09216.95;34118 B09216.120;34314 B09216.96;29\
    767 B09216.139;29869 B09216.101;30032 B09216.123;30171 B09216.102;33597 B09216.134;33766 B0921\
    6.103;34118 B09216.124;34314 B09216.104;36175 B09216.140;36227 B09216.109;36293 B09216.127;363\
    55 B09216.110;36465 B09216.136;36537 B09216.111;36599 B09216.128;36649 B09216.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07917 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-516799) 67108864, degreeTerms% "07917 1;07\
    918 -1;24821 -1;25027 -1;25400 -1;25540 -1;27872 -1;28036 -1;29283 -1;29585 -1;29767 -1;29\
    869 -1;30032 -1;30171 -1;33597 -1;33766 -1;34118 -1;34314 -1;35012 -1;35105 -1;35302 -1;35\
    414 -1;35784 -1;35836 -1;36044 -1;36106 -1;36175 -1;36227 -1;36293 -1;36355 -1;36465 -1;36\
    537 -1;36599 -1;36649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07918 B09216.141;24821 B09216.142;25027 B09216.89;25400 B09216.117;25540 B09216.90;27872 \
      B09216.131;28036 B09216.156;29283 B09216.118;29585 B09216.92;29767 B09216.138;29869 B092\
      16.93;30032 B09216.119;30171 B09216.94;33597 B09216.132;33766 B09216.95;34118 B09216.120\
      \x3b34314 B09216.96;35012 B09216.143;35105 B09216.105;35302 B09216.125;35414 B09216.106;\
      35784 B09216.135;35836 B09216.107;36044 B09216.126;36106 B09216.108;36175 B09216.140;362\
      27 B09216.109;36293 B09216.127;36355 B09216.110;36465 B09216.136;36537 B09216.111;36599 \
      B09216.128;36649 B09216.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-516799) 67108864, degreeTerms% "07917 1;07\
    918 -1;24821 -1;25027 -1;25400 -1;25540 -1;27872 -1;28036 -1;29283 -1;29585 -1;29767 -1;29\
    869 -1;30032 -1;30171 -1;33597 -1;33766 -1;34118 -1;34314 -1;35012 -1;35105 -1;35302 -1;35\
    414 -1;35784 -1;35836 -1;36044 -1;36106 -1;36175 -1;36227 -1;36293 -1;36355 -1;36465 -1;36\
    537 -1;36599 -1;36649 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07923 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-982413) 33554432, degreeTerms% "07923 1;07\
    929 -1;17207 -1;17601 -1;19981 -1;20611 -1;20333 -1;20735 -1;23881 -1;24064 -1;25025 -1;25\
    539 -1;28033 -1;29584 -1;29878 -1;30182 -1;33767 -1;34315 -1;25028 -1;25541 -1;28035 -1;29\
    586 -1;29879 -1;30183 -1;33768 -1;34316 -1;35106 -1;35415 -1;35837 -1;36107 -1;36228 -1;36\
    356 -1;36538 -1;36650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07929 B09216.80;17207 B09216.81;17601 B09216.82;19981 B09216.155;20611 B09216.84;20333 B09216.\
    85;20735 B09216.86;23881 B09216.87;24064 B09216.88;25025 B09216.89;25539 B09216.90;28033 B0921\
    6.156;29584 B09216.92;29878 B09216.93;30182 B09216.94;33767 B09216.95;34315 B09216.96;25028 B0\
    9216.97;25541 B09216.98;28035 B09216.157;29586 B09216.100;29879 B09216.145;30183 B09216.102;33\
    768 B09216.103;34316 B09216.104;35106 B09216.105;35415 B09216.106;35837 B09216.107;36107 B0921\
    6.108;36228 B09216.158;36356 B09216.159;36538 B09216.111;36650 B09216.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09376


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07923 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2045463) 67108864, degreeTerms% "07923 1;07\
    928 -1;17382 -1;17601 -1;20443 -1;20611 -1;20540 -1;20735 -1;23991 -1;24064 -1;25399 -1;25\
    539 -1;29282 -1;29584 -1;30043 -1;30182 -1;34119 -1;34315 -1;25401 -1;25541 -1;29284 -1;29\
    586 -1;30044 -1;30183 -1;34120 -1;34316 -1;35303 -1;35415 -1;36045 -1;36107 -1;36302 -1;36\
    356 -1;36600 -1;36650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07928 B09216.80;17382 B09216.113;17601 B09216.82;20443 B09216.114;20611 B09216.84;20540 B09216\
    .115;20735 B09216.86;23991 B09216.116;24064 B09216.88;25399 B09216.117;25539 B09216.90;29282 B\
    09216.118;29584 B09216.92;30043 B09216.119;30182 B09216.94;34119 B09216.120;34315 B09216.96;25\
    401 B09216.121;25541 B09216.98;29284 B09216.122;29586 B09216.100;30044 B09216.123;30183 B09216\
    .102;34120 B09216.124;34316 B09216.104;35303 B09216.125;35415 B09216.106;36045 B09216.126;3610\
    7 B09216.108;36302 B09216.127;36356 B09216.159;36600 B09216.128;36650 B09216.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07923 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1558581) 67108864, degreeTerms% "07923 1;07\
    927 -1;19471 -1;19981 -1;20443 -1;20611 -1;23739 -1;23881 -1;23991 -1;24064 -1;27870 -1;28\
    033 -1;29282 -1;29584 -1;33598 -1;33767 -1;34119 -1;34315 -1;27871 -1;28035 -1;29284 -1;29\
    586 -1;33599 -1;33768 -1;34120 -1;34316 -1;35785 -1;35837 -1;36045 -1;36107 -1;36466 -1;36\
    538 -1;36600 -1;36650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07927 B09216.80;19471 B09216.129;19981 B09216.155;20443 B09216.114;20611 B09216.84;23739 \
      B09216.130;23881 B09216.87;23991 B09216.116;24064 B09216.88;27870 B09216.131;28033 B0921\
      6.156;29282 B09216.118;29584 B09216.92;33598 B09216.132;33767 B09216.95;34119 B09216.120\
      \x3b34315 B09216.96;27871 B09216.133;28035 B09216.157;29284 B09216.122;29586 B09216.100;\
      33599 B09216.134;33768 B09216.103;34120 B09216.124;34316 B09216.104;35785 B09216.135;358\
      37 B09216.107;36045 B09216.126;36107 B09216.108;36466 B09216.136;36538 B09216.111;36600 \
      B09216.128;36650 B09216.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07923 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1068933) 67108864, degreeTerms% "07923 1;07\
    926 -1;20080 -1;20333 -1;20540 -1;20735 -1;23739 -1;23881 -1;23991 -1;24064 -1;29776 -1;29\
    878 -1;30043 -1;30182 -1;33598 -1;33767 -1;34119 -1;34315 -1;29785 -1;29879 -1;30044 -1;30\
    183 -1;33599 -1;33768 -1;34120 -1;34316 -1;36183 -1;36228 -1;36302 -1;36356 -1;36466 -1;36\
    538 -1;36600 -1;36650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07926 B09216.80;20080 B09216.137;20333 B09216.85;20540 B09216.115;20735 B09216.86;23739 B09216\
    .130;23881 B09216.87;23991 B09216.116;24064 B09216.88;29776 B09216.138;29878 B09216.93;30043 B\
    09216.119;30182 B09216.94;33598 B09216.132;33767 B09216.95;34119 B09216.120;34315 B09216.96;29\
    785 B09216.139;29879 B09216.145;30044 B09216.123;30183 B09216.102;33599 B09216.134;33768 B0921\
    6.103;34120 B09216.124;34316 B09216.104;36183 B09216.140;36228 B09216.158;36302 B09216.127;363\
    56 B09216.159;36466 B09216.136;36538 B09216.111;36600 B09216.128;36650 B09216.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07923 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-437741) 33554432, degreeTerms% "07923 1;07925 -\
    1;24812 -1;25025 -1;25399 -1;25539 -1;27870 -1;28033 -1;29282 -1;29584 -1;29776 -1;29878 -1;30\
    043 -1;30182 -1;33598 -1;33767 -1;34119 -1;34315 -1;35013 -1;35106 -1;35303 -1;35415 -1;35785 \
    -1;35837 -1;36045 -1;36107 -1;36183 -1;36228 -1;36302 -1;36356 -1;36466 -1;36538 -1;36600 -1;3\
    6650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07925 B09216.80;24812 B09216.142;25025 B09216.89;25399 B09216.117;25539 B09216.90;27870 B09216\
    .131;28033 B09216.156;29282 B09216.118;29584 B09216.92;29776 B09216.138;29878 B09216.93;30043 \
    B09216.119;30182 B09216.94;33598 B09216.132;33767 B09216.95;34119 B09216.120;34315 B09216.96;3\
    5013 B09216.143;35106 B09216.105;35303 B09216.125;35415 B09216.106;35785 B09216.135;35837 B092\
    16.107;36045 B09216.126;36107 B09216.108;36183 B09216.140;36228 B09216.158;36302 B09216.127;36\
    356 B09216.159;36466 B09216.136;36538 B09216.111;36600 B09216.128;36650 B09216.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07923 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1141217) 67108864, degreeTerms% "07923 1;07\
    924 -1;24822 -1;25028 -1;25401 -1;25541 -1;27871 -1;28035 -1;29284 -1;29586 -1;29785 -1;29\
    879 -1;30044 -1;30183 -1;33599 -1;33768 -1;34120 -1;34316 -1;35013 -1;35106 -1;35303 -1;35\
    415 -1;35785 -1;35837 -1;36045 -1;36107 -1;36183 -1;36228 -1;36302 -1;36356 -1;36466 -1;36\
    538 -1;36600 -1;36650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07924 B09216.80;24822 B09216.148;25028 B09216.97;25401 B09216.121;25541 B09216.98;27871 B09216\
    .133;28035 B09216.157;29284 B09216.122;29586 B09216.100;29785 B09216.139;29879 B09216.145;3004\
    4 B09216.123;30183 B09216.102;33599 B09216.134;33768 B09216.103;34120 B09216.124;34316 B09216.\
    104;35013 B09216.143;35106 B09216.105;35303 B09216.125;35415 B09216.106;35785 B09216.135;3583\
    7 B09216.107;36045 B09216.126;36107 B09216.108;36183 B09216.140;36228 B09216.158;36302 B09216.\
    127;36356 B09216.159;36466 B09216.136;36538 B09216.111;36600 B09216.128;36650 B09216.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07930 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1327279) 67108864, degreeTerms% "07930 1;07935 \
    -1;17209 -1;17602 -1;19983 -1;20612 -1;20334 -1;20736 -1;23882 -1;24065 -1;25029 -2;25542 -2;2\
    8037 -2;29587 -2;29880 -2;30185 -2;33769 -2;34318 -2;35107 -1;35417 -1;35838 -1;36109 -1;3623\
    1 -1;36360 -1;36542 -1;36654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07935 B09216.80;17209 B09216.81;17602 B09216.82;19983 B09216.155;20612 B09216.84;20334 B09216.\
    85;20736 B09216.86;23882 B09216.87;24065 B09216.88;25029 B09216.89;25542 B09216.90;28037 B0921\
    6.156;29587 B09216.92;29880 B09216.144;30185 B09216.94;33769 B09216.95;34318 B09216.96;25029 B\
    09216.97;25542 B09216.98;28037 B09216.157;29587 B09216.100;29880 B09216.145;30185 B09216.102;3\
    3769 B09216.103;34318 B09216.104;35107 B09216.105;35417 B09216.106;35838 B09216.107;36109 B092\
    16.108;36231 B09216.158;36360 B09216.159;36542 B09216.111;36654 B09216.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07930 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-191211) 16777216, degreeTerms% "07930 1;07934 -\
    1;17363 -1;17602 -1;20444 -1;20612 -1;20515 -1;20736 -1;23992 -1;24065 -1;25402 -2;25542 -2;29\
    285 -2;29587 -2;30045 -2;30185 -2;34122 -2;34318 -2;35305 -1;35417 -1;36047 -1;36109 -1;36304 \
    -1;36360 -1;36604 -1;36654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07934 B09216.80;17363 B09216.113;17602 B09216.82;20444 B09216.114;20612 B09216.84;20515 B09216\
    .115;20736 B09216.86;23992 B09216.116;24065 B09216.88;25402 B09216.117;25542 B09216.90;29285 B\
    09216.118;29587 B09216.92;30045 B09216.119;30185 B09216.94;34122 B09216.120;34318 B09216.96;25\
    402 B09216.121;25542 B09216.98;29285 B09216.122;29587 B09216.100;30045 B09216.123;30185 B09216\
    .102;34122 B09216.124;34318 B09216.104;35305 B09216.125;35417 B09216.106;36047 B09216.126;3610\
    9 B09216.108;36304 B09216.127;36360 B09216.159;36604 B09216.128;36654 B09216.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07930 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1572823) 67108864, degreeTerms% "07930 1;07933 \
    -1;19467 -1;19983 -1;20444 -1;20612 -1;23740 -1;23882 -1;23992 -1;24065 -1;27873 -2;28037 -2;2\
    9285 -2;29587 -2;33600 -2;33769 -2;34122 -2;34318 -2;35786 -1;35838 -1;36047 -1;36109 -1;3647\
    0 -1;36542 -1;36604 -1;36654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07933 B09216.80;19467 B09216.129;19983 B09216.155;20444 B09216.114;20612 B09216.84;23740 \
      B09216.130;23882 B09216.87;23992 B09216.116;24065 B09216.88;27873 B09216.131;28037 B0921\
      6.156;29285 B09216.118;29587 B09216.92;33600 B09216.132;33769 B09216.95;34122 B09216.120\
      \x3b34318 B09216.96;27873 B09216.133;28037 B09216.157;29285 B09216.122;29587 B09216.100;\
      33600 B09216.134;33769 B09216.103;34122 B09216.124;34318 B09216.104;35786 B09216.135;358\
      38 B09216.107;36047 B09216.126;36109 B09216.108;36470 B09216.136;36542 B09216.111;36604 \
      B09216.128;36654 B09216.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07930 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-650937) 67108864, degreeTerms% "07930 1;07932 -\
    1;20081 -1;20334 -1;20515 -1;20736 -1;23740 -1;23882 -1;23992 -1;24065 -1;29787 -2;29880 -2;30\
    045 -2;30185 -2;33600 -2;33769 -2;34122 -2;34318 -2;36184 -1;36231 -1;36304 -1;36360 -1;36470 \
    -1;36542 -1;36604 -1;36654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07932 B09216.80;20081 B09216.137;20334 B09216.85;20515 B09216.115;20736 B09216.86;23740 B09216\
    .130;23882 B09216.87;23992 B09216.116;24065 B09216.88;29787 B09216.138;29880 B09216.144;30045 \
    B09216.119;30185 B09216.94;33600 B09216.132;33769 B09216.95;34122 B09216.120;34318 B09216.96;2\
    9787 B09216.139;29880 B09216.145;30045 B09216.123;30185 B09216.102;33600 B09216.134;33769 B092\
    16.103;34122 B09216.124;34318 B09216.104;36184 B09216.140;36231 B09216.158;36304 B09216.127;36\
    360 B09216.159;36470 B09216.136;36542 B09216.111;36604 B09216.128;36654 B09216.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07930 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-179625) 33554432, degreeTerms% "07930 1;07931 -\
    1;24824 -1;25029 -1;25402 -1;25542 -1;27873 -1;28037 -1;29285 -1;29587 -1;29787 -1;29880 -1;30\
    045 -1;30185 -1;33600 -1;33769 -1;34122 -1;34318 -1;35014 -1;35107 -1;35305 -1;35417 -1;35786 \
    -1;35838 -1;36047 -1;36109 -1;36184 -1;36231 -1;36304 -1;36360 -1;36470 -1;36542 -1;36604 -1;3\
    6654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07931 B09216.141;24824 B09216.142;25029 B09216.89;25402 B09216.117;25542 B09216.90;27873 \
      B09216.131;28037 B09216.156;29285 B09216.118;29587 B09216.92;29787 B09216.138;29880 B092\
      16.144;30045 B09216.119;30185 B09216.94;33600 B09216.132;33769 B09216.95;34122 B09216.12\
      0;34318 B09216.96;35014 B09216.143;35107 B09216.105;35305 B09216.125;35417 B09216.106;35\
      786 B09216.135;35838 B09216.107;36047 B09216.126;36109 B09216.108;36184 B09216.140;3623\
      1 B09216.158;36304 B09216.127;36360 B09216.159;36470 B09216.136;36542 B09216.111;36604 B\
      09216.128;36654 B09216.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-179625) 33554432, degreeTerms% "07930 1;07\
    931 -1;24824 -1;25029 -1;25402 -1;25542 -1;27873 -1;28037 -1;29285 -1;29587 -1;29787 -1;29\
    880 -1;30045 -1;30185 -1;33600 -1;33769 -1;34122 -1;34318 -1;35014 -1;35107 -1;35305 -1;35\
    417 -1;35786 -1;35838 -1;36047 -1;36109 -1;36184 -1;36231 -1;36304 -1;36360 -1;36470 -1;36\
    542 -1;36604 -1;36654 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07936 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (159539) 33554432, degreeTerms% "07936 1;07942 -\
    1;17210 -1;17603 -1;19985 -1;20614 -1;20335 -1;20738 -1;23883 -1;24067 -1;25030 -1;25543 -1;28\
    040 -1;29589 -1;29881 -1;30186 -1;33770 -1;34319 -1;25031 -1;25544 -1;28041 -1;29590 -1;29882 \
    -1;30187 -1;33771 -1;34320 -1;35108 -1;35418 -1;35839 -1;36110 -1;36232 -1;36361 -1;36543 -1;3\
    6655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07942 B09216.80;17210 B09216.81;17603 B09216.82;19985 B09216.155;20614 B09216.84;20335 B09216.\
    85;20738 B09216.86;23883 B09216.87;24067 B09216.88;25030 B09216.89;25543 B09216.90;28040 B0921\
    6.156;29589 B09216.92;29881 B09216.144;30186 B09216.94;33770 B09216.95;34319 B09216.96;25031 B\
    09216.97;25544 B09216.98;28041 B09216.157;29590 B09216.100;29882 B09216.145;30187 B09216.102;3\
    3771 B09216.103;34320 B09216.104;35108 B09216.105;35418 B09216.106;35839 B09216.107;36110 B092\
    16.108;36232 B09216.158;36361 B09216.159;36543 B09216.111;36655 B09216.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07936 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (74041) 67108864, degreeTerms% "07936 1;0794\
    1 -1;17370 -1;17603 -1;20446 -1;20614 -1;20529 -1;20738 -1;23994 -1;24067 -1;25403 -1;2554\
    3 -1;29287 -1;29589 -1;30046 -1;30186 -1;34123 -1;34319 -1;25405 -1;25544 -1;29288 -1;2959\
    0 -1;30047 -1;30187 -1;34124 -1;34320 -1;35306 -1;35418 -1;36048 -1;36110 -1;36305 -1;3636\
    1 -1;36605 -1;36655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07941 B09216.80;17370 B09216.113;17603 B09216.82;20446 B09216.114;20614 B09216.84;20529 B09216\
    .115;20738 B09216.86;23994 B09216.116;24067 B09216.88;25403 B09216.117;25543 B09216.90;29287 B\
    09216.118;29589 B09216.92;30046 B09216.119;30186 B09216.94;34123 B09216.120;34319 B09216.96;25\
    405 B09216.121;25544 B09216.98;29288 B09216.122;29590 B09216.100;30047 B09216.123;30187 B09216\
    .102;34124 B09216.124;34320 B09216.104;35306 B09216.125;35418 B09216.106;36048 B09216.126;3611\
    0 B09216.108;36305 B09216.127;36361 B09216.159;36605 B09216.128;36655 B09216.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07936 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (101671) 33554432, degreeTerms% "07936 1;07940 -\
    1;19473 -1;19985 -1;20446 -1;20614 -1;23741 -1;23883 -1;23994 -1;24067 -1;27876 -1;28040 -1;29\
    287 -1;29589 -1;33601 -1;33770 -1;34123 -1;34319 -1;27877 -1;28041 -1;29288 -1;29590 -1;33602 \
    -1;33771 -1;34124 -1;34320 -1;35787 -1;35839 -1;36048 -1;36110 -1;36471 -1;36543 -1;36605 -1;3\
    6655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07940 B09216.80;19473 B09216.129;19985 B09216.155;20446 B09216.114;20614 B09216.84;23741 \
      B09216.130;23883 B09216.87;23994 B09216.116;24067 B09216.88;27876 B09216.131;28040 B0921\
      6.156;29287 B09216.118;29589 B09216.92;33601 B09216.132;33770 B09216.95;34123 B09216.120\
      \x3b34319 B09216.96;27877 B09216.133;28041 B09216.157;29288 B09216.122;29590 B09216.100;\
      33602 B09216.134;33771 B09216.103;34124 B09216.124;34320 B09216.104;35787 B09216.135;358\
      39 B09216.107;36048 B09216.126;36110 B09216.108;36471 B09216.136;36543 B09216.111;36605 \
      B09216.128;36655 B09216.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07936 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (110855) 33554432, degreeTerms% "07936 1;07939 -\
    1;20082 -1;20335 -1;20529 -1;20738 -1;23741 -1;23883 -1;23994 -1;24067 -1;29786 -1;29881 -1;30\
    046 -1;30186 -1;33601 -1;33770 -1;34123 -1;34319 -1;29788 -1;29882 -1;30047 -1;30187 -1;33602 \
    -1;33771 -1;34124 -1;34320 -1;36185 -1;36232 -1;36305 -1;36361 -1;36471 -1;36543 -1;36605 -1;3\
    6655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07939 B09216.80;20082 B09216.137;20335 B09216.85;20529 B09216.115;20738 B09216.86;23741 B09216\
    .130;23883 B09216.87;23994 B09216.116;24067 B09216.88;29786 B09216.138;29881 B09216.144;30046 \
    B09216.119;30186 B09216.94;33601 B09216.132;33770 B09216.95;34123 B09216.120;34319 B09216.96;2\
    9788 B09216.139;29882 B09216.145;30047 B09216.123;30187 B09216.102;33602 B09216.134;33771 B092\
    16.103;34124 B09216.124;34320 B09216.104;36185 B09216.140;36232 B09216.158;36305 B09216.127;36\
    361 B09216.159;36471 B09216.136;36543 B09216.111;36605 B09216.128;36655 B09216.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07936 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-111209) 33554432, degreeTerms% "07936 1;07\
    938 -1;24823 -1;25030 -1;25403 -1;25543 -1;27876 -1;28040 -1;29287 -1;29589 -1;29786 -1;29\
    881 -1;30046 -1;30186 -1;33601 -1;33770 -1;34123 -1;34319 -1;35015 -1;35108 -1;35306 -1;35\
    418 -1;35787 -1;35839 -1;36048 -1;36110 -1;36185 -1;36232 -1;36305 -1;36361 -1;36471 -1;36\
    543 -1;36605 -1;36655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07938 B09216.80;24823 B09216.142;25030 B09216.89;25403 B09216.117;25543 B09216.90;27876 B\
      09216.131;28040 B09216.156;29287 B09216.118;29589 B09216.92;29786 B09216.138;29881 B0921\
      6.144;30046 B09216.119;30186 B09216.94;33601 B09216.132;33770 B09216.95;34123 B09216.120\
      \x3b34319 B09216.96;35015 B09216.143;35108 B09216.105;35306 B09216.125;35418 B09216.106;\
      35787 B09216.135;35839 B09216.107;36048 B09216.126;36110 B09216.108;36185 B09216.140;362\
      32 B09216.158;36305 B09216.127;36361 B09216.159;36471 B09216.136;36543 B09216.111;36605 \
      B09216.128;36655 B09216.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09392


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07936 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-373689) 16777216, degreeTerms% "07936 1;07937 -\
    1;24825 -1;25031 -1;25405 -1;25544 -1;27877 -1;28041 -1;29288 -1;29590 -1;29788 -1;29882 -1;30\
    047 -1;30187 -1;33602 -1;33771 -1;34124 -1;34320 -1;35015 -1;35108 -1;35306 -1;35418 -1;35787 \
    -1;35839 -1;36048 -1;36110 -1;36185 -1;36232 -1;36305 -1;36361 -1;36471 -1;36543 -1;36605 -1;3\
    6655 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07937 B09216.80;24825 B09216.148;25031 B09216.97;25405 B09216.121;25544 B09216.98;27877 B09216\
    .133;28041 B09216.157;29288 B09216.122;29590 B09216.100;29788 B09216.139;29882 B09216.145;3004\
    7 B09216.123;30187 B09216.102;33602 B09216.134;33771 B09216.103;34124 B09216.124;34320 B09216.\
    104;35015 B09216.143;35108 B09216.105;35306 B09216.125;35418 B09216.106;35787 B09216.135;3583\
    9 B09216.107;36048 B09216.126;36110 B09216.108;36185 B09216.140;36232 B09216.158;36305 B09216.\
    127;36361 B09216.159;36471 B09216.136;36543 B09216.111;36605 B09216.128;36655 B09216.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07943 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-385297) 67108864, degreeTerms% "07943 1;07948 -\
    1;17211 -1;17604 -1;19984 -1;20616 -1;20336 -1;20739 -1;23884 -1;24069 -1;25032 -2;25545 -2;28\
    039 -2;29592 -2;29885 -2;30190 -2;33775 -2;34324 -2;35110 -1;35420 -1;35840 -1;36111 -1;36233 \
    -1;36362 -1;36544 -1;36656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07948 B09216.80;17211 B09216.81;17604 B09216.82;19984 B09216.155;20616 B09216.84;20336 B09216.\
    85;20739 B09216.86;23884 B09216.87;24069 B09216.88;25032 B09216.89;25545 B09216.90;28039 B0921\
    6.156;29592 B09216.92;29885 B09216.144;30190 B09216.94;33775 B09216.95;34324 B09216.96;25032 B\
    09216.97;25545 B09216.98;28039 B09216.157;29592 B09216.100;29885 B09216.145;30190 B09216.102;3\
    3775 B09216.103;34324 B09216.104;35110 B09216.105;35420 B09216.106;35840 B09216.107;36111 B092\
    16.108;36233 B09216.158;36362 B09216.159;36544 B09216.111;36656 B09216.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07943 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-593887) 33554432, degreeTerms% "07943 1;07947 -\
    1;17383 -1;17604 -1;20448 -1;20616 -1;20541 -1;20739 -1;23996 -1;24069 -1;25406 -2;25545 -2;29\
    290 -2;29592 -2;30050 -2;30190 -2;34128 -2;34324 -2;35308 -1;35420 -1;36051 -1;36111 -1;36308 \
    -1;36362 -1;36606 -1;36656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07947 B09216.80;17383 B09216.113;17604 B09216.82;20448 B09216.114;20616 B09216.84;20541 B09216\
    .115;20739 B09216.86;23996 B09216.116;24069 B09216.88;25406 B09216.117;25545 B09216.90;29290 B\
    09216.118;29592 B09216.92;30050 B09216.119;30190 B09216.94;34128 B09216.120;34324 B09216.96;25\
    406 B09216.121;25545 B09216.98;29290 B09216.122;29592 B09216.100;30050 B09216.123;30190 B09216\
    .102;34128 B09216.124;34324 B09216.104;35308 B09216.125;35420 B09216.106;36051 B09216.126;3611\
    1 B09216.108;36308 B09216.127;36362 B09216.159;36606 B09216.128;36656 B09216.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07943 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-373495) 33554432, degreeTerms% "07943 1;07946 -\
    1;19468 -1;19984 -1;20448 -1;20616 -1;23742 -1;23884 -1;23996 -1;24069 -1;27875 -2;28039 -2;29\
    290 -2;29592 -2;33606 -2;33775 -2;34128 -2;34324 -2;35790 -1;35840 -1;36051 -1;36111 -1;36472 \
    -1;36544 -1;36606 -1;36656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07946 B09216.80;19468 B09216.129;19984 B09216.155;20448 B09216.114;20616 B09216.84;23742 \
      B09216.130;23884 B09216.87;23996 B09216.116;24069 B09216.88;27875 B09216.131;28039 B0921\
      6.156;29290 B09216.118;29592 B09216.92;33606 B09216.132;33775 B09216.95;34128 B09216.120\
      \x3b34324 B09216.96;27875 B09216.133;28039 B09216.157;29290 B09216.122;29592 B09216.100;\
      33606 B09216.134;33775 B09216.103;34128 B09216.124;34324 B09216.104;35790 B09216.135;358\
      40 B09216.107;36051 B09216.126;36111 B09216.108;36472 B09216.136;36544 B09216.111;36606 \
      B09216.128;36656 B09216.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07943 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-655355) 67108864, degreeTerms% "07943 1;07945 -\
    1;20083 -1;20336 -1;20541 -1;20739 -1;23742 -1;23884 -1;23996 -1;24069 -1;29790 -2;29885 -2;30\
    050 -2;30190 -2;33606 -2;33775 -2;34128 -2;34324 -2;36188 -1;36233 -1;36308 -1;36362 -1;36472 \
    -1;36544 -1;36606 -1;36656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07945 B09216.80;20083 B09216.137;20336 B09216.85;20541 B09216.115;20739 B09216.86;23742 B09216\
    .130;23884 B09216.87;23996 B09216.116;24069 B09216.88;29790 B09216.138;29885 B09216.144;30050 \
    B09216.119;30190 B09216.94;33606 B09216.132;33775 B09216.95;34128 B09216.120;34324 B09216.96;2\
    9790 B09216.139;29885 B09216.145;30050 B09216.123;30190 B09216.102;33606 B09216.134;33775 B092\
    16.103;34128 B09216.124;34324 B09216.104;36188 B09216.140;36233 B09216.158;36308 B09216.127;36\
    362 B09216.159;36472 B09216.136;36544 B09216.111;36606 B09216.128;36656 B09216.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07943 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (284667) 67108864, degreeTerms% "07943 1;0794\
    4 -1;24827 -1;25032 -1;25406 -1;25545 -1;27875 -1;28039 -1;29290 -1;29592 -1;29790 -1;2988\
    5 -1;30050 -1;30190 -1;33606 -1;33775 -1;34128 -1;34324 -1;35017 -1;35110 -1;35308 -1;3542\
    0 -1;35790 -1;35840 -1;36051 -1;36111 -1;36188 -1;36233 -1;36308 -1;36362 -1;36472 -1;3654\
    4 -1;36606 -1;36656 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07944 B09216.141;24827 B09216.142;25032 B09216.89;25406 B09216.117;25545 B09216.90;27875 \
      B09216.131;28039 B09216.156;29290 B09216.118;29592 B09216.92;29790 B09216.138;29885 B092\
      16.144;30050 B09216.119;30190 B09216.94;33606 B09216.132;33775 B09216.95;34128 B09216.12\
      0;34324 B09216.96;35017 B09216.143;35110 B09216.105;35308 B09216.125;35420 B09216.106;35\
      790 B09216.135;35840 B09216.107;36051 B09216.126;36111 B09216.108;36188 B09216.140;3623\
      3 B09216.158;36308 B09216.127;36362 B09216.159;36472 B09216.136;36544 B09216.111;36606 B\
      09216.128;36656 B09216.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (284667) 67108864, degreeTerms% "07943 1;0794\
    4 -1;24827 -1;25032 -1;25406 -1;25545 -1;27875 -1;28039 -1;29290 -1;29592 -1;29790 -1;2988\
    5 -1;30050 -1;30190 -1;33606 -1;33775 -1;34128 -1;34324 -1;35017 -1;35110 -1;35308 -1;3542\
    0 -1;35790 -1;35840 -1;36051 -1;36111 -1;36188 -1;36233 -1;36308 -1;36362 -1;36472 -1;3654\
    4 -1;36606 -1;36656 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07949 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-732259) 67108864, degreeTerms% "07949 1;07954 -\
    1;17212 -1;17605 -1;19986 -1;20625 -1;20323 -1;20727 -1;23886 -1;24071 -1;25034 -2;25557 -2;28\
    053 -2;29615 -2;29866 -2;30170 -2;33776 -2;34325 -2;35111 -1;35421 -1;35841 -1;36112 -1;36226 \
    -1;36354 -1;36545 -1;36657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07954 B09216.80;17212 B09216.81;17605 B09216.82;19986 B09216.83;20625 B09216.84;20323 B09216.8\
    5;20727 B09216.86;23886 B09216.87;24071 B09216.88;25034 B09216.146;25557 B09216.90;28053 B0921\
    6.91;29615 B09216.92;29866 B09216.93;30170 B09216.94;33776 B09216.95;34325 B09216.96;25034 B09\
    216.147;25557 B09216.98;28053 B09216.99;29615 B09216.100;29866 B09216.101;30170 B09216.102;337\
    76 B09216.103;34325 B09216.104;35111 B09216.105;35421 B09216.106;35841 B09216.107;36112 B09216\
    .108;36226 B09216.109;36354 B09216.110;36545 B09216.111;36657 B09216.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07949 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-29779) 33554432, degreeTerms% "07949 1;0795\
    3 -1;17384 -1;17605 -1;20449 -1;20625 -1;20534 -1;20727 -1;23998 -1;24071 -1;25416 -2;2555\
    7 -2;29302 -2;29615 -2;30031 -2;30170 -2;34129 -2;34325 -2;35309 -1;35421 -1;36052 -1;3611\
    2 -1;36292 -1;36354 -1;36607 -1;36657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07953 B09216.80;17384 B09216.113;17605 B09216.82;20449 B09216.114;20625 B09216.84;20534 B09216\
    .115;20727 B09216.86;23998 B09216.116;24071 B09216.88;25416 B09216.117;25557 B09216.90;29302 B\
    09216.118;29615 B09216.92;30031 B09216.119;30170 B09216.94;34129 B09216.120;34325 B09216.96;25\
    416 B09216.121;25557 B09216.98;29302 B09216.122;29615 B09216.100;30031 B09216.123;30170 B09216\
    .102;34129 B09216.124;34325 B09216.104;35309 B09216.125;35421 B09216.106;36052 B09216.126;3611\
    2 B09216.108;36292 B09216.127;36354 B09216.110;36607 B09216.128;36657 B09216.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07949 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-714261) 67108864, degreeTerms% "07949 1;07952 -\
    1;19501 -1;19986 -1;20449 -1;20625 -1;23745 -1;23886 -1;23998 -1;24071 -1;27906 -2;28053 -2;29\
    302 -2;29615 -2;33607 -2;33776 -2;34129 -2;34325 -2;35791 -1;35841 -1;36052 -1;36112 -1;36473 \
    -1;36545 -1;36607 -1;36657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07952 B09216.80;19501 B09216.129;19986 B09216.83;20449 B09216.114;20625 B09216.84;23745 B09216\
    .130;23886 B09216.87;23998 B09216.116;24071 B09216.88;27906 B09216.131;28053 B09216.91;29302 B\
    09216.118;29615 B09216.92;33607 B09216.132;33776 B09216.95;34129 B09216.120;34325 B09216.96;27\
    906 B09216.133;28053 B09216.99;29302 B09216.122;29615 B09216.100;33607 B09216.134;33776 B09216\
    .103;34129 B09216.124;34325 B09216.104;35791 B09216.135;35841 B09216.107;36052 B09216.126;3611\
    2 B09216.108;36473 B09216.136;36545 B09216.111;36607 B09216.128;36657 B09216.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07949 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-869999) 67108864, degreeTerms% "07949 1;07951 \
    -1;20072 -1;20323 -1;20534 -1;20727 -1;23745 -1;23886 -1;23998 -1;24071 -1;29765 -2;29866 -2;3\
    0031 -2;30170 -2;33607 -2;33776 -2;34129 -2;34325 -2;36174 -1;36226 -1;36292 -1;36354 -1;3647\
    3 -1;36545 -1;36607 -1;36657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07951 B09216.80;20072 B09216.137;20323 B09216.85;20534 B09216.115;20727 B09216.86;23745 B09216\
    .130;23886 B09216.87;23998 B09216.116;24071 B09216.88;29765 B09216.138;29866 B09216.93;30031 B\
    09216.119;30170 B09216.94;33607 B09216.132;33776 B09216.95;34129 B09216.120;34325 B09216.96;29\
    765 B09216.139;29866 B09216.101;30031 B09216.123;30170 B09216.102;33607 B09216.134;33776 B0921\
    6.103;34129 B09216.124;34325 B09216.104;36174 B09216.140;36226 B09216.109;36292 B09216.127;363\
    54 B09216.110;36473 B09216.136;36545 B09216.111;36607 B09216.128;36657 B09216.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07949 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-963887) 67108864, degreeTerms% "07949 1;07\
    950 -1;24828 -1;25034 -1;25416 -1;25557 -1;27906 -1;28053 -1;29302 -1;29615 -1;29765 -1;29\
    866 -1;30031 -1;30170 -1;33607 -1;33776 -1;34129 -1;34325 -1;35018 -1;35111 -1;35309 -1;35\
    421 -1;35791 -1;35841 -1;36052 -1;36112 -1;36174 -1;36226 -1;36292 -1;36354 -1;36473 -1;36\
    545 -1;36607 -1;36657 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07950 B09216.141;24828 B09216.142;25034 B09216.146;25416 B09216.117;25557 B09216.90;2790\
      6 B09216.131;28053 B09216.91;29302 B09216.118;29615 B09216.92;29765 B09216.138;29866 B09\
      216.93;30031 B09216.119;30170 B09216.94;33607 B09216.132;33776 B09216.95;34129 B09216.12\
      0;34325 B09216.96;35018 B09216.143;35111 B09216.105;35309 B09216.125;35421 B09216.106;35\
      791 B09216.135;35841 B09216.107;36052 B09216.126;36112 B09216.108;36174 B09216.140;3622\
      6 B09216.109;36292 B09216.127;36354 B09216.110;36473 B09216.136;36545 B09216.111;36607 B\
      09216.128;36657 B09216.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-963887) 67108864, degreeTerms% "07949 1;07\
    950 -1;24828 -1;25034 -1;25416 -1;25557 -1;27906 -1;28053 -1;29302 -1;29615 -1;29765 -1;29\
    866 -1;30031 -1;30170 -1;33607 -1;33776 -1;34129 -1;34325 -1;35018 -1;35111 -1;35309 -1;35\
    421 -1;35791 -1;35841 -1;36052 -1;36112 -1;36174 -1;36226 -1;36292 -1;36354 -1;36473 -1;36\
    545 -1;36607 -1;36657 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07955 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-378543) 33554432, degreeTerms% "07955 1;07\
    961 -1;17213 -1;17606 -1;19988 -1;20626 -1;20326 -1;20729 -1;23888 -1;24072 -1;25026 -1;25\
    549 -1;28046 -1;29606 -1;29868 -1;30172 -1;33777 -1;34326 -1;25036 -1;25558 -1;28054 -1;29\
    616 -1;29870 -1;30173 -1;33778 -1;34327 -1;35112 -1;35422 -1;35842 -1;36113 -1;36228 -1;36\
    356 -1;36546 -1;36658 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07961 B09216.80;17213 B09216.81;17606 B09216.82;19988 B09216.83;20626 B09216.84;20326 B09216.8\
    5;20729 B09216.86;23888 B09216.87;24072 B09216.88;25026 B09216.146;25549 B09216.90;28046 B0921\
    6.156;29606 B09216.92;29868 B09216.93;30172 B09216.94;33777 B09216.95;34326 B09216.96;25036 B0\
    9216.147;25558 B09216.98;28054 B09216.99;29616 B09216.100;29870 B09216.101;30173 B09216.102;33\
    778 B09216.103;34327 B09216.104;35112 B09216.105;35422 B09216.106;35842 B09216.107;36113 B0921\
    6.108;36228 B09216.109;36356 B09216.110;36546 B09216.111;36658 B09216.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07955 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-665119) 67108864, degreeTerms% "07955 1;07\
    960 -1;17385 -1;17606 -1;20450 -1;20626 -1;20536 -1;20729 -1;23999 -1;24072 -1;25409 -1;25\
    549 -1;29293 -1;29606 -1;30033 -1;30172 -1;34130 -1;34326 -1;25417 -1;25558 -1;29303 -1;29\
    616 -1;30034 -1;30173 -1;34131 -1;34327 -1;35310 -1;35422 -1;36053 -1;36113 -1;36294 -1;36\
    356 -1;36608 -1;36658 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07960 B09216.80;17385 B09216.113;17606 B09216.82;20450 B09216.114;20626 B09216.84;20536 B09216\
    .115;20729 B09216.86;23999 B09216.116;24072 B09216.88;25409 B09216.117;25549 B09216.90;29293 B\
    09216.118;29606 B09216.92;30033 B09216.119;30172 B09216.94;34130 B09216.120;34326 B09216.96;25\
    417 B09216.121;25558 B09216.98;29303 B09216.122;29616 B09216.100;30034 B09216.123;30173 B09216\
    .102;34131 B09216.124;34327 B09216.104;35310 B09216.125;35422 B09216.106;36053 B09216.126;3611\
    3 B09216.108;36294 B09216.127;36356 B09216.110;36608 B09216.128;36658 B09216.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07955 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-852253) 67108864, degreeTerms% "07955 1;07\
    959 -1;19498 -1;19988 -1;20450 -1;20626 -1;23746 -1;23888 -1;23999 -1;24072 -1;27891 -1;28\
    046 -1;29293 -1;29606 -1;33608 -1;33777 -1;34130 -1;34326 -1;27899 -1;28054 -1;29303 -1;29\
    616 -1;33609 -1;33778 -1;34131 -1;34327 -1;35792 -1;35842 -1;36053 -1;36113 -1;36474 -1;36\
    546 -1;36608 -1;36658 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07959 B09216.80;19498 B09216.129;19988 B09216.83;20450 B09216.114;20626 B09216.84;23746 B09216\
    .130;23888 B09216.87;23999 B09216.116;24072 B09216.88;27891 B09216.131;28046 B09216.156;29293 \
    B09216.118;29606 B09216.92;33608 B09216.132;33777 B09216.95;34130 B09216.120;34326 B09216.96;2\
    7899 B09216.133;28054 B09216.99;29303 B09216.122;29616 B09216.100;33609 B09216.134;33778 B0921\
    6.103;34131 B09216.124;34327 B09216.104;35792 B09216.135;35842 B09216.107;36053 B09216.126;361\
    13 B09216.108;36474 B09216.136;36546 B09216.111;36608 B09216.128;36658 B09216.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09392
end
end

/- ENReplay.Batches.Degree.B0147 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09408


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07955 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-824123) 67108864, degreeTerms% "07955 1;07958 -\
    1;20074 -1;20326 -1;20536 -1;20729 -1;23746 -1;23888 -1;23999 -1;24072 -1;29766 -1;29868 -1;30\
    033 -1;30172 -1;33608 -1;33777 -1;34130 -1;34326 -1;29768 -1;29870 -1;30034 -1;30173 -1;33609 \
    -1;33778 -1;34131 -1;34327 -1;36176 -1;36228 -1;36294 -1;36356 -1;36474 -1;36546 -1;36608 -1;3\
    6658 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07958 B09408.0;20074 B09408.1;20326 B09408.2;20536 B09408.3;20729 B09408.4;23746 B09408.5;2388\
    8 B09408.6;23999 B09408.7;24072 B09408.8;29766 B09408.9;29868 B09408.10;30033 B09408.11;30172 \
    B09408.12;33608 B09408.13;33777 B09408.14;34130 B09408.15;34326 B09408.16;29768 B09408.17;2987\
    0 B09408.18;30034 B09408.19;30173 B09408.20;33609 B09408.21;33778 B09408.22;34131 B09408.23;34\
    327 B09408.24;36176 B09408.25;36228 B09408.26;36294 B09408.27;36356 B09408.28;36474 B09408.29;\
    36546 B09408.30;36608 B09408.31;36658 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07955 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-217811) 16777216, degreeTerms% "07955 1;07957 -\
    1;24813 -1;25026 -1;25409 -1;25549 -1;27891 -1;28046 -1;29293 -1;29606 -1;29766 -1;29868 -1;30\
    033 -1;30172 -1;33608 -1;33777 -1;34130 -1;34326 -1;35019 -1;35112 -1;35310 -1;35422 -1;35792 \
    -1;35842 -1;36053 -1;36113 -1;36176 -1;36228 -1;36294 -1;36356 -1;36474 -1;36546 -1;36608 -1;3\
    6658 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07957 B09408.0;24813 B09408.33;25026 B09408.34;25409 B09408.35;25549 B09408.36;27891 B094\
      08.37;28046 B09408.38;29293 B09408.39;29606 B09408.40;29766 B09408.9;29868 B09408.10;300\
      33 B09408.11;30172 B09408.12;33608 B09408.13;33777 B09408.14;34130 B09408.15;34326 B0940\
      8.16;35019 B09408.41;35112 B09408.42;35310 B09408.43;35422 B09408.44;35792 B09408.45;358\
      42 B09408.46;36053 B09408.47;36113 B09408.48;36176 B09408.25;36228 B09408.26;36294 B0940\
      8.27;36356 B09408.28;36474 B09408.29;36546 B09408.30;36608 B09408.31;36658 B09408.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07955 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-676315) 67108864, degreeTerms% "07955 1;07956 -\
    1;24829 -1;25036 -1;25417 -1;25558 -1;27899 -1;28054 -1;29303 -1;29616 -1;29768 -1;29870 -1;30\
    034 -1;30173 -1;33609 -1;33778 -1;34131 -1;34327 -1;35019 -1;35112 -1;35310 -1;35422 -1;35792 \
    -1;35842 -1;36053 -1;36113 -1;36176 -1;36228 -1;36294 -1;36356 -1;36474 -1;36546 -1;36608 -1;3\
    6658 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07956 B09408.0;24829 B09408.49;25036 B09408.50;25417 B09408.51;25558 B09408.52;27899 B094\
      08.53;28054 B09408.54;29303 B09408.55;29616 B09408.56;29768 B09408.17;29870 B09408.18;30\
      034 B09408.19;30173 B09408.20;33609 B09408.21;33778 B09408.22;34131 B09408.23;34327 B094\
      08.24;35019 B09408.41;35112 B09408.42;35310 B09408.43;35422 B09408.44;35792 B09408.45;35\
      842 B09408.46;36053 B09408.47;36113 B09408.48;36176 B09408.25;36228 B09408.26;36294 B094\
      08.27;36356 B09408.28;36474 B09408.29;36546 B09408.30;36608 B09408.31;36658 B09408.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07962 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (18245) 16777216, degreeTerms% "07962 1;0796\
    7 -1;17215 -1;17607 -1;19989 -1;20627 -1;20327 -1;20730 -1;23889 -1;24073 -1;25038 -2;2555\
    9 -2;28055 -2;29617 -2;29872 -2;30175 -2;33779 -2;34329 -2;35113 -1;35424 -1;35843 -1;3611\
    5 -1;36229 -1;36358 -1;36550 -1;36661 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07967 B09408.0;17215 B09408.57;17607 B09408.58;19989 B09408.59;20627 B09408.60;20327 B094\
      08.2;20730 B09408.4;23889 B09408.6;24073 B09408.8;25038 B09408.34;25559 B09408.36;28055 \
      B09408.61;29617 B09408.40;29872 B09408.10;30175 B09408.12;33779 B09408.14;34329 B09408.1\
      6;25038 B09408.50;25559 B09408.52;28055 B09408.54;29617 B09408.56;29872 B09408.18;30175 \
      B09408.20;33779 B09408.22;34329 B09408.24;35113 B09408.42;35424 B09408.44;35843 B09408.4\
      6;36115 B09408.48;36229 B09408.26;36358 B09408.28;36550 B09408.30;36661 B09408.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07962 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1071225) 33554432, degreeTerms% "07962 1;07966 \
    -1;17364 -1;17607 -1;20445 -1;20627 -1;20514 -1;20730 -1;23993 -1;24073 -1;25412 -2;25559 -2;2\
    9304 -2;29617 -2;30036 -2;30175 -2;34133 -2;34329 -2;35312 -1;35424 -1;36055 -1;36115 -1;3629\
    6 -1;36358 -1;36611 -1;36661 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07966 B09408.0;17364 B09408.62;17607 B09408.58;20445 B09408.63;20627 B09408.60;20514 B09408.3;\
    20730 B09408.4;23993 B09408.64;24073 B09408.8;25412 B09408.65;25559 B09408.36;29304 B09408.39;\
    29617 B09408.40;30036 B09408.11;30175 B09408.12;34133 B09408.15;34329 B09408.16;25412 B09408.6\
    6;25559 B09408.52;29304 B09408.55;29617 B09408.56;30036 B09408.19;30175 B09408.20;34133 B09408\
    .23;34329 B09408.24;35312 B09408.43;35424 B09408.44;36055 B09408.47;36115 B09408.48;36296 B094\
    08.27;36358 B09408.28;36611 B09408.31;36661 B09408.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07962 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (7891) 67108864, degreeTerms% "07962 1;07965 \
    -1;19479 -1;19989 -1;20445 -1;20627 -1;23747 -1;23889 -1;23993 -1;24073 -1;27907 -2;28055 \
    -2;29304 -2;29617 -2;33610 -2;33779 -2;34133 -2;34329 -2;35793 -1;35843 -1;36055 -1;36115 \
    -1;36478 -1;36550 -1;36611 -1;36661 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07965 B09408.0;19479 B09408.67;19989 B09408.59;20445 B09408.63;20627 B09408.60;23747 B09408.5;\
    23889 B09408.6;23993 B09408.64;24073 B09408.8;27907 B09408.37;28055 B09408.61;29304 B09408.39;\
    29617 B09408.40;33610 B09408.13;33779 B09408.14;34133 B09408.15;34329 B09408.16;27907 B09408.5\
    3;28055 B09408.54;29304 B09408.55;29617 B09408.56;33610 B09408.21;33779 B09408.22;34133 B09408\
    .23;34329 B09408.24;35793 B09408.45;35843 B09408.46;36055 B09408.47;36115 B09408.48;36478 B094\
    08.29;36550 B09408.30;36611 B09408.31;36661 B09408.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07962 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1840743) 67108864, degreeTerms% "07962 1;07964 \
    -1;20075 -1;20327 -1;20514 -1;20730 -1;23747 -1;23889 -1;23993 -1;24073 -1;29770 -2;29872 -2;3\
    0036 -2;30175 -2;33610 -2;33779 -2;34133 -2;34329 -2;36177 -1;36229 -1;36296 -1;36358 -1;3647\
    8 -1;36550 -1;36611 -1;36661 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07964 B09408.0;20075 B09408.1;20327 B09408.2;20514 B09408.3;20730 B09408.4;23747 B09408.5;2388\
    9 B09408.6;23993 B09408.64;24073 B09408.8;29770 B09408.9;29872 B09408.10;30036 B09408.11;3017\
    5 B09408.12;33610 B09408.13;33779 B09408.14;34133 B09408.15;34329 B09408.16;29770 B09408.17;29\
    872 B09408.18;30036 B09408.19;30175 B09408.20;33610 B09408.21;33779 B09408.22;34133 B09408.23;\
    34329 B09408.24;36177 B09408.25;36229 B09408.26;36296 B09408.27;36358 B09408.28;36478 B09408.2\
    9;36550 B09408.30;36611 B09408.31;36661 B09408.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07962 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-7293885) 67108864, degreeTerms% "07962 1;07\
    963 -1;24831 -1;25038 -1;25412 -1;25559 -1;27907 -1;28055 -1;29304 -1;29617 -1;29770 -1;29\
    872 -1;30036 -1;30175 -1;33610 -1;33779 -1;34133 -1;34329 -1;35020 -1;35113 -1;35312 -1;35\
    424 -1;35793 -1;35843 -1;36055 -1;36115 -1;36177 -1;36229 -1;36296 -1;36358 -1;36478 -1;36\
    550 -1;36611 -1;36661 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07963 B09408.68;24831 B09408.33;25038 B09408.34;25412 B09408.65;25559 B09408.36;27907 B09408.3\
    7;28055 B09408.61;29304 B09408.39;29617 B09408.40;29770 B09408.9;29872 B09408.10;30036 B09408.\
    11;30175 B09408.12;33610 B09408.13;33779 B09408.14;34133 B09408.15;34329 B09408.16;35020 B0940\
    8.41;35113 B09408.42;35312 B09408.43;35424 B09408.44;35793 B09408.45;35843 B09408.46;36055 B09\
    408.47;36115 B09408.48;36177 B09408.25;36229 B09408.26;36296 B09408.27;36358 B09408.28;36478 B\
    09408.29;36550 B09408.30;36611 B09408.31;36661 B09408.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-7293885) 67108864, degreeTerms% "07962 1;07\
    963 -1;24831 -1;25038 -1;25412 -1;25559 -1;27907 -1;28055 -1;29304 -1;29617 -1;29770 -1;29\
    872 -1;30036 -1;30175 -1;33610 -1;33779 -1;34133 -1;34329 -1;35020 -1;35113 -1;35312 -1;35\
    424 -1;35793 -1;35843 -1;36055 -1;36115 -1;36177 -1;36229 -1;36296 -1;36358 -1;36478 -1;36\
    550 -1;36611 -1;36661 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07968 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-225587) 33554432, degreeTerms% "07968 1;07974 -\
    1;17216 -1;17608 -1;19990 -1;20629 -1;20328 -1;20731 -1;23890 -1;24074 -1;25037 -1;25560 -1;28\
    056 -1;29619 -1;29871 -1;30176 -1;33780 -1;34330 -1;25039 -1;25561 -1;28057 -1;29620 -1;29873 \
    -1;30177 -1;33781 -1;34331 -1;35114 -1;35425 -1;35844 -1;36116 -1;36230 -1;36359 -1;36551 -1;3\
    6662 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07974 B09408.0;17216 B09408.57;17608 B09408.58;19990 B09408.59;20629 B09408.60;20328 B094\
      08.2;20731 B09408.4;23890 B09408.6;24074 B09408.8;25037 B09408.34;25560 B09408.36;28056 \
      B09408.61;29619 B09408.40;29871 B09408.10;30176 B09408.12;33780 B09408.14;34330 B09408.1\
      6;25039 B09408.50;25561 B09408.52;28057 B09408.54;29620 B09408.56;29873 B09408.18;30177 \
      B09408.20;33781 B09408.22;34331 B09408.24;35114 B09408.42;35425 B09408.44;35844 B09408.4\
      6;36116 B09408.48;36230 B09408.26;36359 B09408.28;36551 B09408.30;36662 B09408.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07968 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-232091) 8388608, degreeTerms% "07968 1;07973 -\
    1;17371 -1;17608 -1;20452 -1;20629 -1;20528 -1;20731 -1;24001 -1;24074 -1;25404 -1;25560 -1;29\
    306 -1;29619 -1;30037 -1;30176 -1;34134 -1;34330 -1;25419 -1;25561 -1;29307 -1;29620 -1;30038 \
    -1;30177 -1;34135 -1;34331 -1;35313 -1;35425 -1;36056 -1;36116 -1;36297 -1;36359 -1;36612 -1;3\
    6662 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07973 B09408.0;17371 B09408.62;17608 B09408.58;20452 B09408.69;20629 B09408.60;20528 B094\
      08.3;20731 B09408.4;24001 B09408.7;24074 B09408.8;25404 B09408.65;25560 B09408.36;29306 \
      B09408.39;29619 B09408.40;30037 B09408.11;30176 B09408.12;34134 B09408.15;34330 B09408.1\
      6;25419 B09408.51;25561 B09408.52;29307 B09408.55;29620 B09408.56;30038 B09408.19;30177 \
      B09408.20;34135 B09408.23;34331 B09408.24;35313 B09408.43;35425 B09408.44;36056 B09408.4\
      7;36116 B09408.48;36297 B09408.27;36359 B09408.28;36612 B09408.31;36662 B09408.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07968 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-419025) 67108864, degreeTerms% "07968 1;07\
    972 -1;19502 -1;19990 -1;20452 -1;20629 -1;23748 -1;23890 -1;24001 -1;24074 -1;27910 -1;28\
    056 -1;29306 -1;29619 -1;33611 -1;33780 -1;34134 -1;34330 -1;27911 -1;28057 -1;29307 -1;29\
    620 -1;33612 -1;33781 -1;34135 -1;34331 -1;35794 -1;35844 -1;36056 -1;36116 -1;36479 -1;36\
    551 -1;36612 -1;36662 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07972 B09408.0;19502 B09408.67;19990 B09408.59;20452 B09408.69;20629 B09408.60;23748 B094\
      08.5;23890 B09408.6;24001 B09408.7;24074 B09408.8;27910 B09408.37;28056 B09408.61;29306 \
      B09408.39;29619 B09408.40;33611 B09408.13;33780 B09408.14;34134 B09408.15;34330 B09408.1\
      6;27911 B09408.53;28057 B09408.54;29307 B09408.55;29620 B09408.56;33612 B09408.21;33781 \
      B09408.22;34135 B09408.23;34331 B09408.24;35794 B09408.45;35844 B09408.46;36056 B09408.4\
      7;36116 B09408.48;36479 B09408.29;36551 B09408.30;36612 B09408.31;36662 B09408.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07968 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-801807) 67108864, degreeTerms% "07968 1;07\
    971 -1;20076 -1;20328 -1;20528 -1;20731 -1;23748 -1;23890 -1;24001 -1;24074 -1;29769 -1;29\
    871 -1;30037 -1;30176 -1;33611 -1;33780 -1;34134 -1;34330 -1;29771 -1;29873 -1;30038 -1;30\
    177 -1;33612 -1;33781 -1;34135 -1;34331 -1;36178 -1;36230 -1;36297 -1;36359 -1;36479 -1;36\
    551 -1;36612 -1;36662 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07971 B09408.0;20076 B09408.1;20328 B09408.2;20528 B09408.3;20731 B09408.4;23748 B09408.5;2389\
    0 B09408.6;24001 B09408.7;24074 B09408.8;29769 B09408.9;29871 B09408.10;30037 B09408.11;30176 \
    B09408.12;33611 B09408.13;33780 B09408.14;34134 B09408.15;34330 B09408.16;29771 B09408.17;2987\
    3 B09408.18;30038 B09408.19;30177 B09408.20;33612 B09408.21;33781 B09408.22;34135 B09408.23;34\
    331 B09408.24;36178 B09408.25;36230 B09408.26;36297 B09408.27;36359 B09408.28;36479 B09408.29;\
    36551 B09408.30;36612 B09408.31;36662 B09408.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07968 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1287291) 16777216, degreeTerms% "07968 1;0\
    7970 -1;24830 -1;25037 -1;25404 -1;25560 -1;27910 -1;28056 -1;29306 -1;29619 -1;29769 -1;2\
    9871 -1;30037 -1;30176 -1;33611 -1;33780 -1;34134 -1;34330 -1;35021 -1;35114 -1;35313 -1;3\
    5425 -1;35794 -1;35844 -1;36056 -1;36116 -1;36178 -1;36230 -1;36297 -1;36359 -1;36479 -1;3\
    6551 -1;36612 -1;36662 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07970 B09408.0;24830 B09408.33;25037 B09408.34;25404 B09408.65;25560 B09408.36;27910 B094\
      08.37;28056 B09408.61;29306 B09408.39;29619 B09408.40;29769 B09408.9;29871 B09408.10;300\
      37 B09408.11;30176 B09408.12;33611 B09408.13;33780 B09408.14;34134 B09408.15;34330 B0940\
      8.16;35021 B09408.41;35114 B09408.42;35313 B09408.43;35425 B09408.44;35794 B09408.45;358\
      44 B09408.46;36056 B09408.47;36116 B09408.48;36178 B09408.25;36230 B09408.26;36297 B0940\
      8.27;36359 B09408.28;36479 B09408.29;36551 B09408.30;36612 B09408.31;36662 B09408.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07968 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1231073) 16777216, degreeTerms% "07968 1;0\
    7969 -1;24832 -1;25039 -1;25419 -1;25561 -1;27911 -1;28057 -1;29307 -1;29620 -1;29771 -1;2\
    9873 -1;30038 -1;30177 -1;33612 -1;33781 -1;34135 -1;34331 -1;35021 -1;35114 -1;35313 -1;3\
    5425 -1;35794 -1;35844 -1;36056 -1;36116 -1;36178 -1;36230 -1;36297 -1;36359 -1;36479 -1;3\
    6551 -1;36612 -1;36662 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07969 B09408.0;24832 B09408.49;25039 B09408.50;25419 B09408.51;25561 B09408.52;27911 B094\
      08.53;28057 B09408.54;29307 B09408.55;29620 B09408.56;29771 B09408.17;29873 B09408.18;30\
      038 B09408.19;30177 B09408.20;33612 B09408.21;33781 B09408.22;34135 B09408.23;34331 B094\
      08.24;35021 B09408.41;35114 B09408.42;35313 B09408.43;35425 B09408.44;35794 B09408.45;35\
      844 B09408.46;36056 B09408.47;36116 B09408.48;36178 B09408.25;36230 B09408.26;36297 B094\
      08.27;36359 B09408.28;36479 B09408.29;36551 B09408.30;36612 B09408.31;36662 B09408.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07975 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1308699) 67108864, degreeTerms% "07975 1;0\
    7980 -1;17217 -1;17609 -1;19991 -1;20631 -1;20329 -1;20732 -1;23891 -1;24076 -1;25041 -2;2\
    5562 -2;28059 -2;29622 -2;29875 -2;30180 -2;33785 -2;34335 -2;35116 -1;35427 -1;35845 -1;3\
    6117 -1;36233 -1;36362 -1;36552 -1;36663 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07980 B09408.0;17217 B09408.57;17609 B09408.58;19991 B09408.59;20631 B09408.60;20329 B094\
      08.2;20732 B09408.4;23891 B09408.6;24076 B09408.8;25041 B09408.34;25562 B09408.36;28059 \
      B09408.61;29622 B09408.40;29875 B09408.10;30180 B09408.12;33785 B09408.14;34335 B09408.1\
      6;25041 B09408.50;25562 B09408.52;28059 B09408.54;29622 B09408.56;29875 B09408.18;30180 \
      B09408.20;33785 B09408.22;34335 B09408.24;35116 B09408.42;35427 B09408.44;35845 B09408.4\
      6;36117 B09408.48;36233 B09408.26;36362 B09408.28;36552 B09408.30;36663 B09408.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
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

end EN.Certificate.ReplayDegreeRows.Rows09408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09424


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07975 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-393647) 67108864, degreeTerms% "07975 1;07979 -\
    1;17386 -1;17609 -1;20454 -1;20631 -1;20537 -1;20732 -1;24003 -1;24076 -1;25420 -2;25562 -2;29\
    309 -2;29622 -2;30041 -2;30180 -2;34139 -2;34335 -2;35315 -1;35427 -1;36059 -1;36117 -1;36300 \
    -1;36362 -1;36613 -1;36663 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07979 B09408.0;17386 B09408.62;17609 B09408.58;20454 B09408.69;20631 B09408.60;20537 B094\
      08.3;20732 B09408.4;24003 B09408.7;24076 B09408.8;25420 B09408.35;25562 B09408.36;29309 \
      B09408.39;29622 B09408.40;30041 B09408.11;30180 B09408.12;34139 B09408.15;34335 B09408.1\
      6;25420 B09408.51;25562 B09408.52;29309 B09408.55;29622 B09408.56;30041 B09408.19;30180 \
      B09408.20;34139 B09408.23;34335 B09408.24;35315 B09408.43;35427 B09408.44;36059 B09408.4\
      7;36117 B09408.48;36300 B09408.27;36362 B09408.28;36613 B09408.31;36663 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07975 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1301917) 67108864, degreeTerms% "07975 1;07978 \
    -1;19485 -1;19991 -1;20454 -1;20631 -1;23749 -1;23891 -1;24003 -1;24076 -1;27909 -2;28059 -2;2\
    9309 -2;29622 -2;33616 -2;33785 -2;34139 -2;34335 -2;35797 -1;35845 -1;36059 -1;36117 -1;3648\
    0 -1;36552 -1;36613 -1;36663 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07978 B09408.0;19485 B09408.67;19991 B09408.59;20454 B09408.69;20631 B09408.60;23749 B094\
      08.5;23891 B09408.6;24003 B09408.7;24076 B09408.8;27909 B09408.37;28059 B09408.61;29309 \
      B09408.39;29622 B09408.40;33616 B09408.13;33785 B09408.14;34139 B09408.15;34335 B09408.1\
      6;27909 B09408.53;28059 B09408.54;29309 B09408.55;29622 B09408.56;33616 B09408.21;33785 \
      B09408.22;34139 B09408.23;34335 B09408.24;35797 B09408.45;35845 B09408.46;36059 B09408.4\
      7;36117 B09408.48;36480 B09408.29;36552 B09408.30;36613 B09408.31;36663 B09408.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07975 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1536325) 33554432, degreeTerms% "07975 1;07977 \
    -1;20077 -1;20329 -1;20537 -1;20732 -1;23749 -1;23891 -1;24003 -1;24076 -1;29773 -2;29875 -2;3\
    0041 -2;30180 -2;33616 -2;33785 -2;34139 -2;34335 -2;36181 -1;36233 -1;36300 -1;36362 -1;3648\
    0 -1;36552 -1;36613 -1;36663 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07977 B09408.0;20077 B09408.1;20329 B09408.2;20537 B09408.3;20732 B09408.4;23749 B09408.5;2389\
    1 B09408.6;24003 B09408.7;24076 B09408.8;29773 B09408.9;29875 B09408.10;30041 B09408.11;30180 \
    B09408.12;33616 B09408.13;33785 B09408.14;34139 B09408.15;34335 B09408.16;29773 B09408.17;2987\
    5 B09408.18;30041 B09408.19;30180 B09408.20;33616 B09408.21;33785 B09408.22;34139 B09408.23;34\
    335 B09408.24;36181 B09408.25;36233 B09408.26;36300 B09408.27;36362 B09408.28;36480 B09408.29;\
    36552 B09408.30;36613 B09408.31;36663 B09408.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07975 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-652037) 16777216, degreeTerms% "07975 1;07976 -\
    1;24834 -1;25041 -1;25420 -1;25562 -1;27909 -1;28059 -1;29309 -1;29622 -1;29773 -1;29875 -1;30\
    041 -1;30180 -1;33616 -1;33785 -1;34139 -1;34335 -1;35023 -1;35116 -1;35315 -1;35427 -1;35797 \
    -1;35845 -1;36059 -1;36117 -1;36181 -1;36233 -1;36300 -1;36362 -1;36480 -1;36552 -1;36613 -1;3\
    6663 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07976 B09408.68;24834 B09408.33;25041 B09408.34;25420 B09408.35;25562 B09408.36;27909 B09408.3\
    7;28059 B09408.61;29309 B09408.39;29622 B09408.40;29773 B09408.9;29875 B09408.10;30041 B09408.\
    11;30180 B09408.12;33616 B09408.13;33785 B09408.14;34139 B09408.15;34335 B09408.16;35023 B0940\
    8.41;35116 B09408.42;35315 B09408.43;35427 B09408.44;35797 B09408.45;35845 B09408.46;36059 B09\
    408.47;36117 B09408.48;36181 B09408.25;36233 B09408.26;36300 B09408.27;36362 B09408.28;36480 B\
    09408.29;36552 B09408.30;36613 B09408.31;36663 B09408.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-652037) 16777216, degreeTerms% "07975 1;07976 -\
    1;24834 -1;25041 -1;25420 -1;25562 -1;27909 -1;28059 -1;29309 -1;29622 -1;29773 -1;29875 -1;30\
    041 -1;30180 -1;33616 -1;33785 -1;34139 -1;34335 -1;35023 -1;35116 -1;35315 -1;35427 -1;35797 \
    -1;35845 -1;36059 -1;36117 -1;36181 -1;36233 -1;36300 -1;36362 -1;36480 -1;36552 -1;36613 -1;3\
    6663 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07981 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-675239) 33554432, degreeTerms% "07981 1;07987 -\
    1;17218 -1;17610 -1;19986 -1;20632 -1;20344 -1;20741 -1;23894 -1;24077 -1;25024 -1;25547 -1;28\
    043 -1;29605 -1;29877 -1;30191 -1;33786 -1;34336 -1;25042 -1;25564 -1;28053 -1;29624 -1;29886 \
    -1;30200 -1;33795 -1;34346 -1;35117 -1;35428 -1;35846 -1;36118 -1;36234 -1;36363 -1;36553 -1;3\
    6664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07987 B09408.0;17218 B09408.57;17610 B09408.58;19986 B09408.70;20632 B09408.60;20344 B094\
      08.2;20741 B09408.4;23894 B09408.6;24077 B09408.8;25024 B09408.34;25547 B09408.36;28043 \
      B09408.38;29605 B09408.40;29877 B09408.10;30191 B09408.12;33786 B09408.14;34336 B09408.1\
      6;25042 B09408.71;25564 B09408.52;28053 B09408.72;29624 B09408.56;29886 B09408.18;30200 \
      B09408.20;33795 B09408.22;34346 B09408.24;35117 B09408.42;35428 B09408.44;35846 B09408.4\
      6;36118 B09408.48;36234 B09408.26;36363 B09408.28;36553 B09408.30;36664 B09408.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07981 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1113005) 67108864, degreeTerms% "07981 1;07\
    986 -1;17387 -1;17610 -1;20455 -1;20632 -1;20543 -1;20741 -1;24005 -1;24077 -1;25408 -1;25\
    547 -1;29292 -1;29605 -1;30051 -1;30191 -1;34140 -1;34336 -1;25422 -1;25564 -1;29311 -1;29\
    624 -1;30058 -1;30200 -1;34150 -1;34346 -1;35316 -1;35428 -1;36060 -1;36118 -1;36309 -1;36\
    363 -1;36614 -1;36664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07986 B09408.0;17387 B09408.62;17610 B09408.58;20455 B09408.69;20632 B09408.60;20543 B094\
      08.3;20741 B09408.4;24005 B09408.7;24077 B09408.8;25408 B09408.35;25547 B09408.36;29292 \
      B09408.39;29605 B09408.40;30051 B09408.11;30191 B09408.12;34140 B09408.15;34336 B09408.1\
      6;25422 B09408.51;25564 B09408.52;29311 B09408.55;29624 B09408.56;30058 B09408.19;30200 \
      B09408.20;34150 B09408.23;34346 B09408.24;35316 B09408.43;35428 B09408.44;36060 B09408.4\
      7;36118 B09408.48;36309 B09408.27;36363 B09408.28;36614 B09408.31;36664 B09408.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07981 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2468017) 67108864, degreeTerms% "07981 1;07\
    985 -1;19496 -1;19986 -1;20455 -1;20632 -1;23752 -1;23894 -1;24005 -1;24077 -1;27889 -1;28\
    043 -1;29292 -1;29605 -1;33617 -1;33786 -1;34140 -1;34336 -1;27898 -1;28053 -1;29311 -1;29\
    624 -1;33626 -1;33795 -1;34150 -1;34346 -1;35798 -1;35846 -1;36060 -1;36118 -1;36481 -1;36\
    553 -1;36614 -1;36664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07985 B09408.0;19496 B09408.67;19986 B09408.70;20455 B09408.69;20632 B09408.60;23752 B094\
      08.5;23894 B09408.6;24005 B09408.7;24077 B09408.8;27889 B09408.37;28043 B09408.38;29292 \
      B09408.39;29605 B09408.40;33617 B09408.13;33786 B09408.14;34140 B09408.15;34336 B09408.1\
      6;27898 B09408.53;28053 B09408.72;29311 B09408.55;29624 B09408.56;33626 B09408.21;33795 \
      B09408.22;34150 B09408.23;34346 B09408.24;35798 B09408.45;35846 B09408.46;36060 B09408.4\
      7;36118 B09408.48;36481 B09408.29;36553 B09408.30;36614 B09408.31;36664 B09408.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07981 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1380465) 67108864, degreeTerms% "07981 1;07\
    984 -1;20085 -1;20344 -1;20543 -1;20741 -1;23752 -1;23894 -1;24005 -1;24077 -1;29775 -1;29\
    877 -1;30051 -1;30191 -1;33617 -1;33786 -1;34140 -1;34336 -1;29792 -1;29886 -1;30058 -1;30\
    200 -1;33626 -1;33795 -1;34150 -1;34346 -1;36189 -1;36234 -1;36309 -1;36363 -1;36481 -1;36\
    553 -1;36614 -1;36664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07984 B09408.0;20085 B09408.1;20344 B09408.2;20543 B09408.3;20741 B09408.4;23752 B09408.5;2389\
    4 B09408.6;24005 B09408.7;24077 B09408.8;29775 B09408.9;29877 B09408.10;30051 B09408.11;30191 \
    B09408.12;33617 B09408.13;33786 B09408.14;34140 B09408.15;34336 B09408.16;29792 B09408.17;2988\
    6 B09408.18;30058 B09408.19;30200 B09408.20;33626 B09408.21;33795 B09408.22;34150 B09408.23;34\
    346 B09408.24;36189 B09408.25;36234 B09408.26;36309 B09408.27;36363 B09408.28;36481 B09408.29;\
    36553 B09408.30;36614 B09408.31;36664 B09408.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07981 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1383739) 67108864, degreeTerms% "07981 1;07\
    983 -1;24811 -1;25024 -1;25408 -1;25547 -1;27889 -1;28043 -1;29292 -1;29605 -1;29775 -1;29\
    877 -1;30051 -1;30191 -1;33617 -1;33786 -1;34140 -1;34336 -1;35024 -1;35117 -1;35316 -1;35\
    428 -1;35798 -1;35846 -1;36060 -1;36118 -1;36189 -1;36234 -1;36309 -1;36363 -1;36481 -1;36\
    553 -1;36614 -1;36664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07983 B09408.0;24811 B09408.33;25024 B09408.34;25408 B09408.35;25547 B09408.36;27889 B094\
      08.37;28043 B09408.38;29292 B09408.39;29605 B09408.40;29775 B09408.9;29877 B09408.10;300\
      51 B09408.11;30191 B09408.12;33617 B09408.13;33786 B09408.14;34140 B09408.15;34336 B0940\
      8.16;35024 B09408.41;35117 B09408.42;35316 B09408.43;35428 B09408.44;35798 B09408.45;358\
      46 B09408.46;36060 B09408.47;36118 B09408.48;36189 B09408.25;36234 B09408.26;36309 B0940\
      8.27;36363 B09408.28;36481 B09408.29;36553 B09408.30;36614 B09408.31;36664 B09408.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07981 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-873729) 33554432, degreeTerms% "07981 1;07\
    982 -1;24835 -1;25042 -1;25422 -1;25564 -1;27898 -1;28053 -1;29311 -1;29624 -1;29792 -1;29\
    886 -1;30058 -1;30200 -1;33626 -1;33795 -1;34150 -1;34346 -1;35024 -1;35117 -1;35316 -1;35\
    428 -1;35798 -1;35846 -1;36060 -1;36118 -1;36189 -1;36234 -1;36309 -1;36363 -1;36481 -1;36\
    553 -1;36614 -1;36664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07982 B09408.0;24835 B09408.49;25042 B09408.71;25422 B09408.51;25564 B09408.52;27898 B094\
      08.53;28053 B09408.72;29311 B09408.55;29624 B09408.56;29792 B09408.17;29886 B09408.18;30\
      058 B09408.19;30200 B09408.20;33626 B09408.21;33795 B09408.22;34150 B09408.23;34346 B094\
      08.24;35024 B09408.41;35117 B09408.42;35316 B09408.43;35428 B09408.44;35798 B09408.45;35\
      846 B09408.46;36060 B09408.47;36118 B09408.48;36189 B09408.25;36234 B09408.26;36309 B094\
      08.27;36363 B09408.28;36481 B09408.29;36553 B09408.30;36614 B09408.31;36664 B09408.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07988 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-541617) 33554432, degreeTerms% "07988 1;07993 \
    -1;17219 -1;17611 -1;19987 -1;20633 -1;20345 -1;20742 -1;23895 -1;24078 -1;25028 -2;25550 -2;2\
    8045 -2;29607 -2;29879 -2;30192 -2;33787 -2;34337 -2;35118 -1;35429 -1;35847 -1;36119 -1;3623\
    5 -1;36364 -1;36554 -1;36665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07993 B09408.0;17219 B09408.57;17611 B09408.58;19987 B09408.70;20633 B09408.60;20345 B094\
      08.2;20742 B09408.4;23895 B09408.6;24078 B09408.8;25028 B09408.34;25550 B09408.36;28045 \
      B09408.38;29607 B09408.40;29879 B09408.10;30192 B09408.12;33787 B09408.14;34337 B09408.1\
      6;25028 B09408.50;25550 B09408.52;28045 B09408.72;29607 B09408.56;29879 B09408.18;30192 \
      B09408.20;33787 B09408.22;34337 B09408.24;35118 B09408.42;35429 B09408.44;35847 B09408.4\
      6;36119 B09408.48;36235 B09408.26;36364 B09408.28;36554 B09408.30;36665 B09408.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07988 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-546877) 33554432, degreeTerms% "07988 1;07992 \
    -1;17388 -1;17611 -1;20456 -1;20633 -1;20544 -1;20742 -1;24006 -1;24078 -1;25410 -2;25550 -2;2\
    9294 -2;29607 -2;30052 -2;30192 -2;34141 -2;34337 -2;35317 -1;35429 -1;36061 -1;36119 -1;3631\
    0 -1;36364 -1;36615 -1;36665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07992 B09408.0;17388 B09408.62;17611 B09408.58;20456 B09408.69;20633 B09408.60;20544 B094\
      08.3;20742 B09408.4;24006 B09408.7;24078 B09408.8;25410 B09408.35;25550 B09408.36;29294 \
      B09408.39;29607 B09408.40;30052 B09408.11;30192 B09408.12;34141 B09408.15;34337 B09408.1\
      6;25410 B09408.51;25550 B09408.52;29294 B09408.55;29607 B09408.56;30052 B09408.19;30192 \
      B09408.20;34141 B09408.23;34337 B09408.24;35317 B09408.43;35429 B09408.44;36061 B09408.4\
      7;36119 B09408.48;36310 B09408.27;36364 B09408.28;36615 B09408.31;36665 B09408.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07988 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1320449) 67108864, degreeTerms% "07988 1;0\
    7991 -1;19497 -1;19987 -1;20456 -1;20633 -1;23753 -1;23895 -1;24006 -1;24078 -1;27890 -2;2\
    8045 -2;29294 -2;29607 -2;33618 -2;33787 -2;34141 -2;34337 -2;35799 -1;35847 -1;36061 -1;3\
    6119 -1;36482 -1;36554 -1;36615 -1;36665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07991 B09408.0;19497 B09408.67;19987 B09408.70;20456 B09408.69;20633 B09408.60;23753 B094\
      08.5;23895 B09408.6;24006 B09408.7;24078 B09408.8;27890 B09408.37;28045 B09408.38;29294 \
      B09408.39;29607 B09408.40;33618 B09408.13;33787 B09408.14;34141 B09408.15;34337 B09408.1\
      6;27890 B09408.53;28045 B09408.72;29294 B09408.55;29607 B09408.56;33618 B09408.21;33787 \
      B09408.22;34141 B09408.23;34337 B09408.24;35799 B09408.45;35847 B09408.46;36061 B09408.4\
      7;36119 B09408.48;36482 B09408.29;36554 B09408.30;36615 B09408.31;36665 B09408.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07988 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-924575) 33554432, degreeTerms% "07988 1;07990 \
    -1;20086 -1;20345 -1;20544 -1;20742 -1;23753 -1;23895 -1;24006 -1;24078 -1;29777 -2;29879 -2;3\
    0052 -2;30192 -2;33618 -2;33787 -2;34141 -2;34337 -2;36190 -1;36235 -1;36310 -1;36364 -1;3648\
    2 -1;36554 -1;36615 -1;36665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07990 B09408.0;20086 B09408.1;20345 B09408.2;20544 B09408.3;20742 B09408.4;23753 B09408.5;2389\
    5 B09408.6;24006 B09408.7;24078 B09408.8;29777 B09408.9;29879 B09408.10;30052 B09408.11;30192 \
    B09408.12;33618 B09408.13;33787 B09408.14;34141 B09408.15;34337 B09408.16;29777 B09408.17;2987\
    9 B09408.18;30052 B09408.19;30192 B09408.20;33618 B09408.21;33787 B09408.22;34141 B09408.23;34\
    337 B09408.24;36190 B09408.25;36235 B09408.26;36310 B09408.27;36364 B09408.28;36482 B09408.29;\
    36554 B09408.30;36615 B09408.31;36665 B09408.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07988 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-287505) 16777216, degreeTerms% "07988 1;07\
    989 -1;24814 -1;25028 -1;25410 -1;25550 -1;27890 -1;28045 -1;29294 -1;29607 -1;29777 -1;29\
    879 -1;30052 -1;30192 -1;33618 -1;33787 -1;34141 -1;34337 -1;35025 -1;35118 -1;35317 -1;35\
    429 -1;35799 -1;35847 -1;36061 -1;36119 -1;36190 -1;36235 -1;36310 -1;36364 -1;36482 -1;36\
    554 -1;36615 -1;36665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07989 B09408.68;24814 B09408.33;25028 B09408.34;25410 B09408.35;25550 B09408.36;27890 B09408.3\
    7;28045 B09408.38;29294 B09408.39;29607 B09408.40;29777 B09408.9;29879 B09408.10;30052 B09408.\
    11;30192 B09408.12;33618 B09408.13;33787 B09408.14;34141 B09408.15;34337 B09408.16;35025 B0940\
    8.41;35118 B09408.42;35317 B09408.43;35429 B09408.44;35799 B09408.45;35847 B09408.46;36061 B09\
    408.47;36119 B09408.48;36190 B09408.25;36235 B09408.26;36310 B09408.27;36364 B09408.28;36482 B\
    09408.29;36554 B09408.30;36615 B09408.31;36665 B09408.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09440


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07988 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-287505) 16777216, degreeTerms% "07988 1;07989 -\
    1;24814 -1;25028 -1;25410 -1;25550 -1;27890 -1;28045 -1;29294 -1;29607 -1;29777 -1;29879 -1;30\
    052 -1;30192 -1;33618 -1;33787 -1;34141 -1;34337 -1;35025 -1;35118 -1;35317 -1;35429 -1;35799 \
    -1;35847 -1;36061 -1;36119 -1;36190 -1;36235 -1;36310 -1;36364 -1;36482 -1;36554 -1;36615 -1;3\
    6665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07989 B09408.68;24814 B09408.33;25028 B09408.34;25410 B09408.35;25550 B09408.36;27890 B09408.3\
    7;28045 B09408.38;29294 B09408.39;29607 B09408.40;29777 B09408.9;29879 B09408.10;30052 B09408.\
    11;30192 B09408.12;33618 B09408.13;33787 B09408.14;34141 B09408.15;34337 B09408.16;35025 B0940\
    8.41;35118 B09408.42;35317 B09408.43;35429 B09408.44;35799 B09408.45;35847 B09408.46;36061 B09\
    408.47;36119 B09408.48;36190 B09408.25;36235 B09408.26;36310 B09408.27;36364 B09408.28;36482 B\
    09408.29;36554 B09408.30;36615 B09408.31;36665 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07994 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1064181) 67108864, degreeTerms% "07994 1;08\
    000 -1;17221 -1;17612 -1;19989 -1;20634 -1;20346 -1;20743 -1;23896 -1;24079 -1;25030 -1;25\
    551 -1;28047 -1;29608 -1;29881 -1;30194 -1;33788 -1;34339 -1;25043 -1;25565 -1;28055 -1;29\
    625 -1;29887 -1;30202 -1;33796 -1;34348 -1;35119 -1;35431 -1;35848 -1;36121 -1;36236 -1;36\
    366 -1;36559 -1;36668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08000 B09408.0;17221 B09408.57;17612 B09408.58;19989 B09408.70;20634 B09408.60;20346 B094\
      08.2;20743 B09408.4;23896 B09408.6;24079 B09408.8;25030 B09408.34;25551 B09408.36;28047 \
      B09408.38;29608 B09408.40;29881 B09408.10;30194 B09408.12;33788 B09408.14;34339 B09408.1\
      6;25043 B09408.71;25565 B09408.52;28055 B09408.72;29625 B09408.56;29887 B09408.73;30202 \
      B09408.20;33796 B09408.22;34348 B09408.24;35119 B09408.42;35431 B09408.44;35848 B09408.4\
      6;36121 B09408.48;36236 B09408.26;36366 B09408.28;36559 B09408.30;36668 B09408.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07994 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1668631) 67108864, degreeTerms% "07994 1;07\
    999 -1;17365 -1;17612 -1;20446 -1;20634 -1;20516 -1;20743 -1;23994 -1;24079 -1;25411 -1;25\
    551 -1;29295 -1;29608 -1;30053 -1;30194 -1;34143 -1;34339 -1;25413 -1;25565 -1;29312 -1;29\
    625 -1;30054 -1;30202 -1;34152 -1;34348 -1;35319 -1;35431 -1;36063 -1;36121 -1;36312 -1;36\
    366 -1;36618 -1;36668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07999 B09408.0;17365 B09408.62;17612 B09408.58;20446 B09408.63;20634 B09408.60;20516 B09408.3;\
    20743 B09408.4;23994 B09408.64;24079 B09408.8;25411 B09408.35;25551 B09408.36;29295 B09408.39;\
    29608 B09408.40;30053 B09408.11;30194 B09408.12;34143 B09408.15;34339 B09408.16;25413 B09408.6\
    6;25565 B09408.52;29312 B09408.55;29625 B09408.56;30054 B09408.74;30202 B09408.20;34152 B09408\
    .23;34348 B09408.24;35319 B09408.43;35431 B09408.44;36063 B09408.47;36121 B09408.48;36312 B094\
    08.27;36366 B09408.28;36618 B09408.31;36668 B09408.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07994 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-234087) 33554432, degreeTerms% "07994 1;07998 -\
    1;19478 -1;19989 -1;20446 -1;20634 -1;23754 -1;23896 -1;23994 -1;24079 -1;27892 -1;28047 -1;29\
    295 -1;29608 -1;33619 -1;33788 -1;34143 -1;34339 -1;27900 -1;28055 -1;29312 -1;29625 -1;33627 \
    -1;33796 -1;34152 -1;34348 -1;35800 -1;35848 -1;36063 -1;36121 -1;36487 -1;36559 -1;36618 -1;3\
    6668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07998 B09408.0;19478 B09408.67;19989 B09408.70;20446 B09408.63;20634 B09408.60;23754 B09408.5;\
    23896 B09408.6;23994 B09408.64;24079 B09408.8;27892 B09408.37;28047 B09408.38;29295 B09408.39;\
    29608 B09408.40;33619 B09408.13;33788 B09408.14;34143 B09408.15;34339 B09408.16;27900 B09408.5\
    3;28055 B09408.72;29312 B09408.55;29625 B09408.56;33627 B09408.21;33796 B09408.22;34152 B09408\
    .23;34348 B09408.24;35800 B09408.45;35848 B09408.46;36063 B09408.47;36121 B09408.48;36487 B094\
    08.29;36559 B09408.30;36618 B09408.31;36668 B09408.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07994 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1662537) 16777216, degreeTerms% "07994 1;07\
    997 -1;20087 -1;20346 -1;20516 -1;20743 -1;23754 -1;23896 -1;23994 -1;24079 -1;29779 -1;29\
    881 -1;30053 -1;30194 -1;33619 -1;33788 -1;34143 -1;34339 -1;29794 -1;29887 -1;30054 -1;30\
    202 -1;33627 -1;33796 -1;34152 -1;34348 -1;36191 -1;36236 -1;36312 -1;36366 -1;36487 -1;36\
    559 -1;36618 -1;36668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07997 B09408.0;20087 B09408.1;20346 B09408.2;20516 B09408.3;20743 B09408.4;23754 B09408.5;2389\
    6 B09408.6;23994 B09408.64;24079 B09408.8;29779 B09408.9;29881 B09408.10;30053 B09408.11;3019\
    4 B09408.12;33619 B09408.13;33788 B09408.14;34143 B09408.15;34339 B09408.16;29794 B09408.17;29\
    887 B09408.73;30054 B09408.74;30202 B09408.20;33627 B09408.21;33796 B09408.22;34152 B09408.23;\
    34348 B09408.24;36191 B09408.25;36236 B09408.26;36312 B09408.27;36366 B09408.28;36487 B09408.2\
    9;36559 B09408.30;36618 B09408.31;36668 B09408.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07994 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5742121) 67108864, degreeTerms% "07994 1;07\
    996 -1;24816 -1;25030 -1;25411 -1;25551 -1;27892 -1;28047 -1;29295 -1;29608 -1;29779 -1;29\
    881 -1;30053 -1;30194 -1;33619 -1;33788 -1;34143 -1;34339 -1;35026 -1;35119 -1;35319 -1;35\
    431 -1;35800 -1;35848 -1;36063 -1;36121 -1;36191 -1;36236 -1;36312 -1;36366 -1;36487 -1;36\
    559 -1;36618 -1;36668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07996 B09408.0;24816 B09408.33;25030 B09408.34;25411 B09408.35;25551 B09408.36;27892 B094\
      08.37;28047 B09408.38;29295 B09408.39;29608 B09408.40;29779 B09408.9;29881 B09408.10;300\
      53 B09408.11;30194 B09408.12;33619 B09408.13;33788 B09408.14;34143 B09408.15;34339 B0940\
      8.16;35026 B09408.41;35119 B09408.42;35319 B09408.43;35431 B09408.44;35800 B09408.45;358\
      48 B09408.46;36063 B09408.47;36121 B09408.48;36191 B09408.25;36236 B09408.26;36312 B0940\
      8.27;36366 B09408.28;36487 B09408.29;36559 B09408.30;36618 B09408.31;36668 B09408.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07994 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-854535) 8388608, degreeTerms% "07994 1;0799\
    5 -1;24837 -1;25043 -1;25413 -1;25565 -1;27900 -1;28055 -1;29312 -1;29625 -1;29794 -1;2988\
    7 -1;30054 -1;30202 -1;33627 -1;33796 -1;34152 -1;34348 -1;35026 -1;35119 -1;35319 -1;3543\
    1 -1;35800 -1;35848 -1;36063 -1;36121 -1;36191 -1;36236 -1;36312 -1;36366 -1;36487 -1;3655\
    9 -1;36618 -1;36668 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07995 B09408.0;24837 B09408.49;25043 B09408.71;25413 B09408.66;25565 B09408.52;27900 B094\
      08.53;28055 B09408.72;29312 B09408.55;29625 B09408.56;29794 B09408.17;29887 B09408.73;30\
      054 B09408.74;30202 B09408.20;33627 B09408.21;33796 B09408.22;34152 B09408.23;34348 B094\
      08.24;35026 B09408.41;35119 B09408.42;35319 B09408.43;35431 B09408.44;35800 B09408.45;35\
      848 B09408.46;36063 B09408.47;36121 B09408.48;36191 B09408.25;36236 B09408.26;36312 B094\
      08.27;36366 B09408.28;36487 B09408.29;36559 B09408.30;36618 B09408.31;36668 B09408.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08001 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-348715) 16777216, degreeTerms% "08001 1;08007 -\
    1;17222 -1;17613 -1;19991 -1;20636 -1;20347 -1;20744 -1;23897 -1;24080 -1;25029 -1;25552 -1;28\
    050 -1;29610 -1;29880 -1;30195 -1;33789 -1;34340 -1;25044 -1;25567 -1;28059 -1;29628 -1;29888 \
    -1;30204 -1;33798 -1;34350 -1;35120 -1;35432 -1;35849 -1;36122 -1;36237 -1;36367 -1;36560 -1;3\
    6669 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08007 B09408.0;17222 B09408.57;17613 B09408.58;19991 B09408.70;20636 B09408.60;20347 B094\
      08.2;20744 B09408.4;23897 B09408.6;24080 B09408.8;25029 B09408.34;25552 B09408.36;28050 \
      B09408.38;29610 B09408.40;29880 B09408.10;30195 B09408.12;33789 B09408.14;34340 B09408.1\
      6;25044 B09408.71;25567 B09408.52;28059 B09408.72;29628 B09408.56;29888 B09408.18;30204 \
      B09408.20;33798 B09408.22;34350 B09408.24;35120 B09408.42;35432 B09408.44;35849 B09408.4\
      6;36122 B09408.48;36237 B09408.26;36367 B09408.28;36560 B09408.30;36669 B09408.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08001 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3044269) 67108864, degreeTerms% "08001 1;08\
    006 -1;17372 -1;17613 -1;20457 -1;20636 -1;20530 -1;20744 -1;24007 -1;24080 -1;25402 -1;25\
    552 -1;29297 -1;29610 -1;30045 -1;30195 -1;34144 -1;34340 -1;25423 -1;25567 -1;29315 -1;29\
    628 -1;30059 -1;30204 -1;34154 -1;34350 -1;35320 -1;35432 -1;36064 -1;36122 -1;36313 -1;36\
    367 -1;36619 -1;36669 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08006 B09408.0;17372 B09408.62;17613 B09408.58;20457 B09408.69;20636 B09408.60;20530 B094\
      08.3;20744 B09408.4;24007 B09408.7;24080 B09408.8;25402 B09408.65;25552 B09408.36;29297 \
      B09408.39;29610 B09408.40;30045 B09408.75;30195 B09408.12;34144 B09408.15;34340 B09408.1\
      6;25423 B09408.51;25567 B09408.52;29315 B09408.55;29628 B09408.56;30059 B09408.19;30204 \
      B09408.20;34154 B09408.23;34350 B09408.24;35320 B09408.43;35432 B09408.44;36064 B09408.4\
      7;36122 B09408.48;36313 B09408.27;36367 B09408.28;36619 B09408.31;36669 B09408.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08001 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2072067) 33554432, degreeTerms% "08001 1;08\
    005 -1;19499 -1;19991 -1;20457 -1;20636 -1;23755 -1;23897 -1;24007 -1;24080 -1;27895 -1;28\
    050 -1;29297 -1;29610 -1;33620 -1;33789 -1;34144 -1;34340 -1;27904 -1;28059 -1;29315 -1;29\
    628 -1;33629 -1;33798 -1;34154 -1;34350 -1;35801 -1;35849 -1;36064 -1;36122 -1;36488 -1;36\
    560 -1;36619 -1;36669 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08005 B09408.0;19499 B09408.67;19991 B09408.70;20457 B09408.69;20636 B09408.60;23755 B094\
      08.5;23897 B09408.6;24007 B09408.7;24080 B09408.8;27895 B09408.37;28050 B09408.38;29297 \
      B09408.39;29610 B09408.40;33620 B09408.13;33789 B09408.14;34144 B09408.15;34340 B09408.1\
      6;27904 B09408.53;28059 B09408.72;29315 B09408.55;29628 B09408.56;33629 B09408.21;33798 \
      B09408.22;34154 B09408.23;34350 B09408.24;35801 B09408.45;35849 B09408.46;36064 B09408.4\
      7;36122 B09408.48;36488 B09408.29;36560 B09408.30;36619 B09408.31;36669 B09408.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08001 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2751327) 33554432, degreeTerms% "08001 1;0\
    8004 -1;20088 -1;20347 -1;20530 -1;20744 -1;23755 -1;23897 -1;24007 -1;24080 -1;29778 -1;2\
    9880 -1;30045 -1;30195 -1;33620 -1;33789 -1;34144 -1;34340 -1;29795 -1;29888 -1;30059 -1;3\
    0204 -1;33629 -1;33798 -1;34154 -1;34350 -1;36192 -1;36237 -1;36313 -1;36367 -1;36488 -1;3\
    6560 -1;36619 -1;36669 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08004 B09408.0;20088 B09408.1;20347 B09408.2;20530 B09408.3;20744 B09408.4;23755 B09408.5;2389\
    7 B09408.6;24007 B09408.7;24080 B09408.8;29778 B09408.9;29880 B09408.10;30045 B09408.75;30195 \
    B09408.12;33620 B09408.13;33789 B09408.14;34144 B09408.15;34340 B09408.16;29795 B09408.17;2988\
    8 B09408.18;30059 B09408.19;30204 B09408.20;33629 B09408.21;33798 B09408.22;34154 B09408.23;34\
    350 B09408.24;36192 B09408.25;36237 B09408.26;36313 B09408.27;36367 B09408.28;36488 B09408.29;\
    36560 B09408.30;36619 B09408.31;36669 B09408.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08001 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-437873) 8388608, degreeTerms% "08001 1;08003 -\
    1;24815 -1;25029 -1;25402 -1;25552 -1;27895 -1;28050 -1;29297 -1;29610 -1;29778 -1;29880 -1;30\
    045 -1;30195 -1;33620 -1;33789 -1;34144 -1;34340 -1;35027 -1;35120 -1;35320 -1;35432 -1;35801 \
    -1;35849 -1;36064 -1;36122 -1;36192 -1;36237 -1;36313 -1;36367 -1;36488 -1;36560 -1;36619 -1;3\
    6669 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08003 B09408.0;24815 B09408.33;25029 B09408.34;25402 B09408.65;25552 B09408.36;27895 B094\
      08.37;28050 B09408.38;29297 B09408.39;29610 B09408.40;29778 B09408.9;29880 B09408.10;300\
      45 B09408.75;30195 B09408.12;33620 B09408.13;33789 B09408.14;34144 B09408.15;34340 B0940\
      8.16;35027 B09408.41;35120 B09408.42;35320 B09408.43;35432 B09408.44;35801 B09408.45;358\
      49 B09408.46;36064 B09408.47;36122 B09408.48;36192 B09408.25;36237 B09408.26;36313 B0940\
      8.27;36367 B09408.28;36488 B09408.29;36560 B09408.30;36619 B09408.31;36669 B09408.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08001 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4174295) 67108864, degreeTerms% "08001 1;0\
    8002 -1;24838 -1;25044 -1;25423 -1;25567 -1;27904 -1;28059 -1;29315 -1;29628 -1;29795 -1;2\
    9888 -1;30059 -1;30204 -1;33629 -1;33798 -1;34154 -1;34350 -1;35027 -1;35120 -1;35320 -1;3\
    5432 -1;35801 -1;35849 -1;36064 -1;36122 -1;36192 -1;36237 -1;36313 -1;36367 -1;36488 -1;3\
    6560 -1;36619 -1;36669 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08002 B09408.0;24838 B09408.49;25044 B09408.71;25423 B09408.51;25567 B09408.52;27904 B094\
      08.53;28059 B09408.72;29315 B09408.55;29628 B09408.56;29795 B09408.17;29888 B09408.18;30\
      059 B09408.19;30204 B09408.20;33629 B09408.21;33798 B09408.22;34154 B09408.23;34350 B094\
      08.24;35027 B09408.41;35120 B09408.42;35320 B09408.43;35432 B09408.44;35801 B09408.45;35\
      849 B09408.46;36064 B09408.47;36122 B09408.48;36192 B09408.25;36237 B09408.26;36313 B094\
      08.27;36367 B09408.28;36488 B09408.29;36560 B09408.30;36619 B09408.31;36669 B09408.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08008 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1140875) 67108864, degreeTerms% "08008 1;0\
    8014 -1;17223 -1;17614 -1;19992 -1;20637 -1;20348 -1;20745 -1;23898 -1;24081 -1;25031 -1;2\
    5554 -1;28051 -1;29611 -1;29882 -1;30196 -1;33790 -1;34341 -1;25043 -1;25566 -1;28058 -1;2\
    9627 -1;29887 -1;30203 -1;33797 -1;34349 -1;35121 -1;35433 -1;35850 -1;36123 -1;36238 -1;3\
    6368 -1;36561 -1;36670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08014 B09408.0;17223 B09408.57;17614 B09408.58;19992 B09408.70;20637 B09408.60;20348 B094\
      08.2;20745 B09408.4;23898 B09408.6;24081 B09408.8;25031 B09408.34;25554 B09408.36;28051 \
      B09408.38;29611 B09408.40;29882 B09408.10;30196 B09408.12;33790 B09408.14;34341 B09408.1\
      6;25043 B09408.50;25566 B09408.52;28058 B09408.72;29627 B09408.56;29887 B09408.18;30203 \
      B09408.20;33797 B09408.22;34349 B09408.24;35121 B09408.42;35433 B09408.44;35850 B09408.4\
      6;36123 B09408.48;36238 B09408.26;36368 B09408.28;36561 B09408.30;36670 B09408.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08008 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-833707) 33554432, degreeTerms% "08008 1;08\
    013 -1;17373 -1;17614 -1;20458 -1;20637 -1;20531 -1;20745 -1;24008 -1;24081 -1;25413 -1;25\
    554 -1;29298 -1;29611 -1;30054 -1;30196 -1;34145 -1;34341 -1;25405 -1;25566 -1;29314 -1;29\
    627 -1;30047 -1;30203 -1;34153 -1;34349 -1;35321 -1;35433 -1;36065 -1;36123 -1;36314 -1;36\
    368 -1;36620 -1;36670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08013 B09408.0;17373 B09408.76;17614 B09408.58;20458 B09408.69;20637 B09408.60;20531 B094\
      08.77;20745 B09408.4;24008 B09408.7;24081 B09408.8;25413 B09408.35;25554 B09408.36;2929\
      8 B09408.39;29611 B09408.40;30054 B09408.11;30196 B09408.12;34145 B09408.15;34341 B09408\
      .16;25405 B09408.66;25566 B09408.52;29314 B09408.55;29627 B09408.56;30047 B09408.74;3020\
      3 B09408.20;34153 B09408.23;34349 B09408.24;35321 B09408.43;35433 B09408.44;36065 B09408\
      .47;36123 B09408.48;36314 B09408.27;36368 B09408.28;36620 B09408.31;36670 B09408.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08008 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1157779) 33554432, degreeTerms% "08008 1;0\
    8012 -1;19500 -1;19992 -1;20458 -1;20637 -1;23756 -1;23898 -1;24008 -1;24081 -1;27896 -1;2\
    8051 -1;29298 -1;29611 -1;33621 -1;33790 -1;34145 -1;34341 -1;27903 -1;28058 -1;29314 -1;2\
    9627 -1;33628 -1;33797 -1;34153 -1;34349 -1;35802 -1;35850 -1;36065 -1;36123 -1;36489 -1;3\
    6561 -1;36620 -1;36670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08012 B09408.0;19500 B09408.67;19992 B09408.70;20458 B09408.69;20637 B09408.60;23756 B094\
      08.5;23898 B09408.6;24008 B09408.7;24081 B09408.8;27896 B09408.37;28051 B09408.38;29298 \
      B09408.39;29611 B09408.40;33621 B09408.13;33790 B09408.14;34145 B09408.15;34341 B09408.1\
      6;27903 B09408.53;28058 B09408.72;29314 B09408.55;29627 B09408.56;33628 B09408.21;33797 \
      B09408.22;34153 B09408.23;34349 B09408.24;35802 B09408.45;35850 B09408.46;36065 B09408.4\
      7;36123 B09408.48;36489 B09408.29;36561 B09408.30;36620 B09408.31;36670 B09408.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09456


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08008 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1904213) 33554432, degreeTerms% "08008 1;08\
    011 -1;20089 -1;20348 -1;20531 -1;20745 -1;23756 -1;23898 -1;24008 -1;24081 -1;29780 -1;29\
    882 -1;30054 -1;30196 -1;33621 -1;33790 -1;34145 -1;34341 -1;29793 -1;29887 -1;30047 -1;30\
    203 -1;33628 -1;33797 -1;34153 -1;34349 -1;36193 -1;36238 -1;36314 -1;36368 -1;36489 -1;36\
    561 -1;36620 -1;36670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08011 B09408.0;20089 B09408.1;20348 B09408.2;20531 B09408.77;20745 B09408.4;23756 B09408.5;238\
    98 B09408.6;24008 B09408.7;24081 B09408.8;29780 B09408.9;29882 B09408.10;30054 B09408.11;3019\
    6 B09408.12;33621 B09408.13;33790 B09408.14;34145 B09408.15;34341 B09408.16;29793 B09408.17;29\
    887 B09408.18;30047 B09408.74;30203 B09408.20;33628 B09408.21;33797 B09408.22;34153 B09408.23;\
    34349 B09408.24;36193 B09408.25;36238 B09408.26;36314 B09408.27;36368 B09408.28;36489 B09408.2\
    9;36561 B09408.30;36620 B09408.31;36670 B09408.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08008 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-115723) 4194304, degreeTerms% "08008 1;0801\
    0 -1;24817 -1;25031 -1;25413 -1;25554 -1;27896 -1;28051 -1;29298 -1;29611 -1;29780 -1;2988\
    2 -1;30054 -1;30196 -1;33621 -1;33790 -1;34145 -1;34341 -1;35028 -1;35121 -1;35321 -1;3543\
    3 -1;35802 -1;35850 -1;36065 -1;36123 -1;36193 -1;36238 -1;36314 -1;36368 -1;36489 -1;3656\
    1 -1;36620 -1;36670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08010 B09408.0;24817 B09408.33;25031 B09408.34;25413 B09408.35;25554 B09408.36;27896 B094\
      08.37;28051 B09408.38;29298 B09408.39;29611 B09408.40;29780 B09408.9;29882 B09408.10;300\
      54 B09408.11;30196 B09408.12;33621 B09408.13;33790 B09408.14;34145 B09408.15;34341 B0940\
      8.16;35028 B09408.41;35121 B09408.42;35321 B09408.43;35433 B09408.44;35802 B09408.45;358\
      50 B09408.46;36065 B09408.47;36123 B09408.48;36193 B09408.25;36238 B09408.26;36314 B0940\
      8.27;36368 B09408.28;36489 B09408.29;36561 B09408.30;36620 B09408.31;36670 B09408.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08008 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-266259) 4194304, degreeTerms% "08008 1;0800\
    9 -1;24836 -1;25043 -1;25405 -1;25566 -1;27903 -1;28058 -1;29314 -1;29627 -1;29793 -1;2988\
    7 -1;30047 -1;30203 -1;33628 -1;33797 -1;34153 -1;34349 -1;35028 -1;35121 -1;35321 -1;3543\
    3 -1;35802 -1;35850 -1;36065 -1;36123 -1;36193 -1;36238 -1;36314 -1;36368 -1;36489 -1;3656\
    1 -1;36620 -1;36670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08009 B09408.0;24836 B09408.49;25043 B09408.50;25405 B09408.66;25566 B09408.52;27903 B094\
      08.53;28058 B09408.72;29314 B09408.55;29627 B09408.56;29793 B09408.17;29887 B09408.18;30\
      047 B09408.74;30203 B09408.20;33628 B09408.21;33797 B09408.22;34153 B09408.23;34349 B094\
      08.24;35028 B09408.41;35121 B09408.42;35321 B09408.43;35433 B09408.44;35802 B09408.45;35\
      850 B09408.46;36065 B09408.47;36123 B09408.48;36193 B09408.25;36238 B09408.26;36314 B094\
      08.27;36368 B09408.28;36489 B09408.29;36561 B09408.30;36620 B09408.31;36670 B09408.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08015 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-249837) 16777216, degreeTerms% "08015 1;08021 -\
    1;17224 -1;17615 -1;19990 -1;20639 -1;20349 -1;20746 -1;23899 -1;24083 -1;25033 -1;25555 -1;28\
    049 -1;29613 -1;29884 -1;30199 -1;33794 -1;34345 -1;25045 -1;25568 -1;28057 -1;29630 -1;29890 \
    -1;30207 -1;33802 -1;34354 -1;35124 -1;35436 -1;35851 -1;36124 -1;36239 -1;36369 -1;36562 -1;3\
    6671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08021 B09408.0;17224 B09408.57;17615 B09408.58;19990 B09408.70;20639 B09408.60;20349 B094\
      08.2;20746 B09408.4;23899 B09408.6;24083 B09408.8;25033 B09408.34;25555 B09408.36;28049 \
      B09408.38;29613 B09408.40;29884 B09408.10;30199 B09408.12;33794 B09408.14;34345 B09408.1\
      6;25045 B09408.71;25568 B09408.52;28057 B09408.72;29630 B09408.56;29890 B09408.18;30207 \
      B09408.20;33802 B09408.22;34354 B09408.24;35124 B09408.42;35436 B09408.44;35851 B09408.4\
      6;36124 B09408.48;36239 B09408.26;36369 B09408.28;36562 B09408.30;36671 B09408.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08015 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-243815) 8388608, degreeTerms% "08015 1;0802\
    0 -1;17389 -1;17615 -1;20460 -1;20639 -1;20545 -1;20746 -1;24010 -1;24083 -1;25414 -1;2555\
    5 -1;29300 -1;29613 -1;30057 -1;30199 -1;34149 -1;34345 -1;25424 -1;25568 -1;29317 -1;2963\
    0 -1;30062 -1;30207 -1;34158 -1;34354 -1;35324 -1;35436 -1;36069 -1;36124 -1;36318 -1;3636\
    9 -1;36621 -1;36671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08020 B09408.0;17389 B09408.62;17615 B09408.58;20460 B09408.69;20639 B09408.60;20545 B094\
      08.3;20746 B09408.4;24010 B09408.7;24083 B09408.8;25414 B09408.35;25555 B09408.36;29300 \
      B09408.39;29613 B09408.40;30057 B09408.11;30199 B09408.12;34149 B09408.15;34345 B09408.1\
      6;25424 B09408.51;25568 B09408.52;29317 B09408.55;29630 B09408.56;30062 B09408.19;30207 \
      B09408.20;34158 B09408.23;34354 B09408.24;35324 B09408.43;35436 B09408.44;36069 B09408.4\
      7;36124 B09408.48;36318 B09408.27;36369 B09408.28;36621 B09408.31;36671 B09408.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08015 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-874921) 33554432, degreeTerms% "08015 1;08019 -\
    1;19484 -1;19990 -1;20460 -1;20639 -1;23757 -1;23899 -1;24010 -1;24083 -1;27894 -1;28049 -1;29\
    300 -1;29613 -1;33625 -1;33794 -1;34149 -1;34345 -1;27902 -1;28057 -1;29317 -1;29630 -1;33633 \
    -1;33802 -1;34158 -1;34354 -1;35806 -1;35851 -1;36069 -1;36124 -1;36490 -1;36562 -1;36621 -1;3\
    6671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08019 B09408.0;19484 B09408.67;19990 B09408.70;20460 B09408.69;20639 B09408.60;23757 B094\
      08.5;23899 B09408.6;24010 B09408.7;24083 B09408.8;27894 B09408.37;28049 B09408.38;29300 \
      B09408.39;29613 B09408.40;33625 B09408.13;33794 B09408.14;34149 B09408.15;34345 B09408.1\
      6;27902 B09408.53;28057 B09408.72;29317 B09408.55;29630 B09408.56;33633 B09408.21;33802 \
      B09408.22;34158 B09408.23;34354 B09408.24;35806 B09408.45;35851 B09408.46;36069 B09408.4\
      7;36124 B09408.48;36490 B09408.29;36562 B09408.30;36621 B09408.31;36671 B09408.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08015 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1318755) 33554432, degreeTerms% "08015 1;08\
    018 -1;20090 -1;20349 -1;20545 -1;20746 -1;23757 -1;23899 -1;24010 -1;24083 -1;29782 -1;29\
    884 -1;30057 -1;30199 -1;33625 -1;33794 -1;34149 -1;34345 -1;29797 -1;29890 -1;30062 -1;30\
    207 -1;33633 -1;33802 -1;34158 -1;34354 -1;36197 -1;36239 -1;36318 -1;36369 -1;36490 -1;36\
    562 -1;36621 -1;36671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08018 B09408.0;20090 B09408.1;20349 B09408.2;20545 B09408.3;20746 B09408.4;23757 B09408.5;2389\
    9 B09408.6;24010 B09408.7;24083 B09408.8;29782 B09408.9;29884 B09408.10;30057 B09408.11;30199 \
    B09408.12;33625 B09408.13;33794 B09408.14;34149 B09408.15;34345 B09408.16;29797 B09408.17;2989\
    0 B09408.18;30062 B09408.19;30207 B09408.20;33633 B09408.21;33802 B09408.22;34158 B09408.23;34\
    354 B09408.24;36197 B09408.25;36239 B09408.26;36318 B09408.27;36369 B09408.28;36490 B09408.29;\
    36562 B09408.30;36621 B09408.31;36671 B09408.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08015 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2911459) 67108864, degreeTerms% "08015 1;08\
    017 -1;24819 -1;25033 -1;25414 -1;25555 -1;27894 -1;28049 -1;29300 -1;29613 -1;29782 -1;29\
    884 -1;30057 -1;30199 -1;33625 -1;33794 -1;34149 -1;34345 -1;35031 -1;35124 -1;35324 -1;35\
    436 -1;35806 -1;35851 -1;36069 -1;36124 -1;36197 -1;36239 -1;36318 -1;36369 -1;36490 -1;36\
    562 -1;36621 -1;36671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08017 B09408.0;24819 B09408.33;25033 B09408.34;25414 B09408.35;25555 B09408.36;27894 B094\
      08.37;28049 B09408.38;29300 B09408.39;29613 B09408.40;29782 B09408.9;29884 B09408.10;300\
      57 B09408.11;30199 B09408.12;33625 B09408.13;33794 B09408.14;34149 B09408.15;34345 B0940\
      8.16;35031 B09408.41;35124 B09408.42;35324 B09408.43;35436 B09408.44;35806 B09408.45;358\
      51 B09408.46;36069 B09408.47;36124 B09408.48;36197 B09408.25;36239 B09408.26;36318 B0940\
      8.27;36369 B09408.28;36490 B09408.29;36562 B09408.30;36621 B09408.31;36671 B09408.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08015 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-540783) 16777216, degreeTerms% "08015 1;08016 -\
    1;24840 -1;25045 -1;25424 -1;25568 -1;27902 -1;28057 -1;29317 -1;29630 -1;29797 -1;29890 -1;30\
    062 -1;30207 -1;33633 -1;33802 -1;34158 -1;34354 -1;35031 -1;35124 -1;35324 -1;35436 -1;35806 \
    -1;35851 -1;36069 -1;36124 -1;36197 -1;36239 -1;36318 -1;36369 -1;36490 -1;36562 -1;36621 -1;3\
    6671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08016 B09408.0;24840 B09408.49;25045 B09408.71;25424 B09408.51;25568 B09408.52;27902 B094\
      08.53;28057 B09408.72;29317 B09408.55;29630 B09408.56;29797 B09408.17;29890 B09408.18;30\
      062 B09408.19;30207 B09408.20;33633 B09408.21;33802 B09408.22;34158 B09408.23;34354 B094\
      08.24;35031 B09408.41;35124 B09408.42;35324 B09408.43;35436 B09408.44;35806 B09408.45;35\
      851 B09408.46;36069 B09408.47;36124 B09408.48;36197 B09408.25;36239 B09408.26;36318 B094\
      08.27;36369 B09408.28;36490 B09408.29;36562 B09408.30;36621 B09408.31;36671 B09408.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08022 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1641393) 67108864, degreeTerms% "08022 1;08027 \
    -1;17229 -1;17616 -1;19993 -1;20640 -1;20351 -1;20747 -1;23901 -1;24084 -1;25046 -2;25570 -2;2\
    8061 -2;29632 -2;29891 -2;30215 -2;33803 -2;34363 -2;35125 -1;35442 -1;35852 -1;36129 -1;3624\
    0 -1;36374 -1;36580 -1;36672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08027 B09408.0;17229 B09408.57;17616 B09408.58;19993 B09408.59;20640 B09408.60;20351 B094\
      08.2;20747 B09408.4;23901 B09408.6;24084 B09408.8;25046 B09408.78;25570 B09408.36;28061 \
      B09408.61;29632 B09408.40;29891 B09408.79;30215 B09408.12;33803 B09408.14;34363 B09408.1\
      6;25046 B09408.71;25570 B09408.52;28061 B09408.54;29632 B09408.56;29891 B09408.73;30215 \
      B09408.20;33803 B09408.22;34363 B09408.24;35125 B09408.42;35442 B09408.44;35852 B09408.4\
      6;36129 B09408.48;36240 B09408.26;36374 B09408.28;36580 B09408.30;36672 B09408.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08022 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1511889) 67108864, degreeTerms% "08022 1;0\
    8026 -1;17360 -1;17616 -1;20441 -1;20640 -1;20511 -1;20747 -1;23989 -1;24084 -1;25408 -2;2\
    5570 -2;29319 -2;29632 -2;30051 -2;30215 -2;34167 -2;34363 -2;35330 -1;35442 -1;36076 -1;3\
    6129 -1;36325 -1;36374 -1;36622 -1;36672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08026 B09408.0;17360 B09408.62;17616 B09408.58;20441 B09408.63;20640 B09408.60;20511 B09408.3;\
    20747 B09408.4;23989 B09408.64;24084 B09408.8;25408 B09408.65;25570 B09408.36;29319 B09408.39;\
    29632 B09408.40;30051 B09408.75;30215 B09408.12;34167 B09408.15;34363 B09408.16;25408 B09408.6\
    6;25570 B09408.52;29319 B09408.55;29632 B09408.56;30051 B09408.74;30215 B09408.20;34167 B09408\
    .23;34363 B09408.24;35330 B09408.43;35442 B09408.44;36076 B09408.47;36129 B09408.48;36325 B094\
    08.27;36374 B09408.28;36622 B09408.31;36672 B09408.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08022 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1669459) 67108864, degreeTerms% "08022 1;0\
    8025 -1;19474 -1;19993 -1;20441 -1;20640 -1;23760 -1;23901 -1;23989 -1;24084 -1;27913 -2;2\
    8061 -2;29319 -2;29632 -2;33634 -2;33803 -2;34167 -2;34363 -2;35807 -1;35852 -1;36076 -1;3\
    6129 -1;36508 -1;36580 -1;36622 -1;36672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08025 B09408.0;19474 B09408.67;19993 B09408.59;20441 B09408.63;20640 B09408.60;23760 B09408.5;\
    23901 B09408.6;23989 B09408.64;24084 B09408.8;27913 B09408.37;28061 B09408.61;29319 B09408.39;\
    29632 B09408.40;33634 B09408.13;33803 B09408.14;34167 B09408.15;34363 B09408.16;27913 B09408.5\
    3;28061 B09408.54;29319 B09408.55;29632 B09408.56;33634 B09408.21;33803 B09408.22;34167 B09408\
    .23;34363 B09408.24;35807 B09408.45;35852 B09408.46;36076 B09408.47;36129 B09408.48;36508 B094\
    08.29;36580 B09408.30;36622 B09408.31;36672 B09408.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08022 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1461797) 67108864, degreeTerms% "08022 1;0\
    8024 -1;20092 -1;20351 -1;20511 -1;20747 -1;23760 -1;23901 -1;23989 -1;24084 -1;29805 -2;2\
    9891 -2;30051 -2;30215 -2;33634 -2;33803 -2;34167 -2;34363 -2;36198 -1;36240 -1;36325 -1;3\
    6374 -1;36508 -1;36580 -1;36622 -1;36672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08024 B09408.0;20092 B09408.1;20351 B09408.2;20511 B09408.3;20747 B09408.4;23760 B09408.5;2390\
    1 B09408.6;23989 B09408.64;24084 B09408.8;29805 B09408.9;29891 B09408.79;30051 B09408.75;3021\
    5 B09408.12;33634 B09408.13;33803 B09408.14;34167 B09408.15;34363 B09408.16;29805 B09408.17;29\
    891 B09408.73;30051 B09408.74;30215 B09408.20;33634 B09408.21;33803 B09408.22;34167 B09408.23;\
    34363 B09408.24;36198 B09408.25;36240 B09408.26;36325 B09408.27;36374 B09408.28;36508 B09408.2\
    9;36580 B09408.30;36622 B09408.31;36672 B09408.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08022 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-70015) 4194304, degreeTerms% "08022 1;0802\
    3 -1;24846 -1;25046 -1;25408 -1;25570 -1;27913 -1;28061 -1;29319 -1;29632 -1;29805 -1;2989\
    1 -1;30051 -1;30215 -1;33634 -1;33803 -1;34167 -1;34363 -1;35032 -1;35125 -1;35330 -1;3544\
    2 -1;35807 -1;35852 -1;36076 -1;36129 -1;36198 -1;36240 -1;36325 -1;36374 -1;36508 -1;3658\
    0 -1;36622 -1;36672 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08023 B09408.68;24846 B09408.33;25046 B09408.78;25408 B09408.65;25570 B09408.36;27913 B09408.3\
    7;28061 B09408.61;29319 B09408.39;29632 B09408.40;29805 B09408.9;29891 B09408.79;30051 B09408.\
    75;30215 B09408.12;33634 B09408.13;33803 B09408.14;34167 B09408.15;34363 B09408.16;35032 B0940\
    8.41;35125 B09408.42;35330 B09408.43;35442 B09408.44;35807 B09408.45;35852 B09408.46;36076 B09\
    408.47;36129 B09408.48;36198 B09408.25;36240 B09408.26;36325 B09408.27;36374 B09408.28;36508 B\
    09408.29;36580 B09408.30;36622 B09408.31;36672 B09408.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-70015) 4194304, degreeTerms% "08022 1;0802\
    3 -1;24846 -1;25046 -1;25408 -1;25570 -1;27913 -1;28061 -1;29319 -1;29632 -1;29805 -1;2989\
    1 -1;30051 -1;30215 -1;33634 -1;33803 -1;34167 -1;34363 -1;35032 -1;35125 -1;35330 -1;3544\
    2 -1;35807 -1;35852 -1;36076 -1;36129 -1;36198 -1;36240 -1;36325 -1;36374 -1;36508 -1;3658\
    0 -1;36622 -1;36672 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨959, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08028 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-29893) 524288, degreeTerms% "08028 1;0803\
    4 -1;17230 -1;17617 -1;19994 -1;20642 -1;20352 -1;20749 -1;23902 -1;24086 -1;25047 -1;2557\
    1 -1;28062 -1;29634 -1;29892 -1;30216 -1;33804 -1;34364 -1;25048 -1;25572 -1;28063 -1;2963\
    5 -1;29893 -1;30217 -1;33805 -1;34365 -1;35126 -1;35443 -1;35853 -1;36130 -1;36241 -1;3637\
    5 -1;36581 -1;36673 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08034 B09408.0;17230 B09408.57;17617 B09408.58;19994 B09408.59;20642 B09408.60;20352 B094\
      08.2;20749 B09408.4;23902 B09408.6;24086 B09408.8;25047 B09408.78;25571 B09408.36;28062 \
      B09408.61;29634 B09408.40;29892 B09408.10;30216 B09408.12;33804 B09408.14;34364 B09408.1\
      6;25048 B09408.71;25572 B09408.52;28063 B09408.54;29635 B09408.56;29893 B09408.73;30217 \
      B09408.20;33805 B09408.22;34365 B09408.24;35126 B09408.42;35443 B09408.44;35853 B09408.4\
      6;36130 B09408.48;36241 B09408.26;36375 B09408.28;36581 B09408.30;36673 B09408.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09456
end
end
