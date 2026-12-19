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
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069

public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P070

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0200 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12800


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10766 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-221283) 16777216, degreeTerms% "10766 1;10769 -\
    1;26469 -1;27378 -1;29040 -1;29576 -1;29054 -1;29591 -1;31853 -1;31996 -1;37132 -1;37444 -1;37\
    646 -1;37757 -1;39351 -1;39703 -1;40102 -1;40271 -1;37165 -1;37457 -1;39366 -1;39719 -1;37661 \
    -1;37770 -1;40118 -1;40286 -1;42232 -1;42292 -1;42570 -1;42690 -1;42585 -1;42705 -1;42796 -1;4\
    2843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10769 B12672.80;26469 B12672.137;27378 B12672.145;29040 B12672.150;29576 B12672.86;29054 \
      B12672.130;29591 B12672.87;31853 B12672.116;31996 B12672.88;37132 B12672.138;37444 B1267\
      2.146;37646 B12672.152;37757 B12672.94;39351 B12672.132;39703 B12672.95;40102 B12672.120\
      \x3b40271 B12672.96;37165 B12672.139;37457 B12672.101;39366 B12672.123;39719 B12672.102;\
      37661 B12672.134;37770 B12672.103;40118 B12672.124;40286 B12672.104;42232 B12672.140;422\
      92 B12672.109;42570 B12672.127;42690 B12672.110;42585 B12672.136;42705 B12672.111;42796 \
      B12672.128;42843 B12672.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10766 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-114981) 8388608, degreeTerms% "10766 1;1076\
    8 -1;28196 -1;28848 -1;29415 -1;30153 -1;32780 -1;33022 -1;33978 -1;34294 -1;37132 -1;3744\
    4 -1;37646 -1;37757 -1;39351 -1;39703 -1;40102 -1;40271 -1;40918 -1;41078 -1;41272 -1;4140\
    9 -1;41286 -1;41422 -1;41983 -1;42037 -1;42232 -1;42292 -1;42570 -1;42690 -1;42585 -1;4270\
    5 -1;42796 -1;42843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10768 B12672.80;28196 B12672.141;28848 B12672.89;29415 B12672.117;30153 B12672.90;32780 B12672\
    .131;33022 B12672.91;33978 B12672.151;34294 B12672.92;37132 B12672.138;37444 B12672.146;37646 \
    B12672.152;37757 B12672.94;39351 B12672.132;39703 B12672.95;40102 B12672.120;40271 B12672.96;4\
    0918 B12672.142;41078 B12672.105;41272 B12672.125;41409 B12672.147;41286 B12672.135;41422 B126\
    72.107;41983 B12672.126;42037 B12672.148;42232 B12672.140;42292 B12672.109;42570 B12672.127;42\
    690 B12672.110;42585 B12672.136;42705 B12672.111;42796 B12672.128;42843 B12672.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10766 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-712355) 33554432, degreeTerms% "10766 1;10767 -\
    1;28219 -1;28873 -1;32795 -1;33035 -1;29475 -1;30168 -1;33993 -1;34311 -1;37165 -1;37457 -1;39\
    366 -1;39719 -1;37661 -1;37770 -1;40118 -1;40286 -1;40918 -1;41078 -1;41272 -1;41409 -1;41286 \
    -1;41422 -1;41983 -1;42037 -1;42232 -1;42292 -1;42570 -1;42690 -1;42585 -1;42705 -1;42796 -1;4\
    2843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10767 B12672.80;28219 B12672.143;28873 B12672.97;32795 B12672.121;33035 B12672.98;29475 B12672\
    .133;30168 B12672.99;33993 B12672.122;34311 B12672.100;37165 B12672.139;37457 B12672.101;3936\
    6 B12672.123;39719 B12672.102;37661 B12672.134;37770 B12672.103;40118 B12672.124;40286 B12672.\
    104;40918 B12672.142;41078 B12672.105;41272 B12672.125;41409 B12672.147;41286 B12672.135;4142\
    2 B12672.107;41983 B12672.126;42037 B12672.148;42232 B12672.140;42292 B12672.109;42570 B12672.\
    127;42690 B12672.110;42585 B12672.136;42705 B12672.111;42796 B12672.128;42843 B12672.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10773 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-526303) 67108864, degreeTerms% "10773 1;10779 -\
    1;18799 -1;20605 -1;20616 -1;21358 -1;27379 -1;29578 -1;29592 -1;31997 -1;28849 -1;30154 -1;33\
    023 -1;34295 -1;37445 -1;37758 -1;39704 -1;40272 -1;28871 -1;33034 -1;30167 -1;34310 -1;37458 \
    -1;39720 -1;37771 -1;40287 -1;41077 -1;41409 -1;41421 -1;42037 -1;42293 -1;42691 -1;42706 -1;4\
    2844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10779 B12672.80;18799 B12672.81;20605 B12672.82;20616 B12672.83;21358 B12672.84;27379 B12672.8\
    5;29578 B12672.86;29592 B12672.87;31997 B12672.88;28849 B12672.89;30154 B12672.90;33023 B12672\
    .91;34295 B12672.92;37445 B12672.93;37758 B12672.94;39704 B12672.95;40272 B12672.96;28871 B126\
    72.97;33034 B12672.98;30167 B12672.99;34310 B12672.100;37458 B12672.101;39720 B12672.102;3777\
    1 B12672.103;40287 B12672.104;41077 B12672.105;41409 B12672.106;41421 B12672.107;42037 B12672.\
    108;42293 B12672.109;42691 B12672.110;42706 B12672.111;42844 B12672.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10773 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-17817) 2097152, degreeTerms% "10773 1;1077\
    8 -1;19663 -1;20605 -1;21262 -1;21358 -1;29043 -1;29578 -1;31855 -1;31997 -1;29417 -1;3015\
    4 -1;33979 -1;34295 -1;37649 -1;37758 -1;40103 -1;40272 -1;32793 -1;33034 -1;33992 -1;3431\
    0 -1;39367 -1;39720 -1;40119 -1;40287 -1;41271 -1;41409 -1;41982 -1;42037 -1;42571 -1;4269\
    1 -1;42797 -1;42844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10778 B12672.80;19663 B12672.113;20605 B12672.82;21262 B12672.149;21358 B12672.84;29043 B12672\
    .150;29578 B12672.86;31855 B12672.116;31997 B12672.88;29417 B12672.117;30154 B12672.90;33979 B\
    12672.151;34295 B12672.92;37649 B12672.152;37758 B12672.94;40103 B12672.120;40272 B12672.96;32\
    793 B12672.121;33034 B12672.98;33992 B12672.122;34310 B12672.100;39367 B12672.123;39720 B12672\
    .102;40119 B12672.124;40287 B12672.104;41271 B12672.125;41409 B12672.106;41982 B12672.126;4203\
    7 B12672.108;42571 B12672.127;42691 B12672.110;42797 B12672.128;42844 B12672.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10773 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1111203) 67108864, degreeTerms% "10773 1;10\
    777 -1;19710 -1;20616 -1;21262 -1;21358 -1;29055 -1;29592 -1;31855 -1;31997 -1;32781 -1;33\
    023 -1;33979 -1;34295 -1;39352 -1;39704 -1;40103 -1;40272 -1;29473 -1;30167 -1;33992 -1;34\
    310 -1;37662 -1;37771 -1;40119 -1;40287 -1;41285 -1;41421 -1;41982 -1;42037 -1;42586 -1;42\
    706 -1;42797 -1;42844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10777 B12672.80;19710 B12672.129;20616 B12672.83;21262 B12672.149;21358 B12672.84;29055 B12672\
    .130;29592 B12672.87;31855 B12672.116;31997 B12672.88;32781 B12672.131;33023 B12672.91;33979 B\
    12672.151;34295 B12672.92;39352 B12672.132;39704 B12672.95;40103 B12672.120;40272 B12672.96;29\
    473 B12672.133;30167 B12672.99;33992 B12672.122;34310 B12672.100;37662 B12672.134;37771 B12672\
    .103;40119 B12672.124;40287 B12672.104;41285 B12672.135;41421 B12672.107;41982 B12672.126;4203\
    7 B12672.108;42586 B12672.136;42706 B12672.111;42797 B12672.128;42844 B12672.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10773 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-658769) 67108864, degreeTerms% "10773 1;10776 -\
    1;26486 -1;27379 -1;29043 -1;29578 -1;29055 -1;29592 -1;31855 -1;31997 -1;37134 -1;37445 -1;37\
    649 -1;37758 -1;39352 -1;39704 -1;40103 -1;40272 -1;37167 -1;37458 -1;39367 -1;39720 -1;37662 \
    -1;37771 -1;40119 -1;40287 -1;42233 -1;42293 -1;42571 -1;42691 -1;42586 -1;42706 -1;42797 -1;4\
    2844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10776 B12672.80;26486 B12672.137;27379 B12672.85;29043 B12672.150;29578 B12672.86;29055 B12672\
    .130;29592 B12672.87;31855 B12672.116;31997 B12672.88;37134 B12672.138;37445 B12672.93;37649 B\
    12672.152;37758 B12672.94;39352 B12672.132;39704 B12672.95;40103 B12672.120;40272 B12672.96;37\
    167 B12672.139;37458 B12672.101;39367 B12672.123;39720 B12672.102;37662 B12672.134;37771 B1267\
    2.103;40119 B12672.124;40287 B12672.104;42233 B12672.140;42293 B12672.109;42571 B12672.127;426\
    91 B12672.110;42586 B12672.136;42706 B12672.111;42797 B12672.128;42844 B12672.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10773 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-497669) 33554432, degreeTerms% "10773 1;10775 -\
    1;28197 -1;28849 -1;29417 -1;30154 -1;32781 -1;33023 -1;33979 -1;34295 -1;37134 -1;37445 -1;37\
    649 -1;37758 -1;39352 -1;39704 -1;40103 -1;40272 -1;40917 -1;41077 -1;41271 -1;41409 -1;41285 \
    -1;41421 -1;41982 -1;42037 -1;42233 -1;42293 -1;42571 -1;42691 -1;42586 -1;42706 -1;42797 -1;4\
    2844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10775 B12672.80;28197 B12672.141;28849 B12672.89;29417 B12672.117;30154 B12672.90;32781 B12672\
    .131;33023 B12672.91;33979 B12672.151;34295 B12672.92;37134 B12672.138;37445 B12672.93;37649 B\
    12672.152;37758 B12672.94;39352 B12672.132;39704 B12672.95;40103 B12672.120;40272 B12672.96;40\
    917 B12672.142;41077 B12672.105;41271 B12672.125;41409 B12672.106;41285 B12672.135;41421 B1267\
    2.107;41982 B12672.126;42037 B12672.108;42233 B12672.140;42293 B12672.109;42571 B12672.127;426\
    91 B12672.110;42586 B12672.136;42706 B12672.111;42797 B12672.128;42844 B12672.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10773 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-872855) 67108864, degreeTerms% "10773 1;10774 -\
    1;28217 -1;28871 -1;32793 -1;33034 -1;29473 -1;30167 -1;33992 -1;34310 -1;37167 -1;37458 -1;39\
    367 -1;39720 -1;37662 -1;37771 -1;40119 -1;40287 -1;40917 -1;41077 -1;41271 -1;41409 -1;41285 \
    -1;41421 -1;41982 -1;42037 -1;42233 -1;42293 -1;42571 -1;42691 -1;42586 -1;42706 -1;42797 -1;4\
    2844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10774 B12672.80;28217 B12672.143;28871 B12672.97;32793 B12672.121;33034 B12672.98;29473 B12672\
    .133;30167 B12672.99;33992 B12672.122;34310 B12672.100;37167 B12672.139;37458 B12672.101;3936\
    7 B12672.123;39720 B12672.102;37662 B12672.134;37771 B12672.103;40119 B12672.124;40287 B12672.\
    104;40917 B12672.142;41077 B12672.105;41271 B12672.125;41409 B12672.106;41285 B12672.135;4142\
    1 B12672.107;41982 B12672.126;42037 B12672.108;42233 B12672.140;42293 B12672.109;42571 B12672.\
    127;42691 B12672.110;42586 B12672.136;42706 B12672.111;42797 B12672.128;42844 B12672.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10780 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1368125) 67108864, degreeTerms% "10780 1;10\
    786 -1;18800 -1;20606 -1;20613 -1;21359 -1;27380 -1;29579 -1;29588 -1;31998 -1;28852 -1;30\
    156 -1;33025 -1;34298 -1;37446 -1;37759 -1;39706 -1;40274 -1;28869 -1;33032 -1;30165 -1;34\
    307 -1;37455 -1;39716 -1;37768 -1;40283 -1;41080 -1;41411 -1;41420 -1;42040 -1;42294 -1;42\
    692 -1;42703 -1;42845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10786 B12672.80;18800 B12672.81;20606 B12672.82;20613 B12672.83;21359 B12672.84;27380 B12672.8\
    5;29579 B12672.86;29588 B12672.87;31998 B12672.88;28852 B12672.89;30156 B12672.90;33025 B12672\
    .91;34298 B12672.92;37446 B12672.93;37759 B12672.94;39706 B12672.95;40274 B12672.96;28869 B126\
    72.97;33032 B12672.98;30165 B12672.99;34307 B12672.100;37455 B12672.101;39716 B12672.102;3776\
    8 B12672.103;40283 B12672.104;41080 B12672.105;41411 B12672.106;41420 B12672.107;42040 B12672.\
    108;42294 B12672.109;42692 B12672.110;42703 B12672.111;42845 B12672.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10780 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-427519) 33554432, degreeTerms% "10780 1;10\
    785 -1;19669 -1;20606 -1;21263 -1;21359 -1;29044 -1;29579 -1;31856 -1;31998 -1;29424 -1;30\
    156 -1;33981 -1;34298 -1;37650 -1;37759 -1;40105 -1;40274 -1;32791 -1;33032 -1;33989 -1;34\
    307 -1;39363 -1;39716 -1;40115 -1;40283 -1;41274 -1;41411 -1;41986 -1;42040 -1;42572 -1;42\
    692 -1;42798 -1;42845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10785 B12672.80;19669 B12672.113;20606 B12672.82;21263 B12672.114;21359 B12672.84;29044 B12672\
    .115;29579 B12672.86;31856 B12672.116;31998 B12672.88;29424 B12672.117;30156 B12672.90;33981 B\
    12672.118;34298 B12672.92;37650 B12672.119;37759 B12672.94;40105 B12672.120;40274 B12672.96;32\
    791 B12672.121;33032 B12672.98;33989 B12672.122;34307 B12672.100;39363 B12672.123;39716 B12672\
    .102;40115 B12672.124;40283 B12672.104;41274 B12672.125;41411 B12672.106;41986 B12672.126;4204\
    0 B12672.108;42572 B12672.127;42692 B12672.110;42798 B12672.128;42845 B12672.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10780 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-621685) 67108864, degreeTerms% "10780 1;10\
    784 -1;19684 -1;20613 -1;21263 -1;21359 -1;29051 -1;29588 -1;31856 -1;31998 -1;32784 -1;33\
    025 -1;33981 -1;34298 -1;39354 -1;39706 -1;40105 -1;40274 -1;29440 -1;30165 -1;33989 -1;34\
    307 -1;37659 -1;37768 -1;40115 -1;40283 -1;41284 -1;41420 -1;41986 -1;42040 -1;42583 -1;42\
    703 -1;42798 -1;42845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10784 B12672.80;19684 B12672.129;20613 B12672.83;21263 B12672.114;21359 B12672.84;29051 B12672\
    .130;29588 B12672.87;31856 B12672.116;31998 B12672.88;32784 B12672.131;33025 B12672.91;33981 B\
    12672.118;34298 B12672.92;39354 B12672.132;39706 B12672.95;40105 B12672.120;40274 B12672.96;29\
    440 B12672.133;30165 B12672.99;33989 B12672.122;34307 B12672.100;37659 B12672.134;37768 B12672\
    .103;40115 B12672.124;40283 B12672.104;41284 B12672.135;41420 B12672.107;41986 B12672.126;4204\
    0 B12672.108;42583 B12672.136;42703 B12672.111;42798 B12672.128;42845 B12672.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10780 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-696337) 33554432, degreeTerms% "10780 1;10\
    783 -1;26470 -1;27380 -1;29044 -1;29579 -1;29051 -1;29588 -1;31856 -1;31998 -1;37135 -1;37\
    446 -1;37650 -1;37759 -1;39354 -1;39706 -1;40105 -1;40274 -1;37162 -1;37455 -1;39363 -1;39\
    716 -1;37659 -1;37768 -1;40115 -1;40283 -1;42234 -1;42294 -1;42572 -1;42692 -1;42583 -1;42\
    703 -1;42798 -1;42845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10783 B12672.80;26470 B12672.153;27380 B12672.85;29044 B12672.115;29579 B12672.86;29051 B12672\
    .130;29588 B12672.87;31856 B12672.116;31998 B12672.88;37135 B12672.138;37446 B12672.93;37650 B\
    12672.119;37759 B12672.94;39354 B12672.132;39706 B12672.95;40105 B12672.120;40274 B12672.96;37\
    162 B12672.139;37455 B12672.101;39363 B12672.123;39716 B12672.102;37659 B12672.134;37768 B1267\
    2.103;40115 B12672.124;40283 B12672.104;42234 B12672.140;42294 B12672.109;42572 B12672.127;426\
    92 B12672.110;42583 B12672.136;42703 B12672.111;42798 B12672.128;42845 B12672.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10780 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-346309) 16777216, degreeTerms% "10780 1;10\
    782 -1;28200 -1;28852 -1;29424 -1;30156 -1;32784 -1;33025 -1;33981 -1;34298 -1;37135 -1;37\
    446 -1;37650 -1;37759 -1;39354 -1;39706 -1;40105 -1;40274 -1;40920 -1;41080 -1;41274 -1;41\
    411 -1;41284 -1;41420 -1;41986 -1;42040 -1;42234 -1;42294 -1;42572 -1;42692 -1;42583 -1;42\
    703 -1;42798 -1;42845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10782 B12672.80;28200 B12672.141;28852 B12672.89;29424 B12672.117;30156 B12672.90;32784 B12672\
    .131;33025 B12672.91;33981 B12672.118;34298 B12672.92;37135 B12672.138;37446 B12672.93;37650 B\
    12672.119;37759 B12672.94;39354 B12672.132;39706 B12672.95;40105 B12672.120;40274 B12672.96;40\
    920 B12672.142;41080 B12672.105;41274 B12672.125;41411 B12672.106;41284 B12672.135;41420 B1267\
    2.107;41986 B12672.126;42040 B12672.108;42234 B12672.140;42294 B12672.109;42572 B12672.127;426\
    92 B12672.110;42583 B12672.136;42703 B12672.111;42798 B12672.128;42845 B12672.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10780 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1223051) 67108864, degreeTerms% "10780 1;1\
    0781 -1;28215 -1;28869 -1;32791 -1;33032 -1;29440 -1;30165 -1;33989 -1;34307 -1;37162 -1;3\
    7455 -1;39363 -1;39716 -1;37659 -1;37768 -1;40115 -1;40283 -1;40920 -1;41080 -1;41274 -1;4\
    1411 -1;41284 -1;41420 -1;41986 -1;42040 -1;42234 -1;42294 -1;42572 -1;42692 -1;42583 -1;4\
    2703 -1;42798 -1;42845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10781 B12672.80;28215 B12672.143;28869 B12672.97;32791 B12672.121;33032 B12672.98;29440 B12672\
    .133;30165 B12672.99;33989 B12672.122;34307 B12672.100;37162 B12672.139;37455 B12672.101;3936\
    3 B12672.123;39716 B12672.102;37659 B12672.134;37768 B12672.103;40115 B12672.124;40283 B12672.\
    104;40920 B12672.142;41080 B12672.105;41274 B12672.125;41411 B12672.106;41284 B12672.135;4142\
    0 B12672.107;41986 B12672.126;42040 B12672.108;42234 B12672.140;42294 B12672.109;42572 B12672.\
    127;42692 B12672.110;42583 B12672.136;42703 B12672.111;42798 B12672.128;42845 B12672.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10787 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-147485) 8388608, degreeTerms% "10787 1;10793 -\
    1;18801 -1;20607 -1;20614 -1;21360 -1;27381 -1;29580 -1;29590 -1;31999 -1;28850 -1;30155 -1;33\
    024 -1;34297 -1;37447 -1;37760 -1;39707 -1;40275 -1;28870 -1;33033 -1;30166 -1;34308 -1;37456 \
    -1;39717 -1;37769 -1;40284 -1;41079 -1;41410 -1;41419 -1;42039 -1;42295 -1;42693 -1;42704 -1;4\
    2846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10793 B12672.80;18801 B12672.81;20607 B12672.82;20614 B12672.83;21360 B12672.84;27381 B12672.8\
    5;29580 B12672.86;29590 B12672.87;31999 B12672.88;28850 B12672.89;30155 B12672.90;33024 B12672\
    .91;34297 B12672.92;37447 B12672.93;37760 B12672.94;39707 B12672.95;40275 B12672.96;28870 B126\
    72.97;33033 B12672.98;30166 B12672.99;34308 B12672.100;37456 B12672.101;39717 B12672.102;3776\
    9 B12672.103;40284 B12672.104;41079 B12672.105;41410 B12672.106;41419 B12672.107;42039 B12672.\
    108;42295 B12672.109;42693 B12672.110;42704 B12672.111;42846 B12672.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12816


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10787 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-594059) 33554432, degreeTerms% "10787 1;10792 -\
    1;19670 -1;20607 -1;21264 -1;21360 -1;29045 -1;29580 -1;31858 -1;31999 -1;29422 -1;30155 -1;33\
    980 -1;34297 -1;37651 -1;37760 -1;40106 -1;40275 -1;32792 -1;33033 -1;33990 -1;34308 -1;39364 \
    -1;39717 -1;40116 -1;40284 -1;41273 -1;41410 -1;41985 -1;42039 -1;42573 -1;42693 -1;42799 -1;4\
    2846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10792 B12672.80;19670 B12672.113;20607 B12672.82;21264 B12672.149;21360 B12672.84;29045 B12672\
    .115;29580 B12672.86;31858 B12672.116;31999 B12672.88;29422 B12672.117;30155 B12672.90;33980 B\
    12672.151;34297 B12672.92;37651 B12672.119;37760 B12672.94;40106 B12672.120;40275 B12672.96;32\
    792 B12672.121;33033 B12672.98;33990 B12672.122;34308 B12672.100;39364 B12672.123;39717 B12672\
    .102;40116 B12672.124;40284 B12672.104;41273 B12672.125;41410 B12672.106;41985 B12672.126;4203\
    9 B12672.108;42573 B12672.127;42693 B12672.110;42799 B12672.128;42846 B12672.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10787 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1287441) 67108864, degreeTerms% "10787 1;10\
    791 -1;19692 -1;20614 -1;21264 -1;21360 -1;29053 -1;29590 -1;31858 -1;31999 -1;32782 -1;33\
    024 -1;33980 -1;34297 -1;39355 -1;39707 -1;40106 -1;40275 -1;29457 -1;30166 -1;33990 -1;34\
    308 -1;37660 -1;37769 -1;40116 -1;40284 -1;41283 -1;41419 -1;41985 -1;42039 -1;42584 -1;42\
    704 -1;42799 -1;42846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10791 B12672.80;19692 B12672.129;20614 B12672.83;21264 B12672.149;21360 B12672.84;29053 B12672\
    .130;29590 B12672.87;31858 B12672.116;31999 B12672.88;32782 B12672.131;33024 B12672.91;33980 B\
    12672.151;34297 B12672.92;39355 B12672.132;39707 B12672.95;40106 B12672.120;40275 B12672.96;29\
    457 B12672.133;30166 B12672.99;33990 B12672.122;34308 B12672.100;37660 B12672.134;37769 B12672\
    .103;40116 B12672.124;40284 B12672.104;41283 B12672.135;41419 B12672.107;41985 B12672.126;4203\
    9 B12672.108;42584 B12672.136;42704 B12672.111;42799 B12672.128;42846 B12672.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10787 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-208687) 8388608, degreeTerms% "10787 1;1079\
    0 -1;26487 -1;27381 -1;29045 -1;29580 -1;29053 -1;29590 -1;31858 -1;31999 -1;37137 -1;3744\
    7 -1;37651 -1;37760 -1;39355 -1;39707 -1;40106 -1;40275 -1;37164 -1;37456 -1;39364 -1;3971\
    7 -1;37660 -1;37769 -1;40116 -1;40284 -1;42235 -1;42295 -1;42573 -1;42693 -1;42584 -1;4270\
    4 -1;42799 -1;42846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10790 B12672.80;26487 B12672.137;27381 B12672.85;29045 B12672.115;29580 B12672.86;29053 B12672\
    .130;29590 B12672.87;31858 B12672.116;31999 B12672.88;37137 B12672.138;37447 B12672.93;37651 B\
    12672.119;37760 B12672.94;39355 B12672.132;39707 B12672.95;40106 B12672.120;40275 B12672.96;37\
    164 B12672.139;37456 B12672.101;39364 B12672.123;39717 B12672.102;37660 B12672.134;37769 B1267\
    2.103;40116 B12672.124;40284 B12672.104;42235 B12672.140;42295 B12672.109;42573 B12672.127;426\
    93 B12672.110;42584 B12672.136;42704 B12672.111;42799 B12672.128;42846 B12672.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10787 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-951385) 67108864, degreeTerms% "10787 1;10789 -\
    1;28198 -1;28850 -1;29422 -1;30155 -1;32782 -1;33024 -1;33980 -1;34297 -1;37137 -1;37447 -1;37\
    651 -1;37760 -1;39355 -1;39707 -1;40106 -1;40275 -1;40919 -1;41079 -1;41273 -1;41410 -1;41283 \
    -1;41419 -1;41985 -1;42039 -1;42235 -1;42295 -1;42573 -1;42693 -1;42584 -1;42704 -1;42799 -1;4\
    2846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10789 B12672.80;28198 B12672.141;28850 B12672.89;29422 B12672.117;30155 B12672.90;32782 B12672\
    .131;33024 B12672.91;33980 B12672.151;34297 B12672.92;37137 B12672.138;37447 B12672.93;37651 B\
    12672.119;37760 B12672.94;39355 B12672.132;39707 B12672.95;40106 B12672.120;40275 B12672.96;40\
    919 B12672.142;41079 B12672.105;41273 B12672.125;41410 B12672.106;41283 B12672.135;41419 B1267\
    2.107;41985 B12672.126;42039 B12672.108;42235 B12672.140;42295 B12672.109;42573 B12672.127;426\
    93 B12672.110;42584 B12672.136;42704 B12672.111;42799 B12672.128;42846 B12672.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10787 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-454793) 33554432, degreeTerms% "10787 1;10788 -\
    1;28216 -1;28870 -1;32792 -1;33033 -1;29457 -1;30166 -1;33990 -1;34308 -1;37164 -1;37456 -1;39\
    364 -1;39717 -1;37660 -1;37769 -1;40116 -1;40284 -1;40919 -1;41079 -1;41273 -1;41410 -1;41283 \
    -1;41419 -1;41985 -1;42039 -1;42235 -1;42295 -1;42573 -1;42693 -1;42584 -1;42704 -1;42799 -1;4\
    2846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10788 B12672.80;28216 B12672.143;28870 B12672.97;32792 B12672.121;33033 B12672.98;29457 B12672\
    .133;30166 B12672.99;33990 B12672.122;34308 B12672.100;37164 B12672.139;37456 B12672.101;3936\
    4 B12672.123;39717 B12672.102;37660 B12672.134;37769 B12672.103;40116 B12672.124;40284 B12672.\
    104;40919 B12672.142;41079 B12672.105;41273 B12672.125;41410 B12672.106;41283 B12672.135;4141\
    9 B12672.107;41985 B12672.126;42039 B12672.108;42235 B12672.140;42295 B12672.109;42573 B12672.\
    127;42693 B12672.110;42584 B12672.136;42704 B12672.111;42799 B12672.128;42846 B12672.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10794 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-893441) 67108864, degreeTerms% "10794 1;10798 -\
    1;18802 -1;20617 -2;21361 -1;27374 -1;29594 -2;32001 -1;28874 -2;30191 -2;33048 -2;34336 -2;37\
    449 -2;37774 -2;39735 -2;40290 -2;41100 -1;41431 -2;42041 -1;42296 -1;42707 -2;42847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10798 B12672.144;18802 B12672.81;20617 B12672.82;20617 B12672.83;21361 B12672.84;27374 B12672.\
    154;29594 B12672.86;29594 B12672.87;32001 B12672.88;28874 B12672.89;30191 B12672.90;33048 B126\
    72.91;34336 B12672.92;37449 B12672.146;37774 B12672.94;39735 B12672.95;40290 B12672.96;28874 B\
    12672.97;33048 B12672.98;30191 B12672.99;34336 B12672.100;37449 B12672.155;39735 B12672.102;37\
    774 B12672.103;40290 B12672.104;41100 B12672.105;41431 B12672.147;41431 B12672.156;42041 B1267\
    2.157;42296 B12672.109;42707 B12672.110;42707 B12672.111;42847 B12672.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10794 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-311657) 33554432, degreeTerms% "10794 1;10797 -\
    1;19711 -1;20617 -1;21265 -1;21361 -1;29057 -1;29594 -1;31860 -1;32001 -1;29476 -1;30191 -1;34\
    005 -2;34336 -2;37665 -1;37774 -1;40122 -2;40290 -2;32807 -1;33048 -1;39370 -1;39735 -1;41310 \
    -1;41431 -1;42001 -1;42041 -1;42587 -1;42707 -1;42800 -1;42847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10797 B12672.144;19711 B12672.113;20617 B12672.82;21265 B12672.114;21361 B12672.84;29057 B1267\
    2.115;29594 B12672.86;31860 B12672.116;32001 B12672.88;29476 B12672.117;30191 B12672.90;34005 \
    B12672.118;34336 B12672.92;37665 B12672.119;37774 B12672.94;40122 B12672.120;40290 B12672.96;3\
    2807 B12672.121;33048 B12672.98;34005 B12672.122;34336 B12672.100;39370 B12672.123;39735 B1267\
    2.102;40122 B12672.124;40290 B12672.104;41310 B12672.125;41431 B12672.147;42001 B12672.126;420\
    41 B12672.157;42587 B12672.127;42707 B12672.110;42800 B12672.128;42847 B12672.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10794 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-311657) 33554432, degreeTerms% "10794 1;10797 -\
    1;19711 -1;20617 -1;21265 -1;21361 -1;29057 -1;29594 -1;31860 -1;32001 -1;32807 -1;33048 -1;34\
    005 -2;34336 -2;39370 -1;39735 -1;40122 -2;40290 -2;29476 -1;30191 -1;37665 -1;37774 -1;41310 \
    -1;41431 -1;42001 -1;42041 -1;42587 -1;42707 -1;42800 -1;42847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10797 B12672.144;19711 B12672.113;20617 B12672.82;21265 B12672.114;21361 B12672.84;29057 B1267\
    2.115;29594 B12672.86;31860 B12672.116;32001 B12672.88;29476 B12672.117;30191 B12672.90;34005 \
    B12672.118;34336 B12672.92;37665 B12672.119;37774 B12672.94;40122 B12672.120;40290 B12672.96;3\
    2807 B12672.121;33048 B12672.98;34005 B12672.122;34336 B12672.100;39370 B12672.123;39735 B1267\
    2.102;40122 B12672.124;40290 B12672.104;41310 B12672.125;41431 B12672.147;42001 B12672.126;420\
    41 B12672.157;42587 B12672.127;42707 B12672.110;42800 B12672.128;42847 B12672.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10794 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-114357) 8388608, degreeTerms% "10794 1;1079\
    6 -1;26459 -1;27374 -1;29057 -2;29594 -2;31860 -1;32001 -1;37139 -2;37449 -2;37665 -2;3777\
    4 -2;39370 -2;39735 -2;40122 -2;40290 -2;42236 -1;42296 -1;42587 -2;42707 -2;42800 -1;4284\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10796 B12672.144;26459 B12672.137;27374 B12672.154;29057 B12672.115;29594 B12672.86;2905\
      7 B12672.130;29594 B12672.87;31860 B12672.116;32001 B12672.88;37139 B12672.138;37449 B12\
      672.146;37665 B12672.119;37774 B12672.94;39370 B12672.132;39735 B12672.95;40122 B12672.1\
      20;40290 B12672.96;37139 B12672.139;37449 B12672.155;39370 B12672.123;39735 B12672.102;3\
      7665 B12672.134;37774 B12672.103;40122 B12672.124;40290 B12672.104;42236 B12672.140;4229\
      6 B12672.109;42587 B12672.127;42707 B12672.110;42587 B12672.136;42707 B12672.111;42800 B\
      12672.128;42847 B12672.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10794 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-107335) 8388608, degreeTerms% "10794 1;1079\
    5 -1;28220 -1;28874 -1;29476 -1;30191 -1;32807 -1;33048 -1;34005 -1;34336 -1;37139 -1;3744\
    9 -1;37665 -1;37774 -1;39370 -1;39735 -1;40122 -1;40290 -1;40933 -1;41100 -1;41310 -2;4143\
    1 -2;42001 -1;42041 -1;42236 -1;42296 -1;42587 -2;42707 -2;42800 -1;42847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10795 B12672.144;28220 B12672.141;28874 B12672.89;29476 B12672.117;30191 B12672.90;32807 \
      B12672.131;33048 B12672.91;34005 B12672.118;34336 B12672.92;37139 B12672.138;37449 B1267\
      2.146;37665 B12672.119;37774 B12672.94;39370 B12672.132;39735 B12672.95;40122 B12672.120\
      \x3b40290 B12672.96;40933 B12672.142;41100 B12672.105;41310 B12672.125;41431 B12672.147;\
      41310 B12672.135;41431 B12672.156;42001 B12672.126;42041 B12672.157;42236 B12672.140;422\
      96 B12672.109;42587 B12672.127;42707 B12672.110;42587 B12672.136;42707 B12672.111;42800 \
      B12672.128;42847 B12672.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10794 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-107335) 8388608, degreeTerms% "10794 1;10795 -\
    1;28220 -1;28874 -1;32807 -1;33048 -1;29476 -1;30191 -1;34005 -1;34336 -1;37139 -1;37449 -1;39\
    370 -1;39735 -1;37665 -1;37774 -1;40122 -1;40290 -1;40933 -1;41100 -1;41310 -2;41431 -2;42001 \
    -1;42041 -1;42236 -1;42296 -1;42587 -2;42707 -2;42800 -1;42847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10795 B12672.144;28220 B12672.141;28874 B12672.89;29476 B12672.117;30191 B12672.90;32807 \
      B12672.131;33048 B12672.91;34005 B12672.118;34336 B12672.92;37139 B12672.138;37449 B1267\
      2.146;37665 B12672.119;37774 B12672.94;39370 B12672.132;39735 B12672.95;40122 B12672.120\
      \x3b40290 B12672.96;40933 B12672.142;41100 B12672.105;41310 B12672.125;41431 B12672.147;\
      41310 B12672.135;41431 B12672.156;42001 B12672.126;42041 B12672.157;42236 B12672.140;422\
      96 B12672.109;42587 B12672.127;42707 B12672.110;42587 B12672.136;42707 B12672.111;42800 \
      B12672.128;42847 B12672.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10799 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-918835) 67108864, degreeTerms% "10799 1;10\
    805 -1;18803 -1;20618 -1;20619 -1;21363 -1;27376 -1;29596 -1;29597 -1;32003 -1;28855 -1;30\
    172 -1;33039 -1;34326 -1;37450 -1;37775 -1;39736 -1;40291 -1;28876 -1;33049 -1;30192 -1;34\
    337 -1;37453 -1;39737 -1;37776 -1;40292 -1;41092 -1;41426 -1;41432 -1;42042 -1;42297 -1;42\
    708 -1;42709 -1;42848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10805 B12672.80;18803 B12672.81;20618 B12672.82;20619 B12672.83;21363 B12672.84;27376 B12672.1\
    54;29596 B12672.86;29597 B12672.87;32003 B12672.88;28855 B12672.89;30172 B12672.90;33039 B1267\
    2.91;34326 B12672.92;37450 B12672.146;37775 B12672.94;39736 B12672.95;40291 B12672.96;28876 B1\
    2672.97;33049 B12672.98;30192 B12672.99;34337 B12672.100;37453 B12672.155;39737 B12672.102;377\
    76 B12672.103;40292 B12672.104;41092 B12672.105;41426 B12672.147;41432 B12672.107;42042 B12672\
    .148;42297 B12672.109;42708 B12672.110;42709 B12672.111;42848 B12672.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10799 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-814057) 67108864, degreeTerms% "10799 1;10\
    804 -1;19712 -1;20618 -1;21266 -1;21363 -1;29058 -1;29596 -1;31861 -1;32003 -1;29465 -1;30\
    172 -1;33996 -1;34326 -1;37666 -1;37775 -1;40123 -1;40291 -1;32808 -1;33049 -1;34006 -1;34\
    337 -1;39372 -1;39737 -1;40124 -1;40292 -1;41291 -1;41426 -1;41991 -1;42042 -1;42588 -1;42\
    708 -1;42801 -1;42848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10804 B12672.80;19712 B12672.113;20618 B12672.82;21266 B12672.114;21363 B12672.84;29058 B12672\
    .115;29596 B12672.86;31861 B12672.116;32003 B12672.88;29465 B12672.117;30172 B12672.90;33996 B\
    12672.118;34326 B12672.92;37666 B12672.119;37775 B12672.94;40123 B12672.120;40291 B12672.96;32\
    808 B12672.121;33049 B12672.98;34006 B12672.122;34337 B12672.100;39372 B12672.123;39737 B12672\
    .102;40124 B12672.124;40292 B12672.104;41291 B12672.125;41426 B12672.147;41991 B12672.126;4204\
    2 B12672.148;42588 B12672.127;42708 B12672.110;42801 B12672.128;42848 B12672.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10799 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-637785) 67108864, degreeTerms% "10799 1;10\
    803 -1;19713 -1;20619 -1;21266 -1;21363 -1;29059 -1;29597 -1;31861 -1;32003 -1;32798 -1;33\
    039 -1;33996 -1;34326 -1;39371 -1;39736 -1;40123 -1;40291 -1;29477 -1;30192 -1;34006 -1;34\
    337 -1;37667 -1;37776 -1;40124 -1;40292 -1;41301 -1;41432 -1;41991 -1;42042 -1;42589 -1;42\
    709 -1;42801 -1;42848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10803 B12672.80;19713 B12672.129;20619 B12672.83;21266 B12672.114;21363 B12672.84;29059 B12672\
    .130;29597 B12672.87;31861 B12672.116;32003 B12672.88;32798 B12672.131;33039 B12672.91;33996 B\
    12672.118;34326 B12672.92;39371 B12672.132;39736 B12672.95;40123 B12672.120;40291 B12672.96;29\
    477 B12672.133;30192 B12672.99;34006 B12672.122;34337 B12672.100;37667 B12672.134;37776 B12672\
    .103;40124 B12672.124;40292 B12672.104;41301 B12672.135;41432 B12672.107;41991 B12672.126;4204\
    2 B12672.148;42589 B12672.136;42709 B12672.111;42801 B12672.128;42848 B12672.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10799 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-866659) 67108864, degreeTerms% "10799 1;10\
    802 -1;26463 -1;27376 -1;29058 -1;29596 -1;29059 -1;29597 -1;31861 -1;32003 -1;37140 -1;37\
    450 -1;37666 -1;37775 -1;39371 -1;39736 -1;40123 -1;40291 -1;37142 -1;37453 -1;39372 -1;39\
    737 -1;37667 -1;37776 -1;40124 -1;40292 -1;42237 -1;42297 -1;42588 -1;42708 -1;42589 -1;42\
    709 -1;42801 -1;42848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10802 B12672.80;26463 B12672.137;27376 B12672.154;29058 B12672.115;29596 B12672.86;29059 \
      B12672.130;29597 B12672.87;31861 B12672.116;32003 B12672.88;37140 B12672.138;37450 B1267\
      2.146;37666 B12672.119;37775 B12672.94;39371 B12672.132;39736 B12672.95;40123 B12672.120\
      \x3b40291 B12672.96;37142 B12672.139;37453 B12672.155;39372 B12672.123;39737 B12672.102;\
      37667 B12672.134;37776 B12672.103;40124 B12672.124;40292 B12672.104;42237 B12672.140;422\
      97 B12672.109;42588 B12672.127;42708 B12672.110;42589 B12672.136;42709 B12672.111;42801 \
      B12672.128;42848 B12672.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10799 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-550003) 67108864, degreeTerms% "10799 1;10\
    801 -1;28203 -1;28855 -1;29465 -1;30172 -1;32798 -1;33039 -1;33996 -1;34326 -1;37140 -1;37\
    450 -1;37666 -1;37775 -1;39371 -1;39736 -1;40123 -1;40291 -1;40925 -1;41092 -1;41291 -1;41\
    426 -1;41301 -1;41432 -1;41991 -1;42042 -1;42237 -1;42297 -1;42588 -1;42708 -1;42589 -1;42\
    709 -1;42801 -1;42848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10801 B12672.80;28203 B12672.141;28855 B12672.89;29465 B12672.117;30172 B12672.90;32798 B12672\
    .131;33039 B12672.91;33996 B12672.118;34326 B12672.92;37140 B12672.138;37450 B12672.146;37666 \
    B12672.119;37775 B12672.94;39371 B12672.132;39736 B12672.95;40123 B12672.120;40291 B12672.96;4\
    0925 B12672.142;41092 B12672.105;41291 B12672.125;41426 B12672.147;41301 B12672.135;41432 B126\
    72.107;41991 B12672.126;42042 B12672.148;42237 B12672.140;42297 B12672.109;42588 B12672.127;42\
    708 B12672.110;42589 B12672.136;42709 B12672.111;42801 B12672.128;42848 B12672.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12832


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10799 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-280913) 67108864, degreeTerms% "10799 1;10800 -\
    1;28221 -1;28876 -1;32808 -1;33049 -1;29477 -1;30192 -1;34006 -1;34337 -1;37142 -1;37453 -1;39\
    372 -1;39737 -1;37667 -1;37776 -1;40124 -1;40292 -1;40925 -1;41092 -1;41291 -1;41426 -1;41301 \
    -1;41432 -1;41991 -1;42042 -1;42237 -1;42297 -1;42588 -1;42708 -1;42589 -1;42709 -1;42801 -1;4\
    2848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10800 B12672.80;28221 B12672.143;28876 B12672.97;32808 B12672.121;33049 B12672.98;29477 B12672\
    .133;30192 B12672.99;34006 B12672.122;34337 B12672.100;37142 B12672.139;37453 B12672.155;3937\
    2 B12672.123;39737 B12672.102;37667 B12672.134;37776 B12672.103;40124 B12672.124;40292 B12672.\
    104;40925 B12672.142;41092 B12672.105;41291 B12672.125;41426 B12672.147;41301 B12672.135;4143\
    2 B12672.107;41991 B12672.126;42042 B12672.148;42237 B12672.140;42297 B12672.109;42588 B12672.\
    127;42708 B12672.110;42589 B12672.136;42709 B12672.111;42801 B12672.128;42848 B12672.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10806 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3181453) 67108864, degreeTerms% "10806 1;10810 \
    -1;18805 -1;20620 -2;21364 -1;27380 -1;29598 -2;32004 -1;28877 -2;30193 -2;33050 -2;34338 -2;3\
    7455 -2;37777 -2;39738 -2;40293 -2;41101 -1;41434 -2;42045 -1;42300 -1;42714 -2;42851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10810 B12672.144;18805 B12672.81;20620 B12672.82;20620 B12672.83;21364 B12672.84;27380 B12672.\
    154;29598 B12672.86;29598 B12672.87;32004 B12672.88;28877 B12672.89;30193 B12672.90;33050 B126\
    72.91;34338 B12672.92;37455 B12672.146;37777 B12672.94;39738 B12672.95;40293 B12672.96;28877 B\
    12672.97;33050 B12672.98;30193 B12672.99;34338 B12672.100;37455 B12672.155;39738 B12672.102;37\
    777 B12672.103;40293 B12672.104;41101 B12672.105;41434 B12672.147;41434 B12672.156;42045 B1267\
    2.157;42300 B12672.109;42714 B12672.110;42714 B12672.111;42851 B12672.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10806 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-876761) 33554432, degreeTerms% "10806 1;10809 -\
    1;19676 -1;20620 -1;21263 -1;21364 -1;29060 -1;29598 -1;31862 -1;32004 -1;29431 -1;30193 -1;33\
    989 -2;34338 -2;37668 -1;37777 -1;40125 -2;40293 -2;32809 -1;33050 -1;39373 -1;39738 -1;41311 \
    -1;41434 -1;42002 -1;42045 -1;42594 -1;42714 -1;42804 -1;42851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10809 B12672.144;19676 B12672.113;20620 B12672.82;21263 B12672.158;21364 B12672.84;29060 B1267\
    2.115;29598 B12672.86;31862 B12672.116;32004 B12672.88;29431 B12672.117;30193 B12672.90;33989 \
    B12672.151;34338 B12672.92;37668 B12672.119;37777 B12672.94;40125 B12672.120;40293 B12672.96;3\
    2809 B12672.121;33050 B12672.98;33989 B12672.159;34338 B12672.100;39373 B12672.123;39738 B1267\
    2.102;40125 B12672.124;40293 B12672.104;41311 B12672.125;41434 B12672.147;42002 B12672.126;420\
    45 B12672.157;42594 B12672.127;42714 B12672.110;42804 B12672.128;42851 B12672.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10806 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-876761) 33554432, degreeTerms% "10806 1;10809 -\
    1;19676 -1;20620 -1;21263 -1;21364 -1;29060 -1;29598 -1;31862 -1;32004 -1;32809 -1;33050 -1;33\
    989 -2;34338 -2;39373 -1;39738 -1;40125 -2;40293 -2;29431 -1;30193 -1;37668 -1;37777 -1;41311 \
    -1;41434 -1;42002 -1;42045 -1;42594 -1;42714 -1;42804 -1;42851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10809 B12672.144;19676 B12672.113;20620 B12672.82;21263 B12672.158;21364 B12672.84;29060 B1267\
    2.115;29598 B12672.86;31862 B12672.116;32004 B12672.88;29431 B12672.117;30193 B12672.90;33989 \
    B12672.151;34338 B12672.92;37668 B12672.119;37777 B12672.94;40125 B12672.120;40293 B12672.96;3\
    2809 B12672.121;33050 B12672.98;33989 B12672.159;34338 B12672.100;39373 B12672.123;39738 B1267\
    2.102;40125 B12672.124;40293 B12672.104;41311 B12672.125;41434 B12672.147;42002 B12672.126;420\
    45 B12672.157;42594 B12672.127;42714 B12672.110;42804 B12672.128;42851 B12672.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10806 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-172691) 33554432, degreeTerms% "10806 1;10808 -\
    1;26464 -1;27380 -1;29060 -2;29598 -2;31862 -1;32004 -1;37144 -2;37455 -2;37668 -2;37777 -2;39\
    373 -2;39738 -2;40125 -2;40293 -2;42240 -1;42300 -1;42594 -2;42714 -2;42804 -1;42851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10808 B12672.144;26464 B12672.137;27380 B12672.154;29060 B12672.115;29598 B12672.86;2906\
      0 B12672.130;29598 B12672.87;31862 B12672.116;32004 B12672.88;37144 B12672.138;37455 B12\
      672.146;37668 B12672.119;37777 B12672.94;39373 B12672.132;39738 B12672.95;40125 B12672.1\
      20;40293 B12672.96;37144 B12672.139;37455 B12672.155;39373 B12672.123;39738 B12672.102;3\
      7668 B12672.134;37777 B12672.103;40125 B12672.124;40293 B12672.104;42240 B12672.140;4230\
      0 B12672.109;42594 B12672.127;42714 B12672.110;42594 B12672.136;42714 B12672.111;42804 B\
      12672.128;42851 B12672.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10806 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-4096451) 67108864, degreeTerms% "10806 1;10807 \
    -1;28222 -1;28877 -1;29431 -1;30193 -1;32809 -1;33050 -1;33989 -1;34338 -1;37144 -1;37455 -1;3\
    7668 -1;37777 -1;39373 -1;39738 -1;40125 -1;40293 -1;40934 -1;41101 -1;41311 -2;41434 -2;4200\
    2 -1;42045 -1;42240 -1;42300 -1;42594 -2;42714 -2;42804 -1;42851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10807 B12672.144;28222 B12672.141;28877 B12672.89;29431 B12672.117;30193 B12672.90;32809 \
      B12672.131;33050 B12672.91;33989 B12672.151;34338 B12672.92;37144 B12672.138;37455 B1267\
      2.146;37668 B12672.119;37777 B12672.94;39373 B12672.132;39738 B12672.95;40125 B12672.120\
      \x3b40293 B12672.96;40934 B12672.142;41101 B12672.105;41311 B12672.125;41434 B12672.147;\
      41311 B12672.135;41434 B12672.156;42002 B12672.126;42045 B12672.157;42240 B12672.140;423\
      00 B12672.109;42594 B12672.127;42714 B12672.110;42594 B12672.136;42714 B12672.111;42804 \
      B12672.128;42851 B12672.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10806 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4096451) 67108864, degreeTerms% "10806 1;10807 \
    -1;28222 -1;28877 -1;32809 -1;33050 -1;29431 -1;30193 -1;33989 -1;34338 -1;37144 -1;37455 -1;3\
    9373 -1;39738 -1;37668 -1;37777 -1;40125 -1;40293 -1;40934 -1;41101 -1;41311 -2;41434 -2;4200\
    2 -1;42045 -1;42240 -1;42300 -1;42594 -2;42714 -2;42804 -1;42851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10807 B12672.144;28222 B12672.141;28877 B12672.89;29431 B12672.117;30193 B12672.90;32809 \
      B12672.131;33050 B12672.91;33989 B12672.151;34338 B12672.92;37144 B12672.138;37455 B1267\
      2.146;37668 B12672.119;37777 B12672.94;39373 B12672.132;39738 B12672.95;40125 B12672.120\
      \x3b40293 B12672.96;40934 B12672.142;41101 B12672.105;41311 B12672.125;41434 B12672.147;\
      41311 B12672.135;41434 B12672.156;42002 B12672.126;42045 B12672.157;42240 B12672.140;423\
      00 B12672.109;42594 B12672.127;42714 B12672.110;42594 B12672.136;42714 B12672.111;42804 \
      B12672.128;42851 B12672.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10811 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1158215) 67108864, degreeTerms% "10811 1;10\
    817 -1;18806 -1;20621 -1;20623 -1;21365 -1;27378 -1;29599 -1;29602 -1;32005 -1;28878 -1;30\
    195 -1;33051 -1;34340 -1;37454 -1;37778 -1;39739 -1;40294 -1;28882 -1;33054 -1;30198 -1;34\
    344 -1;37457 -1;39742 -1;37780 -1;40297 -1;41103 -1;41435 -1;41440 -1;42046 -1;42301 -1;42\
    715 -1;42717 -1;42852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10817 B12672.80;18806 B12672.81;20621 B12672.82;20623 B12672.83;21365 B12672.84;27378 B12672.1\
    54;29599 B12672.86;29602 B12672.87;32005 B12672.88;28878 B12672.89;30195 B12672.90;33051 B1267\
    2.91;34340 B12672.92;37454 B12672.146;37778 B12672.94;39739 B12672.95;40294 B12672.96;28882 B1\
    2672.97;33054 B12672.98;30198 B12672.99;34344 B12672.100;37457 B12672.155;39742 B12672.102;377\
    80 B12672.103;40297 B12672.104;41103 B12672.105;41435 B12672.147;41440 B12672.156;42046 B12672\
    .157;42301 B12672.109;42715 B12672.110;42717 B12672.111;42852 B12672.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10811 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1417737) 67108864, degreeTerms% "10811 1;10\
    816 -1;19685 -1;20621 -1;21267 -1;21365 -1;29050 -1;29599 -1;31863 -1;32005 -1;29441 -1;30\
    195 -1;34007 -1;34340 -1;37657 -1;37778 -1;40127 -1;40294 -1;32814 -1;33054 -1;34011 -1;34\
    344 -1;39377 -1;39742 -1;40130 -1;40297 -1;41314 -1;41435 -1;42005 -1;42046 -1;42595 -1;42\
    715 -1;42805 -1;42852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10816 B12672.80;19685 B12672.113;20621 B12672.82;21267 B12672.114;21365 B12672.84;29050 B12672\
    .150;29599 B12672.86;31863 B12672.116;32005 B12672.88;29441 B12672.117;30195 B12672.90;34007 B\
    12672.118;34340 B12672.92;37657 B12672.152;37778 B12672.94;40127 B12672.120;40294 B12672.96;32\
    814 B12672.121;33054 B12672.98;34011 B12672.122;34344 B12672.100;39377 B12672.123;39742 B12672\
    .102;40130 B12672.124;40297 B12672.104;41314 B12672.125;41435 B12672.147;42005 B12672.126;4204\
    6 B12672.157;42595 B12672.127;42715 B12672.110;42805 B12672.128;42852 B12672.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10811 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1846669) 67108864, degreeTerms% "10811 1;10\
    815 -1;19714 -1;20623 -1;21267 -1;21365 -1;29063 -1;29602 -1;31863 -1;32005 -1;32810 -1;33\
    051 -1;34007 -1;34340 -1;39374 -1;39739 -1;40127 -1;40294 -1;29480 -1;30198 -1;34011 -1;34\
    344 -1;37671 -1;37780 -1;40130 -1;40297 -1;41316 -1;41440 -1;42005 -1;42046 -1;42597 -1;42\
    717 -1;42805 -1;42852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10815 B12672.80;19714 B12672.129;20623 B12672.83;21267 B12672.114;21365 B12672.84;29063 B12672\
    .130;29602 B12672.87;31863 B12672.116;32005 B12672.88;32810 B12672.131;33051 B12672.91;34007 B\
    12672.118;34340 B12672.92;39374 B12672.132;39739 B12672.95;40127 B12672.120;40294 B12672.96;29\
    480 B12672.133;30198 B12672.99;34011 B12672.122;34344 B12672.100;37671 B12672.134;37780 B12672\
    .103;40130 B12672.124;40297 B12672.104;41316 B12672.135;41440 B12672.156;42005 B12672.126;4204\
    6 B12672.157;42597 B12672.136;42717 B12672.111;42805 B12672.128;42852 B12672.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10811 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-14517) 1048576, degreeTerms% "10811 1;1081\
    4 -1;26460 -1;27378 -1;29050 -1;29599 -1;29063 -1;29602 -1;31863 -1;32005 -1;37143 -1;3745\
    4 -1;37657 -1;37778 -1;39374 -1;39739 -1;40127 -1;40294 -1;37146 -1;37457 -1;39377 -1;3974\
    2 -1;37671 -1;37780 -1;40130 -1;40297 -1;42241 -1;42301 -1;42595 -1;42715 -1;42597 -1;4271\
    7 -1;42805 -1;42852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10814 B12672.80;26460 B12672.137;27378 B12672.154;29050 B12672.150;29599 B12672.86;29063 \
      B12672.130;29602 B12672.87;31863 B12672.116;32005 B12672.88;37143 B12672.138;37454 B1267\
      2.146;37657 B12672.152;37778 B12672.94;39374 B12672.132;39739 B12672.95;40127 B12672.120\
      \x3b40294 B12672.96;37146 B12672.139;37457 B12672.155;39377 B12672.123;39742 B12672.102;\
      37671 B12672.134;37780 B12672.103;40130 B12672.124;40297 B12672.104;42241 B12672.140;423\
      01 B12672.109;42595 B12672.127;42715 B12672.110;42597 B12672.136;42717 B12672.111;42805 \
      B12672.128;42852 B12672.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10811 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1499637) 67108864, degreeTerms% "10811 1;1\
    0813 -1;28223 -1;28878 -1;29441 -1;30195 -1;32810 -1;33051 -1;34007 -1;34340 -1;37143 -1;3\
    7454 -1;37657 -1;37778 -1;39374 -1;39739 -1;40127 -1;40294 -1;40936 -1;41103 -1;41314 -1;4\
    1435 -1;41316 -1;41440 -1;42005 -1;42046 -1;42241 -1;42301 -1;42595 -1;42715 -1;42597 -1;4\
    2717 -1;42805 -1;42852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10813 B12672.80;28223 B12672.141;28878 B12672.89;29441 B12672.117;30195 B12672.90;32810 B12672\
    .131;33051 B12672.91;34007 B12672.118;34340 B12672.92;37143 B12672.138;37454 B12672.146;37657 \
    B12672.152;37778 B12672.94;39374 B12672.132;39739 B12672.95;40127 B12672.120;40294 B12672.96;4\
    0936 B12672.142;41103 B12672.105;41314 B12672.125;41435 B12672.147;41316 B12672.135;41440 B126\
    72.156;42005 B12672.126;42046 B12672.157;42241 B12672.140;42301 B12672.109;42595 B12672.127;42\
    715 B12672.110;42597 B12672.136;42717 B12672.111;42805 B12672.128;42852 B12672.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10811 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1463631) 67108864, degreeTerms% "10811 1;1\
    0812 -1;28227 -1;28882 -1;32814 -1;33054 -1;29480 -1;30198 -1;34011 -1;34344 -1;37146 -1;3\
    7457 -1;39377 -1;39742 -1;37671 -1;37780 -1;40130 -1;40297 -1;40936 -1;41103 -1;41314 -1;4\
    1435 -1;41316 -1;41440 -1;42005 -1;42046 -1;42241 -1;42301 -1;42595 -1;42715 -1;42597 -1;4\
    2717 -1;42805 -1;42852 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10812 B12672.80;28227 B12672.143;28882 B12672.97;32814 B12672.121;33054 B12672.98;29480 B12672\
    .133;30198 B12672.99;34011 B12672.122;34344 B12672.100;37146 B12672.139;37457 B12672.155;3937\
    7 B12672.123;39742 B12672.102;37671 B12672.134;37780 B12672.103;40130 B12672.124;40297 B12672.\
    104;40936 B12672.142;41103 B12672.105;41314 B12672.125;41435 B12672.147;41316 B12672.135;4144\
    0 B12672.156;42005 B12672.126;42046 B12672.157;42241 B12672.140;42301 B12672.109;42595 B12672.\
    127;42715 B12672.110;42597 B12672.136;42717 B12672.111;42805 B12672.128;42852 B12672.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10818 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3140705) 67108864, degreeTerms% "10818 1;1\
    0824 -1;18807 -1;20622 -1;20624 -1;21367 -1;27381 -1;29601 -1;29603 -1;32007 -1;28879 -1;3\
    0196 -1;33052 -1;34341 -1;37456 -1;37779 -1;39740 -1;40295 -1;28880 -1;33053 -1;30197 -1;3\
    4343 -1;37459 -1;39743 -1;37781 -1;40298 -1;41102 -1;41436 -1;41439 -1;42047 -1;42302 -1;4\
    2716 -1;42718 -1;42853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10824 B12672.80;18807 B12672.81;20622 B12672.82;20624 B12672.83;21367 B12672.84;27381 B12672.1\
    54;29601 B12672.86;29603 B12672.87;32007 B12672.88;28879 B12672.89;30196 B12672.90;33052 B1267\
    2.91;34341 B12672.92;37456 B12672.146;37779 B12672.94;39740 B12672.95;40295 B12672.96;28880 B1\
    2672.97;33053 B12672.98;30197 B12672.99;34343 B12672.100;37459 B12672.155;39743 B12672.102;377\
    81 B12672.103;40298 B12672.104;41102 B12672.105;41436 B12672.147;41439 B12672.156;42047 B12672\
    .157;42302 B12672.109;42716 B12672.110;42718 B12672.111;42853 B12672.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10818 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1032359) 33554432, degreeTerms% "10818 1;1\
    0823 -1;19693 -1;20622 -1;21269 -1;21367 -1;29062 -1;29601 -1;31865 -1;32007 -1;29458 -1;3\
    0196 -1;34008 -1;34341 -1;37670 -1;37779 -1;40128 -1;40295 -1;32812 -1;33053 -1;34010 -1;3\
    4343 -1;39378 -1;39743 -1;40131 -1;40298 -1;41313 -1;41436 -1;42004 -1;42047 -1;42596 -1;4\
    2716 -1;42806 -1;42853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10823 B12672.80;19693 B12672.113;20622 B12672.82;21269 B12672.114;21367 B12672.84;29062 B12672\
    .115;29601 B12672.86;31865 B12672.116;32007 B12672.88;29458 B12672.117;30196 B12672.90;34008 B\
    12672.118;34341 B12672.92;37670 B12672.119;37779 B12672.94;40128 B12672.120;40295 B12672.96;32\
    812 B12672.121;33053 B12672.98;34010 B12672.122;34343 B12672.100;39378 B12672.123;39743 B12672\
    .102;40131 B12672.124;40298 B12672.104;41313 B12672.125;41436 B12672.147;42004 B12672.126;4204\
    7 B12672.157;42596 B12672.127;42716 B12672.110;42806 B12672.128;42853 B12672.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10818 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2329511) 67108864, degreeTerms% "10818 1;1\
    0822 -1;19715 -1;20624 -1;21269 -1;21367 -1;29064 -1;29603 -1;31865 -1;32007 -1;32811 -1;3\
    3052 -1;34008 -1;34341 -1;39375 -1;39740 -1;40128 -1;40295 -1;29478 -1;30197 -1;34010 -1;3\
    4343 -1;37672 -1;37781 -1;40131 -1;40298 -1;41315 -1;41439 -1;42004 -1;42047 -1;42598 -1;4\
    2718 -1;42806 -1;42853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10822 B12672.80;19715 B12672.129;20624 B12672.83;21269 B12672.114;21367 B12672.84;29064 B12672\
    .130;29603 B12672.87;31865 B12672.116;32007 B12672.88;32811 B12672.131;33052 B12672.91;34008 B\
    12672.118;34341 B12672.92;39375 B12672.132;39740 B12672.95;40128 B12672.120;40295 B12672.96;29\
    478 B12672.133;30197 B12672.99;34010 B12672.122;34343 B12672.100;37672 B12672.134;37781 B12672\
    .103;40131 B12672.124;40298 B12672.104;41315 B12672.135;41439 B12672.156;42004 B12672.126;4204\
    7 B12672.157;42598 B12672.136;42718 B12672.111;42806 B12672.128;42853 B12672.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12848


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10818 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-422615) 16777216, degreeTerms% "10818 1;10821 -\
    1;26465 -1;27381 -1;29062 -1;29601 -1;29064 -1;29603 -1;31865 -1;32007 -1;37145 -1;37456 -1;37\
    670 -1;37779 -1;39375 -1;39740 -1;40128 -1;40295 -1;37148 -1;37459 -1;39378 -1;39743 -1;37672 \
    -1;37781 -1;40131 -1;40298 -1;42242 -1;42302 -1;42596 -1;42716 -1;42598 -1;42718 -1;42806 -1;4\
    2853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10821 B12672.80;26465 B12672.137;27381 B12672.154;29062 B12672.115;29601 B12672.86;29064 \
      B12672.130;29603 B12672.87;31865 B12672.116;32007 B12672.88;37145 B12672.138;37456 B1267\
      2.146;37670 B12672.119;37779 B12672.94;39375 B12672.132;39740 B12672.95;40128 B12672.120\
      \x3b40295 B12672.96;37148 B12672.139;37459 B12672.155;39378 B12672.123;39743 B12672.102;\
      37672 B12672.134;37781 B12672.103;40131 B12672.124;40298 B12672.104;42242 B12672.140;423\
      02 B12672.109;42596 B12672.127;42716 B12672.110;42598 B12672.136;42718 B12672.111;42806 \
      B12672.128;42853 B12672.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10818 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1398987) 33554432, degreeTerms% "10818 1;10\
    820 -1;28224 -1;28879 -1;29458 -1;30196 -1;32811 -1;33052 -1;34008 -1;34341 -1;37145 -1;37\
    456 -1;37670 -1;37779 -1;39375 -1;39740 -1;40128 -1;40295 -1;40935 -1;41102 -1;41313 -1;41\
    436 -1;41315 -1;41439 -1;42004 -1;42047 -1;42242 -1;42302 -1;42596 -1;42716 -1;42598 -1;42\
    718 -1;42806 -1;42853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10820 B12672.80;28224 B12672.141;28879 B12672.89;29458 B12672.117;30196 B12672.90;32811 B12672\
    .131;33052 B12672.91;34008 B12672.118;34341 B12672.92;37145 B12672.138;37456 B12672.146;37670 \
    B12672.119;37779 B12672.94;39375 B12672.132;39740 B12672.95;40128 B12672.120;40295 B12672.96;4\
    0935 B12672.142;41102 B12672.105;41313 B12672.125;41436 B12672.147;41315 B12672.135;41439 B126\
    72.156;42004 B12672.126;42047 B12672.157;42242 B12672.140;42302 B12672.109;42596 B12672.127;42\
    716 B12672.110;42598 B12672.136;42718 B12672.111;42806 B12672.128;42853 B12672.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10818 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1477125) 33554432, degreeTerms% "10818 1;10\
    819 -1;28225 -1;28880 -1;32812 -1;33053 -1;29478 -1;30197 -1;34010 -1;34343 -1;37148 -1;37\
    459 -1;39378 -1;39743 -1;37672 -1;37781 -1;40131 -1;40298 -1;40935 -1;41102 -1;41313 -1;41\
    436 -1;41315 -1;41439 -1;42004 -1;42047 -1;42242 -1;42302 -1;42596 -1;42716 -1;42598 -1;42\
    718 -1;42806 -1;42853 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10819 B12672.80;28225 B12672.143;28880 B12672.97;32812 B12672.121;33053 B12672.98;29478 B12672\
    .133;30197 B12672.99;34010 B12672.122;34343 B12672.100;37148 B12672.139;37459 B12672.155;3937\
    8 B12672.123;39743 B12672.102;37672 B12672.134;37781 B12672.103;40131 B12672.124;40298 B12672.\
    104;40935 B12672.142;41102 B12672.105;41313 B12672.125;41436 B12672.147;41315 B12672.135;4143\
    9 B12672.156;42004 B12672.126;42047 B12672.157;42242 B12672.140;42302 B12672.109;42596 B12672.\
    127;42716 B12672.110;42598 B12672.136;42718 B12672.111;42806 B12672.128;42853 B12672.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10825 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-559773) 67108864, degreeTerms% "10825 1;10831 -\
    1;18808 -1;20625 -1;20632 -1;21368 -1;27382 -1;29615 -1;29624 -1;32009 -1;28853 -1;30170 -1;33\
    037 -1;34325 -1;37461 -1;37782 -1;39746 -1;40299 -1;28891 -1;33056 -1;30200 -1;34346 -1;37471 \
    -1;39756 -1;37789 -1;40307 -1;41090 -1;41425 -1;41431 -1;42041 -1;42303 -1;42719 -1;42730 -1;4\
    2854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10831 B12672.80;18808 B12672.81;20625 B12672.82;20632 B12672.83;21368 B12672.84;27382 B12672.1\
    45;29615 B12672.86;29624 B12672.87;32009 B12672.88;28853 B12672.89;30170 B12672.90;33037 B1267\
    2.91;34325 B12672.92;37461 B12672.146;37782 B12672.94;39746 B12672.95;40299 B12672.96;28891 B1\
    2672.97;33056 B12672.98;30200 B12672.99;34346 B12672.100;37471 B12672.101;39756 B12672.102;377\
    89 B12672.103;40307 B12672.104;41090 B12672.105;41425 B12672.106;41431 B12672.107;42041 B12672\
    .108;42303 B12672.109;42719 B12672.110;42730 B12672.111;42854 B12672.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10825 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-147249) 16777216, degreeTerms% "10825 1;10830 -\
    1;19716 -1;20625 -1;21270 -1;21368 -1;29066 -1;29615 -1;31867 -1;32009 -1;29463 -1;30170 -1;33\
    995 -1;34325 -1;37675 -1;37782 -1;40134 -1;40299 -1;32816 -1;33056 -1;34013 -1;34346 -1;39391 \
    -1;39756 -1;40145 -1;40307 -1;41289 -1;41425 -1;41989 -1;42041 -1;42599 -1;42719 -1;42807 -1;4\
    2854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10830 B12672.80;19716 B12672.113;20625 B12672.82;21270 B12672.114;21368 B12672.84;29066 B12672\
    .115;29615 B12672.86;31867 B12672.116;32009 B12672.88;29463 B12672.117;30170 B12672.90;33995 B\
    12672.118;34325 B12672.92;37675 B12672.119;37782 B12672.94;40134 B12672.120;40299 B12672.96;32\
    816 B12672.121;33056 B12672.98;34013 B12672.122;34346 B12672.100;39391 B12672.123;39756 B12672\
    .102;40145 B12672.124;40307 B12672.104;41289 B12672.125;41425 B12672.106;41989 B12672.126;4204\
    1 B12672.108;42599 B12672.127;42719 B12672.110;42807 B12672.128;42854 B12672.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10825 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-286873) 33554432, degreeTerms% "10825 1;10829 -\
    1;19720 -1;20632 -1;21270 -1;21368 -1;29073 -1;29624 -1;31867 -1;32009 -1;32797 -1;33037 -1;33\
    995 -1;34325 -1;39381 -1;39746 -1;40134 -1;40299 -1;29481 -1;30200 -1;34013 -1;34346 -1;37683 \
    -1;37789 -1;40145 -1;40307 -1;41300 -1;41431 -1;41989 -1;42041 -1;42610 -1;42730 -1;42807 -1;4\
    2854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10829 B12672.80;19720 B12672.129;20632 B12672.83;21270 B12672.114;21368 B12672.84;29073 B12672\
    .130;29624 B12672.87;31867 B12672.116;32009 B12672.88;32797 B12672.131;33037 B12672.91;33995 B\
    12672.118;34325 B12672.92;39381 B12672.132;39746 B12672.95;40134 B12672.120;40299 B12672.96;29\
    481 B12672.133;30200 B12672.99;34013 B12672.122;34346 B12672.100;37683 B12672.134;37789 B12672\
    .103;40145 B12672.124;40307 B12672.104;41300 B12672.135;41431 B12672.107;41989 B12672.126;4204\
    1 B12672.108;42610 B12672.136;42730 B12672.111;42807 B12672.128;42854 B12672.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10825 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-540429) 67108864, degreeTerms% "10825 1;10828 -\
    1;26488 -1;27382 -1;29066 -1;29615 -1;29073 -1;29624 -1;31867 -1;32009 -1;37150 -1;37461 -1;37\
    675 -1;37782 -1;39381 -1;39746 -1;40134 -1;40299 -1;37169 -1;37471 -1;39391 -1;39756 -1;37683 \
    -1;37789 -1;40145 -1;40307 -1;42243 -1;42303 -1;42599 -1;42719 -1;42610 -1;42730 -1;42807 -1;4\
    2854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10828 B12672.80;26488 B12672.137;27382 B12672.145;29066 B12672.115;29615 B12672.86;29073 \
      B12672.130;29624 B12672.87;31867 B12672.116;32009 B12672.88;37150 B12672.138;37461 B1267\
      2.146;37675 B12672.119;37782 B12672.94;39381 B12672.132;39746 B12672.95;40134 B12672.120\
      \x3b40299 B12672.96;37169 B12672.139;37471 B12672.101;39391 B12672.123;39756 B12672.102;\
      37683 B12672.134;37789 B12672.103;40145 B12672.124;40307 B12672.104;42243 B12672.140;423\
      03 B12672.109;42599 B12672.127;42719 B12672.110;42610 B12672.136;42730 B12672.111;42807 \
      B12672.128;42854 B12672.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10825 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-295545) 33554432, degreeTerms% "10825 1;10827 -\
    1;28201 -1;28853 -1;29463 -1;30170 -1;32797 -1;33037 -1;33995 -1;34325 -1;37150 -1;37461 -1;37\
    675 -1;37782 -1;39381 -1;39746 -1;40134 -1;40299 -1;40923 -1;41090 -1;41289 -1;41425 -1;41300 \
    -1;41431 -1;41989 -1;42041 -1;42243 -1;42303 -1;42599 -1;42719 -1;42610 -1;42730 -1;42807 -1;4\
    2854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10827 B12672.80;28201 B12672.141;28853 B12672.89;29463 B12672.117;30170 B12672.90;32797 B12672\
    .131;33037 B12672.91;33995 B12672.118;34325 B12672.92;37150 B12672.138;37461 B12672.146;37675 \
    B12672.119;37782 B12672.94;39381 B12672.132;39746 B12672.95;40134 B12672.120;40299 B12672.96;4\
    0923 B12672.142;41090 B12672.105;41289 B12672.125;41425 B12672.106;41300 B12672.135;41431 B126\
    72.107;41989 B12672.126;42041 B12672.108;42243 B12672.140;42303 B12672.109;42599 B12672.127;42\
    719 B12672.110;42610 B12672.136;42730 B12672.111;42807 B12672.128;42854 B12672.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10825 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-239711) 33554432, degreeTerms% "10825 1;10826 -\
    1;28228 -1;28891 -1;32816 -1;33056 -1;29481 -1;30200 -1;34013 -1;34346 -1;37169 -1;37471 -1;39\
    391 -1;39756 -1;37683 -1;37789 -1;40145 -1;40307 -1;40923 -1;41090 -1;41289 -1;41425 -1;41300 \
    -1;41431 -1;41989 -1;42041 -1;42243 -1;42303 -1;42599 -1;42719 -1;42610 -1;42730 -1;42807 -1;4\
    2854 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10826 B12672.80;28228 B12672.143;28891 B12672.97;32816 B12672.121;33056 B12672.98;29481 B12672\
    .133;30200 B12672.99;34013 B12672.122;34346 B12672.100;37169 B12672.139;37471 B12672.101;3939\
    1 B12672.123;39756 B12672.102;37683 B12672.134;37789 B12672.103;40145 B12672.124;40307 B12672.\
    104;40923 B12672.142;41090 B12672.105;41289 B12672.125;41425 B12672.106;41300 B12672.135;4143\
    1 B12672.107;41989 B12672.126;42041 B12672.108;42243 B12672.140;42303 B12672.109;42599 B12672.\
    127;42719 B12672.110;42610 B12672.136;42730 B12672.111;42807 B12672.128;42854 B12672.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10832 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-782997) 67108864, degreeTerms% "10832 1;10836 -\
    1;18809 -1;20626 -2;21369 -1;27383 -1;29616 -2;32010 -1;28857 -2;30173 -2;33040 -2;34327 -2;37\
    463 -2;37783 -2;39747 -2;40300 -2;41091 -1;41426 -2;42042 -1;42304 -1;42720 -2;42855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10836 B12672.144;18809 B12672.81;20626 B12672.82;20626 B12672.83;21369 B12672.84;27383 B12672.\
    154;29616 B12672.86;29616 B12672.87;32010 B12672.88;28857 B12672.89;30173 B12672.90;33040 B126\
    72.91;34327 B12672.92;37463 B12672.146;37783 B12672.94;39747 B12672.95;40300 B12672.96;28857 B\
    12672.97;33040 B12672.98;30173 B12672.99;34327 B12672.100;37463 B12672.155;39747 B12672.102;37\
    783 B12672.103;40300 B12672.104;41091 B12672.105;41426 B12672.106;41426 B12672.107;42042 B1267\
    2.108;42304 B12672.109;42720 B12672.110;42720 B12672.111;42855 B12672.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10832 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-237193) 33554432, degreeTerms% "10832 1;10835 \
    -1;19717 -1;20626 -1;21271 -1;21369 -1;29067 -1;29616 -1;31868 -1;32010 -1;29466 -1;30173 -1;3\
    3997 -2;34327 -2;37676 -1;37783 -1;40135 -2;40300 -2;32799 -1;33040 -1;39382 -1;39747 -1;4129\
    0 -1;41426 -1;41990 -1;42042 -1;42600 -1;42720 -1;42808 -1;42855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10835 B12672.144;19717 B12672.113;20626 B12672.82;21271 B12672.114;21369 B12672.84;29067 B1267\
    2.115;29616 B12672.86;31868 B12672.116;32010 B12672.88;29466 B12672.117;30173 B12672.90;33997 \
    B12672.118;34327 B12672.92;37676 B12672.119;37783 B12672.94;40135 B12672.120;40300 B12672.96;3\
    2799 B12672.121;33040 B12672.98;33997 B12672.122;34327 B12672.100;39382 B12672.123;39747 B1267\
    2.102;40135 B12672.124;40300 B12672.104;41290 B12672.125;41426 B12672.106;41990 B12672.126;420\
    42 B12672.108;42600 B12672.127;42720 B12672.110;42808 B12672.128;42855 B12672.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10832 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-237193) 33554432, degreeTerms% "10832 1;10835 \
    -1;19717 -1;20626 -1;21271 -1;21369 -1;29067 -1;29616 -1;31868 -1;32010 -1;32799 -1;33040 -1;3\
    3997 -2;34327 -2;39382 -1;39747 -1;40135 -2;40300 -2;29466 -1;30173 -1;37676 -1;37783 -1;4129\
    0 -1;41426 -1;41990 -1;42042 -1;42600 -1;42720 -1;42808 -1;42855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10835 B12672.144;19717 B12672.113;20626 B12672.82;21271 B12672.114;21369 B12672.84;29067 B1267\
    2.115;29616 B12672.86;31868 B12672.116;32010 B12672.88;29466 B12672.117;30173 B12672.90;33997 \
    B12672.118;34327 B12672.92;37676 B12672.119;37783 B12672.94;40135 B12672.120;40300 B12672.96;3\
    2799 B12672.121;33040 B12672.98;33997 B12672.122;34327 B12672.100;39382 B12672.123;39747 B1267\
    2.102;40135 B12672.124;40300 B12672.104;41290 B12672.125;41426 B12672.106;41990 B12672.126;420\
    42 B12672.108;42600 B12672.127;42720 B12672.110;42808 B12672.128;42855 B12672.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10832 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-911087) 33554432, degreeTerms% "10832 1;10834 \
    -1;26489 -1;27383 -1;29067 -2;29616 -2;31868 -1;32010 -1;37152 -2;37463 -2;37676 -2;37783 -2;3\
    9382 -2;39747 -2;40135 -2;40300 -2;42244 -1;42304 -1;42600 -2;42720 -2;42808 -1;42855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10834 B12672.144;26489 B12672.137;27383 B12672.154;29067 B12672.115;29616 B12672.86;2906\
      7 B12672.130;29616 B12672.87;31868 B12672.116;32010 B12672.88;37152 B12672.138;37463 B12\
      672.146;37676 B12672.119;37783 B12672.94;39382 B12672.132;39747 B12672.95;40135 B12672.1\
      20;40300 B12672.96;37152 B12672.139;37463 B12672.155;39382 B12672.123;39747 B12672.102;3\
      7676 B12672.134;37783 B12672.103;40135 B12672.124;40300 B12672.104;42244 B12672.140;4230\
      4 B12672.109;42600 B12672.127;42720 B12672.110;42600 B12672.136;42720 B12672.111;42808 B\
      12672.128;42855 B12672.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10832 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-452987) 67108864, degreeTerms% "10832 1;10833 \
    -1;28204 -1;28857 -1;29466 -1;30173 -1;32799 -1;33040 -1;33997 -1;34327 -1;37152 -1;37463 -1;3\
    7676 -1;37783 -1;39382 -1;39747 -1;40135 -1;40300 -1;40924 -1;41091 -1;41290 -2;41426 -2;4199\
    0 -1;42042 -1;42244 -1;42304 -1;42600 -2;42720 -2;42808 -1;42855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10833 B12672.144;28204 B12672.141;28857 B12672.89;29466 B12672.117;30173 B12672.90;32799 \
      B12672.131;33040 B12672.91;33997 B12672.118;34327 B12672.92;37152 B12672.138;37463 B1267\
      2.146;37676 B12672.119;37783 B12672.94;39382 B12672.132;39747 B12672.95;40135 B12672.120\
      \x3b40300 B12672.96;40924 B12672.142;41091 B12672.105;41290 B12672.125;41426 B12672.106;\
      41290 B12672.135;41426 B12672.107;41990 B12672.126;42042 B12672.108;42244 B12672.140;423\
      04 B12672.109;42600 B12672.127;42720 B12672.110;42600 B12672.136;42720 B12672.111;42808 \
      B12672.128;42855 B12672.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10832 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-452987) 67108864, degreeTerms% "10832 1;10833 \
    -1;28204 -1;28857 -1;32799 -1;33040 -1;29466 -1;30173 -1;33997 -1;34327 -1;37152 -1;37463 -1;3\
    9382 -1;39747 -1;37676 -1;37783 -1;40135 -1;40300 -1;40924 -1;41091 -1;41290 -2;41426 -2;4199\
    0 -1;42042 -1;42244 -1;42304 -1;42600 -2;42720 -2;42808 -1;42855 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10833 B12672.144;28204 B12672.141;28857 B12672.89;29466 B12672.117;30173 B12672.90;32799 \
      B12672.131;33040 B12672.91;33997 B12672.118;34327 B12672.92;37152 B12672.138;37463 B1267\
      2.146;37676 B12672.119;37783 B12672.94;39382 B12672.132;39747 B12672.95;40135 B12672.120\
      \x3b40300 B12672.96;40924 B12672.142;41091 B12672.105;41290 B12672.125;41426 B12672.106;\
      41290 B12672.135;41426 B12672.107;41990 B12672.126;42042 B12672.108;42244 B12672.140;423\
      04 B12672.109;42600 B12672.127;42720 B12672.110;42600 B12672.136;42720 B12672.111;42808 \
      B12672.128;42855 B12672.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10837 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1304915) 67108864, degreeTerms% "10837 1;1\
    0843 -1;18811 -1;20627 -1;20634 -1;21370 -1;27385 -1;29617 -1;29625 -1;32011 -1;28858 -1;3\
    0174 -1;33041 -1;34328 -1;37465 -1;37784 -1;39748 -1;40301 -1;28892 -1;33057 -1;30201 -1;3\
    4347 -1;37472 -1;39757 -1;37790 -1;40308 -1;41093 -1;41427 -1;41433 -1;42043 -1;42308 -1;4\
    2725 -1;42735 -1;42858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10843 B12672.80;18811 B12672.81;20627 B12672.82;20634 B12672.83;21370 B12672.84;27385 B12672.1\
    45;29617 B12672.86;29625 B12672.87;32011 B12672.88;28858 B12672.89;30174 B12672.90;33041 B1267\
    2.91;34328 B12672.92;37465 B12672.146;37784 B12672.94;39748 B12672.95;40301 B12672.96;28892 B1\
    2672.97;33057 B12672.98;30201 B12672.99;34347 B12672.100;37472 B12672.101;39757 B12672.102;377\
    90 B12672.103;40308 B12672.104;41093 B12672.105;41427 B12672.106;41433 B12672.107;42043 B12672\
    .108;42308 B12672.109;42725 B12672.110;42735 B12672.111;42858 B12672.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12848
end
end

/- ENReplay.Batches.Degree.B0201 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12864


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10837 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-437103) 16777216, degreeTerms% "10837 1;10842 -\
    1;19677 -1;20627 -1;21264 -1;21370 -1;29061 -1;29617 -1;31869 -1;32011 -1;29429 -1;30174 -1;33\
    988 -1;34328 -1;37669 -1;37784 -1;40136 -1;40301 -1;32817 -1;33057 -1;33990 -1;34347 -1;39392 \
    -1;39757 -1;40146 -1;40308 -1;41292 -1;41427 -1;41992 -1;42043 -1;42605 -1;42725 -1;42811 -1;4\
    2858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10842 B12864.0;19677 B12864.1;20627 B12864.2;21264 B12864.3;21370 B12864.4;29061 B12864.5;2961\
    7 B12864.6;31869 B12864.7;32011 B12864.8;29429 B12864.9;30174 B12864.10;33988 B12864.11;34328 \
    B12864.12;37669 B12864.13;37784 B12864.14;40136 B12864.15;40301 B12864.16;32817 B12864.17;3305\
    7 B12864.18;33990 B12864.19;34347 B12864.20;39392 B12864.21;39757 B12864.22;40146 B12864.23;40\
    308 B12864.24;41292 B12864.25;41427 B12864.26;41992 B12864.27;42043 B12864.28;42605 B12864.29;\
    42725 B12864.30;42811 B12864.31;42858 B12864.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10837 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-505417) 33554432, degreeTerms% "10837 1;10841 -\
    1;19678 -1;20634 -1;21264 -1;21370 -1;29062 -1;29625 -1;31869 -1;32011 -1;32800 -1;33041 -1;33\
    988 -1;34328 -1;39383 -1;39748 -1;40136 -1;40301 -1;29432 -1;30201 -1;33990 -1;34347 -1;37670 \
    -1;37790 -1;40146 -1;40308 -1;41302 -1;41433 -1;41992 -1;42043 -1;42615 -1;42735 -1;42811 -1;4\
    2858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10841 B12864.0;19678 B12864.33;20634 B12864.34;21264 B12864.3;21370 B12864.4;29062 B12864\
      .35;29625 B12864.36;31869 B12864.7;32011 B12864.8;32800 B12864.37;33041 B12864.38;33988 \
      B12864.11;34328 B12864.12;39383 B12864.39;39748 B12864.40;40136 B12864.15;40301 B12864.1\
      6;29432 B12864.41;30201 B12864.42;33990 B12864.19;34347 B12864.20;37670 B12864.43;37790 \
      B12864.44;40146 B12864.23;40308 B12864.24;41302 B12864.45;41433 B12864.46;41992 B12864.2\
      7;42043 B12864.28;42615 B12864.47;42735 B12864.48;42811 B12864.31;42858 B12864.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10837 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-675371) 16777216, degreeTerms% "10837 1;10840 -\
    1;26490 -1;27385 -1;29061 -1;29617 -1;29062 -1;29625 -1;31869 -1;32011 -1;37154 -1;37465 -1;37\
    669 -1;37784 -1;39383 -1;39748 -1;40136 -1;40301 -1;37171 -1;37472 -1;39392 -1;39757 -1;37670 \
    -1;37790 -1;40146 -1;40308 -1;42248 -1;42308 -1;42605 -1;42725 -1;42615 -1;42735 -1;42811 -1;4\
    2858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10840 B12864.0;26490 B12864.49;27385 B12864.50;29061 B12864.5;29617 B12864.6;29062 B12864\
      .35;29625 B12864.36;31869 B12864.7;32011 B12864.8;37154 B12864.51;37465 B12864.52;37669 \
      B12864.13;37784 B12864.14;39383 B12864.39;39748 B12864.40;40136 B12864.15;40301 B12864.1\
      6;37171 B12864.53;37472 B12864.54;39392 B12864.21;39757 B12864.22;37670 B12864.43;37790 \
      B12864.44;40146 B12864.23;40308 B12864.24;42248 B12864.55;42308 B12864.56;42605 B12864.2\
      9;42725 B12864.30;42615 B12864.47;42735 B12864.48;42811 B12864.31;42858 B12864.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10837 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1390107) 33554432, degreeTerms% "10837 1;10\
    839 -1;28205 -1;28858 -1;29429 -1;30174 -1;32800 -1;33041 -1;33988 -1;34328 -1;37154 -1;37\
    465 -1;37669 -1;37784 -1;39383 -1;39748 -1;40136 -1;40301 -1;40926 -1;41093 -1;41292 -1;41\
    427 -1;41302 -1;41433 -1;41992 -1;42043 -1;42248 -1;42308 -1;42605 -1;42725 -1;42615 -1;42\
    735 -1;42811 -1;42858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10839 B12864.0;28205 B12864.57;28858 B12864.58;29429 B12864.9;30174 B12864.10;32800 B12864.37;\
    33041 B12864.38;33988 B12864.11;34328 B12864.12;37154 B12864.51;37465 B12864.52;37669 B12864.1\
    3;37784 B12864.14;39383 B12864.39;39748 B12864.40;40136 B12864.15;40301 B12864.16;40926 B12864\
    .59;41093 B12864.60;41292 B12864.25;41427 B12864.26;41302 B12864.45;41433 B12864.46;41992 B128\
    64.27;42043 B12864.28;42248 B12864.55;42308 B12864.56;42605 B12864.29;42725 B12864.30;42615 B1\
    2864.47;42735 B12864.48;42811 B12864.31;42858 B12864.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10837 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1514301) 33554432, degreeTerms% "10837 1;10\
    838 -1;28229 -1;28892 -1;32817 -1;33057 -1;29432 -1;30201 -1;33990 -1;34347 -1;37171 -1;37\
    472 -1;39392 -1;39757 -1;37670 -1;37790 -1;40146 -1;40308 -1;40926 -1;41093 -1;41292 -1;41\
    427 -1;41302 -1;41433 -1;41992 -1;42043 -1;42248 -1;42308 -1;42605 -1;42725 -1;42615 -1;42\
    735 -1;42811 -1;42858 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10838 B12864.0;28229 B12864.61;28892 B12864.62;32817 B12864.17;33057 B12864.18;29432 B128\
      64.41;30201 B12864.42;33990 B12864.19;34347 B12864.20;37171 B12864.53;37472 B12864.54;39\
      392 B12864.21;39757 B12864.22;37670 B12864.43;37790 B12864.44;40146 B12864.23;40308 B128\
      64.24;40926 B12864.59;41093 B12864.60;41292 B12864.25;41427 B12864.26;41302 B12864.45;41\
      433 B12864.46;41992 B12864.27;42043 B12864.28;42248 B12864.55;42308 B12864.56;42605 B128\
      64.29;42725 B12864.30;42615 B12864.47;42735 B12864.48;42811 B12864.31;42858 B12864.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10844 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-125277) 67108864, degreeTerms% "10844 1;10850 -\
    1;18812 -1;20628 -1;20638 -1;21371 -1;27384 -1;29618 -1;29629 -1;32012 -1;28859 -1;30176 -1;33\
    042 -1;34330 -1;37464 -1;37785 -1;39749 -1;40302 -1;28897 -1;33061 -1;30206 -1;34353 -1;37474 \
    -1;39761 -1;37793 -1;40312 -1;41095 -1;41428 -1;41438 -1;42044 -1;42309 -1;42726 -1;42738 -1;4\
    2859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10850 B12864.0;18812 B12864.63;20628 B12864.2;20638 B12864.34;21371 B12864.4;27384 B12864\
      .50;29618 B12864.6;29629 B12864.36;32012 B12864.8;28859 B12864.58;30176 B12864.10;33042 \
      B12864.38;34330 B12864.12;37464 B12864.52;37785 B12864.14;39749 B12864.40;40302 B12864.1\
      6;28897 B12864.62;33061 B12864.18;30206 B12864.42;34353 B12864.20;37474 B12864.54;39761 \
      B12864.22;37793 B12864.44;40312 B12864.24;41095 B12864.60;41428 B12864.64;41438 B12864.4\
      6;42044 B12864.65;42309 B12864.56;42726 B12864.30;42738 B12864.48;42859 B12864.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10844 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-117) 1048576, degreeTerms% "10844 1;10849 -1;19\
    686 -1;20628 -1;21268 -1;21371 -1;29052 -1;29618 -1;31870 -1;32012 -1;29439 -1;30176 -1;33999 \
    -1;34330 -1;37658 -1;37785 -1;40138 -1;40302 -1;32822 -1;33061 -1;34017 -1;34353 -1;39396 -1;3\
    9761 -1;40151 -1;40312 -1;41295 -1;41428 -1;41995 -1;42044 -1;42606 -1;42726 -1;42812 -1;4285\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10849 B12864.0;19686 B12864.1;20628 B12864.2;21268 B12864.66;21371 B12864.4;29052 B12864.5;296\
    18 B12864.6;31870 B12864.7;32012 B12864.8;29439 B12864.9;30176 B12864.10;33999 B12864.67;3433\
    0 B12864.12;37658 B12864.13;37785 B12864.14;40138 B12864.15;40302 B12864.16;32822 B12864.17;33\
    061 B12864.18;34017 B12864.68;34353 B12864.20;39396 B12864.21;39761 B12864.22;40151 B12864.23;\
    40312 B12864.24;41295 B12864.25;41428 B12864.64;41995 B12864.27;42044 B12864.65;42606 B12864.2\
    9;42726 B12864.30;42812 B12864.31;42859 B12864.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10844 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1600901) 67108864, degreeTerms% "10844 1;10\
    848 -1;19721 -1;20638 -1;21268 -1;21371 -1;29075 -1;29629 -1;31870 -1;32012 -1;32801 -1;33\
    042 -1;33999 -1;34330 -1;39384 -1;39749 -1;40138 -1;40302 -1;29484 -1;30206 -1;34017 -1;34\
    353 -1;37685 -1;37793 -1;40151 -1;40312 -1;41307 -1;41438 -1;41995 -1;42044 -1;42618 -1;42\
    738 -1;42812 -1;42859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10848 B12864.0;19721 B12864.33;20638 B12864.34;21268 B12864.66;21371 B12864.4;29075 B12864.69;\
    29629 B12864.36;31870 B12864.7;32012 B12864.8;32801 B12864.37;33042 B12864.38;33999 B12864.67;\
    34330 B12864.12;39384 B12864.39;39749 B12864.40;40138 B12864.15;40302 B12864.16;29484 B12864.4\
    1;30206 B12864.42;34017 B12864.68;34353 B12864.20;37685 B12864.70;37793 B12864.44;40151 B12864\
    .23;40312 B12864.24;41307 B12864.45;41438 B12864.46;41995 B12864.27;42044 B12864.65;42618 B128\
    64.47;42738 B12864.48;42812 B12864.31;42859 B12864.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10844 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (4265) 4194304, degreeTerms% "10844 1;10847 -1;26\
    471 -1;27384 -1;29052 -1;29618 -1;29075 -1;29629 -1;31870 -1;32012 -1;37153 -1;37464 -1;37658 \
    -1;37785 -1;39384 -1;39749 -1;40138 -1;40302 -1;37173 -1;37474 -1;39396 -1;39761 -1;37685 -1;3\
    7793 -1;40151 -1;40312 -1;42249 -1;42309 -1;42606 -1;42726 -1;42618 -1;42738 -1;42812 -1;4285\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10847 B12864.0;26471 B12864.49;27384 B12864.50;29052 B12864.5;29618 B12864.6;29075 B12864\
      .69;29629 B12864.36;31870 B12864.7;32012 B12864.8;37153 B12864.51;37464 B12864.52;37658 \
      B12864.13;37785 B12864.14;39384 B12864.39;39749 B12864.40;40138 B12864.15;40302 B12864.1\
      6;37173 B12864.53;37474 B12864.54;39396 B12864.21;39761 B12864.22;37685 B12864.70;37793 \
      B12864.44;40151 B12864.23;40312 B12864.24;42249 B12864.55;42309 B12864.56;42606 B12864.2\
      9;42726 B12864.30;42618 B12864.47;42738 B12864.48;42812 B12864.31;42859 B12864.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10844 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-97343) 67108864, degreeTerms% "10844 1;1084\
    6 -1;28206 -1;28859 -1;29439 -1;30176 -1;32801 -1;33042 -1;33999 -1;34330 -1;37153 -1;3746\
    4 -1;37658 -1;37785 -1;39384 -1;39749 -1;40138 -1;40302 -1;40928 -1;41095 -1;41295 -1;4142\
    8 -1;41307 -1;41438 -1;41995 -1;42044 -1;42249 -1;42309 -1;42606 -1;42726 -1;42618 -1;4273\
    8 -1;42812 -1;42859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10846 B12864.0;28206 B12864.57;28859 B12864.58;29439 B12864.9;30176 B12864.10;32801 B12864.37;\
    33042 B12864.38;33999 B12864.67;34330 B12864.12;37153 B12864.51;37464 B12864.52;37658 B12864.1\
    3;37785 B12864.14;39384 B12864.39;39749 B12864.40;40138 B12864.15;40302 B12864.16;40928 B12864\
    .59;41095 B12864.60;41295 B12864.25;41428 B12864.64;41307 B12864.45;41438 B12864.46;41995 B128\
    64.27;42044 B12864.65;42249 B12864.55;42309 B12864.56;42606 B12864.29;42726 B12864.30;42618 B1\
    2864.47;42738 B12864.48;42812 B12864.31;42859 B12864.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10844 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-139207) 4194304, degreeTerms% "10844 1;10845 -\
    1;28234 -1;28897 -1;32822 -1;33061 -1;29484 -1;30206 -1;34017 -1;34353 -1;37173 -1;37474 -1;39\
    396 -1;39761 -1;37685 -1;37793 -1;40151 -1;40312 -1;40928 -1;41095 -1;41295 -1;41428 -1;41307 \
    -1;41438 -1;41995 -1;42044 -1;42249 -1;42309 -1;42606 -1;42726 -1;42618 -1;42738 -1;42812 -1;4\
    2859 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10845 B12864.0;28234 B12864.61;28897 B12864.62;32822 B12864.17;33061 B12864.18;29484 B128\
      64.41;30206 B12864.42;34017 B12864.68;34353 B12864.20;37173 B12864.53;37474 B12864.54;39\
      396 B12864.21;39761 B12864.22;37685 B12864.70;37793 B12864.44;40151 B12864.23;40312 B128\
      64.24;40928 B12864.59;41095 B12864.60;41295 B12864.25;41428 B12864.64;41307 B12864.45;41\
      438 B12864.46;41995 B12864.27;42044 B12864.65;42249 B12864.55;42309 B12864.56;42606 B128\
      64.29;42726 B12864.30;42618 B12864.47;42738 B12864.48;42812 B12864.31;42859 B12864.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10851 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-987451) 67108864, degreeTerms% "10851 1;10\
    857 -1;18813 -1;20629 -1;20639 -1;21372 -1;27386 -1;29620 -1;29630 -1;32013 -1;28860 -1;30\
    177 -1;33043 -1;34331 -1;37466 -1;37786 -1;39750 -1;40303 -1;28895 -1;33060 -1;30205 -1;34\
    352 -1;37475 -1;39762 -1;37794 -1;40313 -1;41094 -1;41428 -1;41437 -1;42044 -1;42310 -1;42\
    727 -1;42739 -1;42860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10857 B12864.0;18813 B12864.63;20629 B12864.2;20639 B12864.34;21372 B12864.4;27386 B12864\
      .50;29620 B12864.6;29630 B12864.36;32013 B12864.8;28860 B12864.58;30177 B12864.10;33043 \
      B12864.38;34331 B12864.12;37466 B12864.52;37786 B12864.14;39750 B12864.40;40303 B12864.1\
      6;28895 B12864.62;33060 B12864.18;30205 B12864.42;34352 B12864.20;37475 B12864.54;39762 \
      B12864.22;37794 B12864.44;40313 B12864.24;41094 B12864.60;41428 B12864.26;41437 B12864.4\
      6;42044 B12864.28;42310 B12864.56;42727 B12864.30;42739 B12864.48;42860 B12864.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10851 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1159179) 67108864, degreeTerms% "10851 1;1\
    0856 -1;19694 -1;20629 -1;21273 -1;21372 -1;29069 -1;29620 -1;31872 -1;32013 -1;29456 -1;3\
    0177 -1;34000 -1;34331 -1;37678 -1;37786 -1;40139 -1;40303 -1;32820 -1;33060 -1;34016 -1;3\
    4352 -1;39397 -1;39762 -1;40152 -1;40313 -1;41294 -1;41428 -1;41994 -1;42044 -1;42607 -1;4\
    2727 -1;42813 -1;42860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10856 B12864.0;19694 B12864.1;20629 B12864.2;21273 B12864.71;21372 B12864.4;29069 B12864.72;29\
    620 B12864.6;31872 B12864.7;32013 B12864.8;29456 B12864.9;30177 B12864.10;34000 B12864.67;3433\
    1 B12864.12;37678 B12864.73;37786 B12864.14;40139 B12864.15;40303 B12864.16;32820 B12864.17;33\
    060 B12864.18;34016 B12864.68;34352 B12864.20;39397 B12864.21;39762 B12864.22;40152 B12864.23;\
    40313 B12864.24;41294 B12864.25;41428 B12864.26;41994 B12864.27;42044 B12864.28;42607 B12864.2\
    9;42727 B12864.30;42813 B12864.31;42860 B12864.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10851 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1247589) 67108864, degreeTerms% "10851 1;1\
    0855 -1;19722 -1;20639 -1;21273 -1;21372 -1;29076 -1;29630 -1;31872 -1;32013 -1;32802 -1;3\
    3043 -1;34000 -1;34331 -1;39385 -1;39750 -1;40139 -1;40303 -1;29482 -1;30205 -1;34016 -1;3\
    4352 -1;37686 -1;37794 -1;40152 -1;40313 -1;41306 -1;41437 -1;41994 -1;42044 -1;42619 -1;4\
    2739 -1;42813 -1;42860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10855 B12864.0;19722 B12864.33;20639 B12864.34;21273 B12864.71;21372 B12864.4;29076 B12864.69;\
    29630 B12864.36;31872 B12864.7;32013 B12864.8;32802 B12864.37;33043 B12864.38;34000 B12864.67;\
    34331 B12864.12;39385 B12864.39;39750 B12864.40;40139 B12864.15;40303 B12864.16;29482 B12864.4\
    1;30205 B12864.42;34016 B12864.68;34352 B12864.20;37686 B12864.70;37794 B12864.44;40152 B12864\
    .23;40313 B12864.24;41306 B12864.45;41437 B12864.46;41994 B12864.27;42044 B12864.28;42619 B128\
    64.47;42739 B12864.48;42813 B12864.31;42860 B12864.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10851 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1269241) 67108864, degreeTerms% "10851 1;1\
    0854 -1;26491 -1;27386 -1;29069 -1;29620 -1;29076 -1;29630 -1;31872 -1;32013 -1;37155 -1;3\
    7466 -1;37678 -1;37786 -1;39385 -1;39750 -1;40139 -1;40303 -1;37175 -1;37475 -1;39397 -1;3\
    9762 -1;37686 -1;37794 -1;40152 -1;40313 -1;42250 -1;42310 -1;42607 -1;42727 -1;42619 -1;4\
    2739 -1;42813 -1;42860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10854 B12864.0;26491 B12864.49;27386 B12864.50;29069 B12864.72;29620 B12864.6;29076 B12864.69;\
    29630 B12864.36;31872 B12864.7;32013 B12864.8;37155 B12864.51;37466 B12864.52;37678 B12864.73;\
    37786 B12864.14;39385 B12864.39;39750 B12864.40;40139 B12864.15;40303 B12864.16;37175 B12864.5\
    3;37475 B12864.54;39397 B12864.21;39762 B12864.22;37686 B12864.70;37794 B12864.44;40152 B12864\
    .23;40313 B12864.24;42250 B12864.55;42310 B12864.56;42607 B12864.29;42727 B12864.30;42619 B128\
    64.47;42739 B12864.48;42813 B12864.31;42860 B12864.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10851 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-930557) 67108864, degreeTerms% "10851 1;10\
    853 -1;28207 -1;28860 -1;29456 -1;30177 -1;32802 -1;33043 -1;34000 -1;34331 -1;37155 -1;37\
    466 -1;37678 -1;37786 -1;39385 -1;39750 -1;40139 -1;40303 -1;40927 -1;41094 -1;41294 -1;41\
    428 -1;41306 -1;41437 -1;41994 -1;42044 -1;42250 -1;42310 -1;42607 -1;42727 -1;42619 -1;42\
    739 -1;42813 -1;42860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10853 B12864.0;28207 B12864.57;28860 B12864.58;29456 B12864.9;30177 B12864.10;32802 B12864.37;\
    33043 B12864.38;34000 B12864.67;34331 B12864.12;37155 B12864.51;37466 B12864.52;37678 B12864.7\
    3;37786 B12864.14;39385 B12864.39;39750 B12864.40;40139 B12864.15;40303 B12864.16;40927 B12864\
    .59;41094 B12864.60;41294 B12864.25;41428 B12864.26;41306 B12864.45;41437 B12864.46;41994 B128\
    64.27;42044 B12864.28;42250 B12864.55;42310 B12864.56;42607 B12864.29;42727 B12864.30;42619 B1\
    2864.47;42739 B12864.48;42813 B12864.31;42860 B12864.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12880


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10851 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1494089) 67108864, degreeTerms% "10851 1;10\
    852 -1;28232 -1;28895 -1;32820 -1;33060 -1;29482 -1;30205 -1;34016 -1;34352 -1;37175 -1;37\
    475 -1;39397 -1;39762 -1;37686 -1;37794 -1;40152 -1;40313 -1;40927 -1;41094 -1;41294 -1;41\
    428 -1;41306 -1;41437 -1;41994 -1;42044 -1;42250 -1;42310 -1;42607 -1;42727 -1;42619 -1;42\
    739 -1;42813 -1;42860 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10852 B12864.0;28232 B12864.61;28895 B12864.62;32820 B12864.17;33060 B12864.18;29482 B128\
      64.41;30205 B12864.42;34016 B12864.68;34352 B12864.20;37175 B12864.53;37475 B12864.54;39\
      397 B12864.21;39762 B12864.22;37686 B12864.70;37794 B12864.44;40152 B12864.23;40313 B128\
      64.24;40927 B12864.59;41094 B12864.60;41294 B12864.25;41428 B12864.26;41306 B12864.45;41\
      437 B12864.46;41994 B12864.27;42044 B12864.28;42250 B12864.55;42310 B12864.56;42607 B128\
      64.29;42727 B12864.30;42619 B12864.47;42739 B12864.48;42813 B12864.31;42860 B12864.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10858 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (219561) 33554432, degreeTerms% "10858 1;1086\
    4 -1;18814 -1;20630 -1;20635 -1;21373 -1;27385 -1;29621 -1;29626 -1;32014 -1;28863 -1;3017\
    9 -1;33046 -1;34334 -1;37467 -1;37787 -1;39752 -1;40305 -1;28893 -1;33058 -1;30203 -1;3434\
    9 -1;37472 -1;39758 -1;37791 -1;40309 -1;41097 -1;41430 -1;41436 -1;42047 -1;42311 -1;4272\
    8 -1;42736 -1;42861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10864 B12864.0;18814 B12864.63;20630 B12864.2;20635 B12864.34;21373 B12864.4;27385 B12864\
      .74;29621 B12864.6;29626 B12864.36;32014 B12864.8;28863 B12864.58;30179 B12864.10;33046 \
      B12864.38;34334 B12864.12;37467 B12864.52;37787 B12864.14;39752 B12864.40;40305 B12864.1\
      6;28893 B12864.62;33058 B12864.18;30203 B12864.42;34349 B12864.20;37472 B12864.75;39758 \
      B12864.22;37791 B12864.44;40309 B12864.24;41097 B12864.60;41430 B12864.26;41436 B12864.4\
      6;42047 B12864.28;42311 B12864.56;42728 B12864.30;42736 B12864.48;42861 B12864.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10858 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (278789) 33554432, degreeTerms% "10858 1;1086\
    3 -1;19718 -1;20630 -1;21269 -1;21373 -1;29070 -1;29621 -1;31873 -1;32014 -1;29469 -1;3017\
    9 -1;34003 -1;34334 -1;37679 -1;37787 -1;40141 -1;40305 -1;32818 -1;33058 -1;34008 -1;3434\
    9 -1;39393 -1;39758 -1;40148 -1;40309 -1;41297 -1;41430 -1;41998 -1;42047 -1;42608 -1;4272\
    8 -1;42814 -1;42861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10863 B12864.0;19718 B12864.1;20630 B12864.2;21269 B12864.76;21373 B12864.4;29070 B12864.72;29\
    621 B12864.6;31873 B12864.7;32014 B12864.8;29469 B12864.9;30179 B12864.10;34003 B12864.67;3433\
    4 B12864.12;37679 B12864.73;37787 B12864.14;40141 B12864.15;40305 B12864.16;32818 B12864.17;33\
    058 B12864.18;34008 B12864.19;34349 B12864.20;39393 B12864.21;39758 B12864.22;40148 B12864.23;\
    40309 B12864.24;41297 B12864.25;41430 B12864.26;41998 B12864.27;42047 B12864.28;42608 B12864.2\
    9;42728 B12864.30;42814 B12864.31;42861 B12864.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10858 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-90131) 67108864, degreeTerms% "10858 1;1086\
    2 -1;19687 -1;20635 -1;21269 -1;21373 -1;29053 -1;29626 -1;31873 -1;32014 -1;32805 -1;3304\
    6 -1;34003 -1;34334 -1;39387 -1;39752 -1;40141 -1;40305 -1;29442 -1;30203 -1;34008 -1;3434\
    9 -1;37660 -1;37791 -1;40148 -1;40309 -1;41305 -1;41436 -1;41998 -1;42047 -1;42616 -1;4273\
    6 -1;42814 -1;42861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10862 B12864.0;19687 B12864.33;20635 B12864.34;21269 B12864.76;21373 B12864.4;29053 B12864.35;\
    29626 B12864.36;31873 B12864.7;32014 B12864.8;32805 B12864.37;33046 B12864.38;34003 B12864.67;\
    34334 B12864.12;39387 B12864.39;39752 B12864.40;40141 B12864.15;40305 B12864.16;29442 B12864.4\
    1;30203 B12864.42;34008 B12864.19;34349 B12864.20;37660 B12864.43;37791 B12864.44;40148 B12864\
    .23;40309 B12864.24;41305 B12864.45;41436 B12864.46;41998 B12864.27;42047 B12864.28;42616 B128\
    64.47;42736 B12864.48;42814 B12864.31;42861 B12864.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10858 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (197627) 67108864, degreeTerms% "10858 1;1086\
    1 -1;26472 -1;27385 -1;29070 -1;29621 -1;29053 -1;29626 -1;31873 -1;32014 -1;37156 -1;3746\
    7 -1;37679 -1;37787 -1;39387 -1;39752 -1;40141 -1;40305 -1;37170 -1;37472 -1;39393 -1;3975\
    8 -1;37660 -1;37791 -1;40148 -1;40309 -1;42251 -1;42311 -1;42608 -1;42728 -1;42616 -1;4273\
    6 -1;42814 -1;42861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10861 B12864.0;26472 B12864.77;27385 B12864.74;29070 B12864.72;29621 B12864.6;29053 B12864.35;\
    29626 B12864.36;31873 B12864.7;32014 B12864.8;37156 B12864.51;37467 B12864.52;37679 B12864.73;\
    37787 B12864.14;39387 B12864.39;39752 B12864.40;40141 B12864.15;40305 B12864.16;37170 B12864.5\
    3;37472 B12864.75;39393 B12864.21;39758 B12864.22;37660 B12864.43;37791 B12864.44;40148 B12864\
    .23;40309 B12864.24;42251 B12864.55;42311 B12864.56;42608 B12864.29;42728 B12864.30;42616 B128\
    64.47;42736 B12864.48;42814 B12864.31;42861 B12864.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10858 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (170479) 67108864, degreeTerms% "10858 1;1086\
    0 -1;28210 -1;28863 -1;29469 -1;30179 -1;32805 -1;33046 -1;34003 -1;34334 -1;37156 -1;3746\
    7 -1;37679 -1;37787 -1;39387 -1;39752 -1;40141 -1;40305 -1;40930 -1;41097 -1;41297 -1;4143\
    0 -1;41305 -1;41436 -1;41998 -1;42047 -1;42251 -1;42311 -1;42608 -1;42728 -1;42616 -1;4273\
    6 -1;42814 -1;42861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10860 B12864.0;28210 B12864.57;28863 B12864.58;29469 B12864.9;30179 B12864.10;32805 B12864.37;\
    33046 B12864.38;34003 B12864.67;34334 B12864.12;37156 B12864.51;37467 B12864.52;37679 B12864.7\
    3;37787 B12864.14;39387 B12864.39;39752 B12864.40;40141 B12864.15;40305 B12864.16;40930 B12864\
    .59;41097 B12864.60;41297 B12864.25;41430 B12864.26;41305 B12864.45;41436 B12864.46;41998 B128\
    64.27;42047 B12864.28;42251 B12864.55;42311 B12864.56;42608 B12864.29;42728 B12864.30;42616 B1\
    2864.47;42736 B12864.48;42814 B12864.31;42861 B12864.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10858 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-244367) 67108864, degreeTerms% "10858 1;10859 -\
    1;28230 -1;28893 -1;32818 -1;33058 -1;29442 -1;30203 -1;34008 -1;34349 -1;37170 -1;37472 -1;39\
    393 -1;39758 -1;37660 -1;37791 -1;40148 -1;40309 -1;40930 -1;41097 -1;41297 -1;41430 -1;41305 \
    -1;41436 -1;41998 -1;42047 -1;42251 -1;42311 -1;42608 -1;42728 -1;42616 -1;42736 -1;42814 -1;4\
    2861 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10859 B12864.0;28230 B12864.61;28893 B12864.62;32818 B12864.17;33058 B12864.18;29442 B128\
      64.41;30203 B12864.42;34008 B12864.19;34349 B12864.20;37170 B12864.53;37472 B12864.75;39\
      393 B12864.21;39758 B12864.22;37660 B12864.43;37791 B12864.44;40148 B12864.23;40309 B128\
      64.24;40930 B12864.59;41097 B12864.60;41297 B12864.25;41430 B12864.26;41305 B12864.45;41\
      436 B12864.46;41998 B12864.27;42047 B12864.28;42251 B12864.55;42311 B12864.56;42608 B128\
      64.29;42728 B12864.30;42616 B12864.47;42736 B12864.48;42814 B12864.31;42861 B12864.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10865 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-468115) 33554432, degreeTerms% "10865 1;10871 -\
    1;18815 -1;20631 -1;20636 -1;21374 -1;27387 -1;29622 -1;29628 -1;32015 -1;28861 -1;30178 -1;33\
    044 -1;34333 -1;37469 -1;37788 -1;39753 -1;40306 -1;28894 -1;33059 -1;30204 -1;34350 -1;37473 \
    -1;39759 -1;37792 -1;40310 -1;41096 -1;41429 -1;41435 -1;42046 -1;42312 -1;42729 -1;42737 -1;4\
    2862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10871 B12864.0;18815 B12864.63;20631 B12864.2;20636 B12864.34;21374 B12864.4;27387 B12864\
      .50;29622 B12864.6;29628 B12864.36;32015 B12864.8;28861 B12864.58;30178 B12864.10;33044 \
      B12864.38;34333 B12864.12;37469 B12864.52;37788 B12864.14;39753 B12864.40;40306 B12864.1\
      6;28894 B12864.62;33059 B12864.18;30204 B12864.42;34350 B12864.20;37473 B12864.54;39759 \
      B12864.22;37792 B12864.44;40310 B12864.24;41096 B12864.60;41429 B12864.26;41435 B12864.4\
      6;42046 B12864.28;42312 B12864.56;42729 B12864.30;42737 B12864.48;42862 B12864.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10865 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1156367) 33554432, degreeTerms% "10865 1;10\
    870 -1;19719 -1;20631 -1;21274 -1;21374 -1;29071 -1;29622 -1;31875 -1;32015 -1;29467 -1;30\
    178 -1;34002 -1;34333 -1;37680 -1;37788 -1;40142 -1;40306 -1;32819 -1;33059 -1;34014 -1;34\
    350 -1;39394 -1;39759 -1;40149 -1;40310 -1;41296 -1;41429 -1;41997 -1;42046 -1;42609 -1;42\
    729 -1;42815 -1;42862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10870 B12864.0;19719 B12864.1;20631 B12864.2;21274 B12864.71;21374 B12864.4;29071 B12864.72;29\
    622 B12864.6;31875 B12864.7;32015 B12864.8;29467 B12864.9;30178 B12864.10;34002 B12864.67;3433\
    3 B12864.12;37680 B12864.73;37788 B12864.14;40142 B12864.15;40306 B12864.16;32819 B12864.17;33\
    059 B12864.18;34014 B12864.68;34350 B12864.20;39394 B12864.21;39759 B12864.22;40149 B12864.23;\
    40310 B12864.24;41296 B12864.25;41429 B12864.26;41997 B12864.27;42046 B12864.28;42609 B12864.2\
    9;42729 B12864.30;42815 B12864.31;42862 B12864.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10865 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-504995) 33554432, degreeTerms% "10865 1;10869 -\
    1;19695 -1;20636 -1;21274 -1;21374 -1;29074 -1;29628 -1;31875 -1;32015 -1;32803 -1;33044 -1;34\
    002 -1;34333 -1;39388 -1;39753 -1;40142 -1;40306 -1;29459 -1;30204 -1;34014 -1;34350 -1;37684 \
    -1;37792 -1;40149 -1;40310 -1;41304 -1;41435 -1;41997 -1;42046 -1;42617 -1;42737 -1;42815 -1;4\
    2862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10869 B12864.0;19695 B12864.33;20636 B12864.34;21274 B12864.71;21374 B12864.4;29074 B12864.69;\
    29628 B12864.36;31875 B12864.7;32015 B12864.8;32803 B12864.37;33044 B12864.38;34002 B12864.67;\
    34333 B12864.12;39388 B12864.39;39753 B12864.40;40142 B12864.15;40306 B12864.16;29459 B12864.4\
    1;30204 B12864.42;34014 B12864.68;34350 B12864.20;37684 B12864.70;37792 B12864.44;40149 B12864\
    .23;40310 B12864.24;41304 B12864.45;41435 B12864.46;41997 B12864.27;42046 B12864.28;42617 B128\
    64.47;42737 B12864.48;42815 B12864.31;42862 B12864.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10865 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1518779) 67108864, degreeTerms% "10865 1;1\
    0868 -1;26492 -1;27387 -1;29071 -1;29622 -1;29074 -1;29628 -1;31875 -1;32015 -1;37158 -1;3\
    7469 -1;37680 -1;37788 -1;39388 -1;39753 -1;40142 -1;40306 -1;37172 -1;37473 -1;39394 -1;3\
    9759 -1;37684 -1;37792 -1;40149 -1;40310 -1;42252 -1;42312 -1;42609 -1;42729 -1;42617 -1;4\
    2737 -1;42815 -1;42862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10868 B12864.0;26492 B12864.49;27387 B12864.50;29071 B12864.72;29622 B12864.6;29074 B12864.69;\
    29628 B12864.36;31875 B12864.7;32015 B12864.8;37158 B12864.51;37469 B12864.52;37680 B12864.73;\
    37788 B12864.14;39388 B12864.39;39753 B12864.40;40142 B12864.15;40306 B12864.16;37172 B12864.5\
    3;37473 B12864.54;39394 B12864.21;39759 B12864.22;37684 B12864.70;37792 B12864.44;40149 B12864\
    .23;40310 B12864.24;42252 B12864.55;42312 B12864.56;42609 B12864.29;42729 B12864.30;42617 B128\
    64.47;42737 B12864.48;42815 B12864.31;42862 B12864.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10865 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1392183) 67108864, degreeTerms% "10865 1;1\
    0867 -1;28208 -1;28861 -1;29467 -1;30178 -1;32803 -1;33044 -1;34002 -1;34333 -1;37158 -1;3\
    7469 -1;37680 -1;37788 -1;39388 -1;39753 -1;40142 -1;40306 -1;40929 -1;41096 -1;41296 -1;4\
    1429 -1;41304 -1;41435 -1;41997 -1;42046 -1;42252 -1;42312 -1;42609 -1;42729 -1;42617 -1;4\
    2737 -1;42815 -1;42862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10867 B12864.0;28208 B12864.57;28861 B12864.58;29467 B12864.9;30178 B12864.10;32803 B12864.37;\
    33044 B12864.38;34002 B12864.67;34333 B12864.12;37158 B12864.51;37469 B12864.52;37680 B12864.7\
    3;37788 B12864.14;39388 B12864.39;39753 B12864.40;40142 B12864.15;40306 B12864.16;40929 B12864\
    .59;41096 B12864.60;41296 B12864.25;41429 B12864.26;41304 B12864.45;41435 B12864.46;41997 B128\
    64.27;42046 B12864.28;42252 B12864.55;42312 B12864.56;42609 B12864.29;42729 B12864.30;42617 B1\
    2864.47;42737 B12864.48;42815 B12864.31;42862 B12864.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10865 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2333709) 67108864, degreeTerms% "10865 1;1\
    0866 -1;28231 -1;28894 -1;32819 -1;33059 -1;29459 -1;30204 -1;34014 -1;34350 -1;37172 -1;3\
    7473 -1;39394 -1;39759 -1;37684 -1;37792 -1;40149 -1;40310 -1;40929 -1;41096 -1;41296 -1;4\
    1429 -1;41304 -1;41435 -1;41997 -1;42046 -1;42252 -1;42312 -1;42609 -1;42729 -1;42617 -1;4\
    2737 -1;42815 -1;42862 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10866 B12864.0;28231 B12864.61;28894 B12864.62;32819 B12864.17;33059 B12864.18;29459 B128\
      64.41;30204 B12864.42;34014 B12864.68;34350 B12864.20;37172 B12864.53;37473 B12864.54;39\
      394 B12864.21;39759 B12864.22;37684 B12864.70;37792 B12864.44;40149 B12864.23;40310 B128\
      64.24;40929 B12864.59;41096 B12864.60;41296 B12864.25;41429 B12864.26;41304 B12864.45;41\
      435 B12864.46;41997 B12864.27;42046 B12864.28;42252 B12864.55;42312 B12864.56;42609 B128\
      64.29;42729 B12864.30;42617 B12864.47;42737 B12864.48;42815 B12864.31;42862 B12864.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10872 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-481955) 33554432, degreeTerms% "10872 1;10876 \
    -1;18820 -1;20640 -2;21375 -1;27388 -1;29632 -2;32017 -1;28898 -2;30208 -2;33063 -2;34355 -2;3\
    7477 -2;37795 -2;39765 -2;40314 -2;41105 -1;41441 -2;42048 -1;42325 -1;42770 -2;42863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10876 B12864.78;18820 B12864.63;20640 B12864.2;20640 B12864.34;21375 B12864.4;27388 B12864.79;\
    29632 B12864.6;29632 B12864.36;32017 B12864.8;28898 B12864.58;30208 B12864.10;33063 B12864.38;\
    34355 B12864.12;37477 B12864.80;37795 B12864.14;39765 B12864.40;40314 B12864.16;28898 B12864.6\
    2;33063 B12864.18;30208 B12864.42;34355 B12864.20;37477 B12864.54;39765 B12864.22;37795 B12864\
    .44;40314 B12864.24;41105 B12864.60;41441 B12864.26;41441 B12864.46;42048 B12864.28;42325 B128\
    64.56;42770 B12864.30;42770 B12864.48;42863 B12864.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10872 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-628437) 67108864, degreeTerms% "10872 1;10875 \
    -1;19671 -1;20640 -1;21258 -1;21375 -1;29057 -1;29632 -1;31877 -1;32017 -1;29425 -1;30208 -1;3\
    3983 -2;34355 -2;37665 -1;37795 -1;40155 -2;40314 -2;32824 -1;33063 -1;39400 -1;39765 -1;4131\
    9 -1;41441 -1;42007 -1;42048 -1;42650 -1;42770 -1;42816 -1;42863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10875 B12864.78;19671 B12864.1;20640 B12864.2;21258 B12864.81;21375 B12864.4;29057 B12864.5;29\
    632 B12864.6;31877 B12864.7;32017 B12864.8;29425 B12864.9;30208 B12864.10;33983 B12864.11;3435\
    5 B12864.12;37665 B12864.13;37795 B12864.14;40155 B12864.15;40314 B12864.16;32824 B12864.17;33\
    063 B12864.18;33983 B12864.19;34355 B12864.20;39400 B12864.21;39765 B12864.22;40155 B12864.23;\
    40314 B12864.24;41319 B12864.25;41441 B12864.26;42007 B12864.27;42048 B12864.28;42650 B12864.2\
    9;42770 B12864.30;42816 B12864.31;42863 B12864.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10872 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-628437) 67108864, degreeTerms% "10872 1;10875 \
    -1;19671 -1;20640 -1;21258 -1;21375 -1;29057 -1;29632 -1;31877 -1;32017 -1;32824 -1;33063 -1;3\
    3983 -2;34355 -2;39400 -1;39765 -1;40155 -2;40314 -2;29425 -1;30208 -1;37665 -1;37795 -1;4131\
    9 -1;41441 -1;42007 -1;42048 -1;42650 -1;42770 -1;42816 -1;42863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10875 B12864.78;19671 B12864.1;20640 B12864.2;21258 B12864.81;21375 B12864.4;29057 B12864.5;29\
    632 B12864.6;31877 B12864.7;32017 B12864.8;29425 B12864.9;30208 B12864.10;33983 B12864.11;3435\
    5 B12864.12;37665 B12864.13;37795 B12864.14;40155 B12864.15;40314 B12864.16;32824 B12864.17;33\
    063 B12864.18;33983 B12864.19;34355 B12864.20;39400 B12864.21;39765 B12864.22;40155 B12864.23;\
    40314 B12864.24;41319 B12864.25;41441 B12864.26;42007 B12864.27;42048 B12864.28;42650 B12864.2\
    9;42770 B12864.30;42816 B12864.31;42863 B12864.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12896


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10872 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-450331) 67108864, degreeTerms% "10872 1;10874 -\
    1;26493 -1;27388 -1;29057 -2;29632 -2;31877 -1;32017 -1;37184 -2;37477 -2;37665 -2;37795 -2;39\
    400 -2;39765 -2;40155 -2;40314 -2;42265 -1;42325 -1;42650 -2;42770 -2;42816 -1;42863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10874 B12864.78;26493 B12864.49;27388 B12864.79;29057 B12864.5;29632 B12864.6;29057 B12864.35;\
    29632 B12864.36;31877 B12864.7;32017 B12864.8;37184 B12864.51;37477 B12864.80;37665 B12864.13;\
    37795 B12864.14;39400 B12864.39;39765 B12864.40;40155 B12864.15;40314 B12864.16;37184 B12864.5\
    3;37477 B12864.54;39400 B12864.21;39765 B12864.22;37665 B12864.43;37795 B12864.44;40155 B12864\
    .23;40314 B12864.24;42265 B12864.55;42325 B12864.56;42650 B12864.29;42770 B12864.30;42650 B128\
    64.47;42770 B12864.48;42816 B12864.31;42863 B12864.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10872 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-564423) 67108864, degreeTerms% "10872 1;10873 -\
    1;28235 -1;28898 -1;29425 -1;30208 -1;32824 -1;33063 -1;33983 -1;34355 -1;37184 -1;37477 -1;37\
    665 -1;37795 -1;39400 -1;39765 -1;40155 -1;40314 -1;40938 -1;41105 -1;41319 -2;41441 -2;42007 \
    -1;42048 -1;42265 -1;42325 -1;42650 -2;42770 -2;42816 -1;42863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10873 B12864.78;28235 B12864.57;28898 B12864.58;29425 B12864.9;30208 B12864.10;32824 B128\
      64.37;33063 B12864.38;33983 B12864.11;34355 B12864.12;37184 B12864.51;37477 B12864.80;37\
      665 B12864.13;37795 B12864.14;39400 B12864.39;39765 B12864.40;40155 B12864.15;40314 B128\
      64.16;40938 B12864.59;41105 B12864.60;41319 B12864.25;41441 B12864.26;41319 B12864.45;41\
      441 B12864.46;42007 B12864.27;42048 B12864.28;42265 B12864.55;42325 B12864.56;42650 B128\
      64.29;42770 B12864.30;42650 B12864.47;42770 B12864.48;42816 B12864.31;42863 B12864.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10872 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-564423) 67108864, degreeTerms% "10872 1;10873 -\
    1;28235 -1;28898 -1;32824 -1;33063 -1;29425 -1;30208 -1;33983 -1;34355 -1;37184 -1;37477 -1;39\
    400 -1;39765 -1;37665 -1;37795 -1;40155 -1;40314 -1;40938 -1;41105 -1;41319 -2;41441 -2;42007 \
    -1;42048 -1;42265 -1;42325 -1;42650 -2;42770 -2;42816 -1;42863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10873 B12864.78;28235 B12864.57;28898 B12864.58;29425 B12864.9;30208 B12864.10;32824 B128\
      64.37;33063 B12864.38;33983 B12864.11;34355 B12864.12;37184 B12864.51;37477 B12864.80;37\
      665 B12864.13;37795 B12864.14;39400 B12864.39;39765 B12864.40;40155 B12864.15;40314 B128\
      64.16;40938 B12864.59;41105 B12864.60;41319 B12864.25;41441 B12864.26;41319 B12864.45;41\
      441 B12864.46;42007 B12864.27;42048 B12864.28;42265 B12864.55;42325 B12864.56;42650 B128\
      64.29;42770 B12864.30;42650 B12864.47;42770 B12864.48;42816 B12864.31;42863 B12864.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10877 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-117573) 8388608, degreeTerms% "10877 1;1088\
    3 -1;18821 -1;20641 -1;20643 -1;21376 -1;27389 -1;29633 -1;29636 -1;32018 -1;28899 -1;3021\
    0 -1;33064 -1;34357 -1;37478 -1;37797 -1;39766 -1;40316 -1;28903 -1;33067 -1;30213 -1;3436\
    1 -1;37480 -1;39769 -1;37799 -1;40319 -1;41107 -1;41444 -1;41446 -1;42051 -1;42326 -1;4277\
    1 -1;42773 -1;42864 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10883 B12864.0;18821 B12864.63;20641 B12864.2;20643 B12864.34;21376 B12864.4;27389 B12864\
      .79;29633 B12864.6;29636 B12864.36;32018 B12864.8;28899 B12864.58;30210 B12864.10;33064 \
      B12864.38;34357 B12864.12;37478 B12864.80;37797 B12864.14;39766 B12864.40;40316 B12864.1\
      6;28903 B12864.62;33067 B12864.18;30213 B12864.42;34361 B12864.20;37480 B12864.54;39769 \
      B12864.22;37799 B12864.44;40319 B12864.24;41107 B12864.60;41444 B12864.26;41446 B12864.4\
      6;42051 B12864.28;42326 B12864.56;42771 B12864.30;42773 B12864.48;42864 B12864.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10877 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-720393) 67108864, degreeTerms% "10877 1;10882 -\
    1;19672 -1;20641 -1;21260 -1;21376 -1;29047 -1;29633 -1;31878 -1;32018 -1;29426 -1;30210 -1;33\
    985 -1;34357 -1;37654 -1;37797 -1;40157 -1;40316 -1;32829 -1;33067 -1;33993 -1;34361 -1;39404 \
    -1;39769 -1;40160 -1;40319 -1;41322 -1;41444 -1;42010 -1;42051 -1;42651 -1;42771 -1;42817 -1;4\
    2864 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10882 B12864.0;19672 B12864.1;20641 B12864.2;21260 B12864.3;21376 B12864.4;29047 B12864.5;2963\
    3 B12864.6;31878 B12864.7;32018 B12864.8;29426 B12864.9;30210 B12864.10;33985 B12864.11;34357 \
    B12864.12;37654 B12864.13;37797 B12864.14;40157 B12864.15;40316 B12864.16;32829 B12864.17;3306\
    7 B12864.18;33993 B12864.19;34361 B12864.20;39404 B12864.21;39769 B12864.22;40160 B12864.23;40\
    319 B12864.24;41322 B12864.25;41444 B12864.26;42010 B12864.27;42051 B12864.28;42651 B12864.29;\
    42771 B12864.30;42817 B12864.31;42864 B12864.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10877 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-109393) 8388608, degreeTerms% "10877 1;1088\
    1 -1;19679 -1;20643 -1;21260 -1;21376 -1;29063 -1;29636 -1;31878 -1;32018 -1;32825 -1;3306\
    4 -1;33985 -1;34357 -1;39401 -1;39766 -1;40157 -1;40316 -1;29435 -1;30213 -1;33993 -1;3436\
    1 -1;37671 -1;37799 -1;40160 -1;40319 -1;41324 -1;41446 -1;42010 -1;42051 -1;42653 -1;4277\
    3 -1;42817 -1;42864 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10881 B12864.0;19679 B12864.33;20643 B12864.34;21260 B12864.3;21376 B12864.4;29063 B12864\
      .35;29636 B12864.36;31878 B12864.7;32018 B12864.8;32825 B12864.37;33064 B12864.38;33985 \
      B12864.11;34357 B12864.12;39401 B12864.39;39766 B12864.40;40157 B12864.15;40316 B12864.1\
      6;29435 B12864.41;30213 B12864.42;33993 B12864.19;34361 B12864.20;37671 B12864.43;37799 \
      B12864.44;40160 B12864.23;40319 B12864.24;41324 B12864.45;41446 B12864.46;42010 B12864.2\
      7;42051 B12864.28;42653 B12864.47;42773 B12864.48;42817 B12864.31;42864 B12864.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10877 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-442277) 33554432, degreeTerms% "10877 1;10880 -\
    1;26473 -1;27389 -1;29047 -1;29633 -1;29063 -1;29636 -1;31878 -1;32018 -1;37178 -1;37478 -1;37\
    654 -1;37797 -1;39401 -1;39766 -1;40157 -1;40316 -1;37186 -1;37480 -1;39404 -1;39769 -1;37671 \
    -1;37799 -1;40160 -1;40319 -1;42266 -1;42326 -1;42651 -1;42771 -1;42653 -1;42773 -1;42817 -1;4\
    2864 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10880 B12864.0;26473 B12864.49;27389 B12864.79;29047 B12864.5;29633 B12864.6;29063 B12864\
      .35;29636 B12864.36;31878 B12864.7;32018 B12864.8;37178 B12864.51;37478 B12864.80;37654 \
      B12864.13;37797 B12864.14;39401 B12864.39;39766 B12864.40;40157 B12864.15;40316 B12864.1\
      6;37186 B12864.53;37480 B12864.54;39404 B12864.21;39769 B12864.22;37671 B12864.43;37799 \
      B12864.44;40160 B12864.23;40319 B12864.24;42266 B12864.55;42326 B12864.56;42651 B12864.2\
      9;42771 B12864.30;42653 B12864.47;42773 B12864.48;42817 B12864.31;42864 B12864.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10877 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-611491) 67108864, degreeTerms% "10877 1;10879 -\
    1;28236 -1;28899 -1;29426 -1;30210 -1;32825 -1;33064 -1;33985 -1;34357 -1;37178 -1;37478 -1;37\
    654 -1;37797 -1;39401 -1;39766 -1;40157 -1;40316 -1;40940 -1;41107 -1;41322 -1;41444 -1;41324 \
    -1;41446 -1;42010 -1;42051 -1;42266 -1;42326 -1;42651 -1;42771 -1;42653 -1;42773 -1;42817 -1;4\
    2864 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10879 B12864.0;28236 B12864.57;28899 B12864.58;29426 B12864.9;30210 B12864.10;32825 B12864.37;\
    33064 B12864.38;33985 B12864.11;34357 B12864.12;37178 B12864.51;37478 B12864.80;37654 B12864.1\
    3;37797 B12864.14;39401 B12864.39;39766 B12864.40;40157 B12864.15;40316 B12864.16;40940 B12864\
    .59;41107 B12864.60;41322 B12864.25;41444 B12864.26;41324 B12864.45;41446 B12864.46;42010 B128\
    64.27;42051 B12864.28;42266 B12864.55;42326 B12864.56;42651 B12864.29;42771 B12864.30;42653 B1\
    2864.47;42773 B12864.48;42817 B12864.31;42864 B12864.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10877 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-420849) 33554432, degreeTerms% "10877 1;10878 -\
    1;28240 -1;28903 -1;32829 -1;33067 -1;29435 -1;30213 -1;33993 -1;34361 -1;37186 -1;37480 -1;39\
    404 -1;39769 -1;37671 -1;37799 -1;40160 -1;40319 -1;40940 -1;41107 -1;41322 -1;41444 -1;41324 \
    -1;41446 -1;42010 -1;42051 -1;42266 -1;42326 -1;42651 -1;42771 -1;42653 -1;42773 -1;42817 -1;4\
    2864 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10878 B12864.0;28240 B12864.61;28903 B12864.62;32829 B12864.17;33067 B12864.18;29435 B128\
      64.41;30213 B12864.42;33993 B12864.19;34361 B12864.20;37186 B12864.53;37480 B12864.54;39\
      404 B12864.21;39769 B12864.22;37671 B12864.43;37799 B12864.44;40160 B12864.23;40319 B128\
      64.24;40940 B12864.59;41107 B12864.60;41322 B12864.25;41444 B12864.26;41324 B12864.45;41\
      446 B12864.46;42010 B12864.27;42051 B12864.28;42266 B12864.55;42326 B12864.56;42651 B128\
      64.29;42771 B12864.30;42653 B12864.47;42773 B12864.48;42817 B12864.31;42864 B12864.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10884 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-592251) 67108864, degreeTerms% "10884 1;10890 -\
    1;18822 -1;20642 -1;20644 -1;21377 -1;27390 -1;29635 -1;29637 -1;32019 -1;28900 -1;30211 -1;33\
    065 -1;34358 -1;37479 -1;37798 -1;39767 -1;40317 -1;28901 -1;33066 -1;30212 -1;34360 -1;37481 \
    -1;39770 -1;37800 -1;40320 -1;41106 -1;41443 -1;41445 -1;42050 -1;42327 -1;42772 -1;42774 -1;4\
    2865 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10890 B12864.0;18822 B12864.63;20642 B12864.2;20644 B12864.34;21377 B12864.4;27390 B12864\
      .79;29635 B12864.6;29637 B12864.36;32019 B12864.8;28900 B12864.58;30211 B12864.10;33065 \
      B12864.38;34358 B12864.12;37479 B12864.80;37798 B12864.14;39767 B12864.40;40317 B12864.1\
      6;28901 B12864.62;33066 B12864.18;30212 B12864.42;34360 B12864.20;37481 B12864.54;39770 \
      B12864.22;37800 B12864.44;40320 B12864.24;41106 B12864.60;41443 B12864.26;41445 B12864.4\
      6;42050 B12864.28;42327 B12864.56;42772 B12864.30;42774 B12864.48;42865 B12864.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10884 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-645457) 67108864, degreeTerms% "10884 1;10\
    889 -1;19673 -1;20642 -1;21261 -1;21377 -1;29059 -1;29635 -1;31880 -1;32019 -1;29428 -1;30\
    211 -1;33986 -1;34358 -1;37667 -1;37798 -1;40158 -1;40317 -1;32827 -1;33066 -1;33991 -1;34\
    360 -1;39405 -1;39770 -1;40161 -1;40320 -1;41321 -1;41443 -1;42009 -1;42050 -1;42652 -1;42\
    772 -1;42818 -1;42865 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10889 B12864.0;19673 B12864.1;20642 B12864.2;21261 B12864.3;21377 B12864.4;29059 B12864.5;2963\
    5 B12864.6;31880 B12864.7;32019 B12864.8;29428 B12864.9;30211 B12864.10;33986 B12864.11;34358 \
    B12864.12;37667 B12864.13;37798 B12864.14;40158 B12864.15;40317 B12864.16;32827 B12864.17;3306\
    6 B12864.18;33991 B12864.19;34360 B12864.20;39405 B12864.21;39770 B12864.22;40161 B12864.23;40\
    320 B12864.24;41321 B12864.25;41443 B12864.26;42009 B12864.27;42050 B12864.28;42652 B12864.29;\
    42772 B12864.30;42818 B12864.31;42865 B12864.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10884 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-515137) 33554432, degreeTerms% "10884 1;10\
    888 -1;19680 -1;20644 -1;21261 -1;21377 -1;29065 -1;29637 -1;31880 -1;32019 -1;32826 -1;33\
    065 -1;33986 -1;34358 -1;39402 -1;39767 -1;40158 -1;40317 -1;29433 -1;30212 -1;33991 -1;34\
    360 -1;37673 -1;37800 -1;40161 -1;40320 -1;41323 -1;41445 -1;42009 -1;42050 -1;42654 -1;42\
    774 -1;42818 -1;42865 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10888 B12864.0;19680 B12864.33;20644 B12864.34;21261 B12864.3;21377 B12864.4;29065 B12864\
      .35;29637 B12864.36;31880 B12864.7;32019 B12864.8;32826 B12864.37;33065 B12864.38;33986 \
      B12864.11;34358 B12864.12;39402 B12864.39;39767 B12864.40;40158 B12864.15;40317 B12864.1\
      6;29433 B12864.41;30212 B12864.42;33991 B12864.19;34360 B12864.20;37673 B12864.43;37800 \
      B12864.44;40161 B12864.23;40320 B12864.24;41323 B12864.45;41445 B12864.46;42009 B12864.2\
      7;42050 B12864.28;42654 B12864.47;42774 B12864.48;42818 B12864.31;42865 B12864.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10884 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-631615) 67108864, degreeTerms% "10884 1;10\
    887 -1;26494 -1;27390 -1;29059 -1;29635 -1;29065 -1;29637 -1;31880 -1;32019 -1;37185 -1;37\
    479 -1;37667 -1;37798 -1;39402 -1;39767 -1;40158 -1;40317 -1;37188 -1;37481 -1;39405 -1;39\
    770 -1;37673 -1;37800 -1;40161 -1;40320 -1;42267 -1;42327 -1;42652 -1;42772 -1;42654 -1;42\
    774 -1;42818 -1;42865 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10887 B12864.0;26494 B12864.49;27390 B12864.79;29059 B12864.5;29635 B12864.6;29065 B12864\
      .35;29637 B12864.36;31880 B12864.7;32019 B12864.8;37185 B12864.51;37479 B12864.80;37667 \
      B12864.13;37798 B12864.14;39402 B12864.39;39767 B12864.40;40158 B12864.15;40317 B12864.1\
      6;37188 B12864.53;37481 B12864.54;39405 B12864.21;39770 B12864.22;37673 B12864.43;37800 \
      B12864.44;40161 B12864.23;40320 B12864.24;42267 B12864.55;42327 B12864.56;42652 B12864.2\
      9;42772 B12864.30;42654 B12864.47;42774 B12864.48;42818 B12864.31;42865 B12864.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10884 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-364131) 33554432, degreeTerms% "10884 1;10\
    886 -1;28237 -1;28900 -1;29428 -1;30211 -1;32826 -1;33065 -1;33986 -1;34358 -1;37185 -1;37\
    479 -1;37667 -1;37798 -1;39402 -1;39767 -1;40158 -1;40317 -1;40939 -1;41106 -1;41321 -1;41\
    443 -1;41323 -1;41445 -1;42009 -1;42050 -1;42267 -1;42327 -1;42652 -1;42772 -1;42654 -1;42\
    774 -1;42818 -1;42865 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10886 B12864.0;28237 B12864.57;28900 B12864.58;29428 B12864.9;30211 B12864.10;32826 B12864.37;\
    33065 B12864.38;33986 B12864.11;34358 B12864.12;37185 B12864.51;37479 B12864.80;37667 B12864.1\
    3;37798 B12864.14;39402 B12864.39;39767 B12864.40;40158 B12864.15;40317 B12864.16;40939 B12864\
    .59;41106 B12864.60;41321 B12864.25;41443 B12864.26;41323 B12864.45;41445 B12864.46;42009 B128\
    64.27;42050 B12864.28;42267 B12864.55;42327 B12864.56;42652 B12864.29;42772 B12864.30;42654 B1\
    2864.47;42774 B12864.48;42818 B12864.31;42865 B12864.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10884 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-566577) 67108864, degreeTerms% "10884 1;10\
    885 -1;28238 -1;28901 -1;32827 -1;33066 -1;29433 -1;30212 -1;33991 -1;34360 -1;37188 -1;37\
    481 -1;39405 -1;39770 -1;37673 -1;37800 -1;40161 -1;40320 -1;40939 -1;41106 -1;41321 -1;41\
    443 -1;41323 -1;41445 -1;42009 -1;42050 -1;42267 -1;42327 -1;42652 -1;42772 -1;42654 -1;42\
    774 -1;42818 -1;42865 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10885 B12864.0;28238 B12864.61;28901 B12864.62;32827 B12864.17;33066 B12864.18;29433 B128\
      64.41;30212 B12864.42;33991 B12864.19;34360 B12864.20;37188 B12864.53;37481 B12864.54;39\
      405 B12864.21;39770 B12864.22;37673 B12864.43;37800 B12864.44;40161 B12864.23;40320 B128\
      64.24;40939 B12864.59;41106 B12864.60;41321 B12864.25;41443 B12864.26;41323 B12864.45;41\
      445 B12864.46;42009 B12864.27;42050 B12864.28;42267 B12864.55;42327 B12864.56;42652 B128\
      64.29;42772 B12864.30;42654 B12864.47;42774 B12864.48;42818 B12864.31;42865 B12864.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10891 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-27645) 2097152, degreeTerms% "10891 1;1089\
    7 -1;18823 -1;20645 -1;20653 -1;21378 -1;27388 -1;29639 -1;29654 -1;32021 -1;28904 -1;3022\
    1 -1;33069 -1;34370 -1;37477 -1;37803 -1;39773 -1;40323 -1;28918 -1;33082 -1;30233 -1;3438\
    8 -1;37488 -1;39791 -1;37810 -1;40335 -1;41115 -1;41449 -1;41459 -1;42053 -1;42328 -1;4277\
    5 -1;42782 -1;42866 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10897 B12864.0;18823 B12864.63;20645 B12864.2;20653 B12864.34;21378 B12864.4;27388 B12864\
      .50;29639 B12864.6;29654 B12864.36;32021 B12864.8;28904 B12864.58;30221 B12864.10;33069 \
      B12864.38;34370 B12864.12;37477 B12864.52;37803 B12864.14;39773 B12864.40;40323 B12864.1\
      6;28918 B12864.62;33082 B12864.18;30233 B12864.42;34388 B12864.20;37488 B12864.54;39791 \
      B12864.22;37810 B12864.44;40335 B12864.24;41115 B12864.60;41449 B12864.64;41459 B12864.4\
      6;42053 B12864.65;42328 B12864.56;42775 B12864.30;42782 B12864.48;42866 B12864.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12912


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10891 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-286989) 16777216, degreeTerms% "10891 1;10896 -\
    1;19681 -1;20645 -1;21265 -1;21378 -1;29046 -1;29639 -1;31882 -1;32021 -1;29436 -1;30221 -1;34\
    005 -1;34370 -1;37653 -1;37803 -1;40172 -1;40323 -1;32849 -1;33082 -1;34023 -1;34388 -1;39426 \
    -1;39791 -1;40190 -1;40335 -1;41340 -1;41449 -1;42026 -1;42053 -1;42655 -1;42775 -1;42819 -1;4\
    2866 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10896 B12864.0;19681 B12864.1;20645 B12864.2;21265 B12864.66;21378 B12864.4;29046 B12864.5;296\
    39 B12864.6;31882 B12864.7;32021 B12864.8;29436 B12864.9;30221 B12864.10;34005 B12864.11;3437\
    0 B12864.12;37653 B12864.13;37803 B12864.14;40172 B12864.15;40323 B12864.16;32849 B12864.17;33\
    082 B12864.18;34023 B12864.68;34388 B12864.20;39426 B12864.21;39791 B12864.22;40190 B12864.23;\
    40335 B12864.24;41340 B12864.25;41449 B12864.64;42026 B12864.27;42053 B12864.65;42655 B12864.2\
    9;42775 B12864.30;42819 B12864.31;42866 B12864.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10891 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-656383) 67108864, degreeTerms% "10891 1;10895 -\
    1;19723 -1;20653 -1;21265 -1;21378 -1;29078 -1;29654 -1;31882 -1;32021 -1;32831 -1;33069 -1;34\
    005 -1;34370 -1;39408 -1;39773 -1;40172 -1;40323 -1;29490 -1;30233 -1;34023 -1;34388 -1;37689 \
    -1;37810 -1;40190 -1;40335 -1;41349 -1;41459 -1;42026 -1;42053 -1;42662 -1;42782 -1;42819 -1;4\
    2866 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10895 B12864.0;19723 B12864.33;20653 B12864.34;21265 B12864.66;21378 B12864.4;29078 B12864.69;\
    29654 B12864.36;31882 B12864.7;32021 B12864.8;32831 B12864.37;33069 B12864.38;34005 B12864.11;\
    34370 B12864.12;39408 B12864.39;39773 B12864.40;40172 B12864.15;40323 B12864.16;29490 B12864.4\
    1;30233 B12864.42;34023 B12864.68;34388 B12864.20;37689 B12864.70;37810 B12864.44;40190 B12864\
    .23;40335 B12864.24;41349 B12864.45;41459 B12864.46;42026 B12864.27;42053 B12864.65;42662 B128\
    64.47;42782 B12864.48;42819 B12864.31;42866 B12864.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10891 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-238893) 16777216, degreeTerms% "10891 1;10894 -\
    1;26466 -1;27388 -1;29046 -1;29639 -1;29078 -1;29654 -1;31882 -1;32021 -1;37177 -1;37477 -1;37\
    653 -1;37803 -1;39408 -1;39773 -1;40172 -1;40323 -1;37195 -1;37488 -1;39426 -1;39791 -1;37689 \
    -1;37810 -1;40190 -1;40335 -1;42268 -1;42328 -1;42655 -1;42775 -1;42662 -1;42782 -1;42819 -1;4\
    2866 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10894 B12864.0;26466 B12864.49;27388 B12864.50;29046 B12864.5;29639 B12864.6;29078 B12864\
      .69;29654 B12864.36;31882 B12864.7;32021 B12864.8;37177 B12864.51;37477 B12864.52;37653 \
      B12864.13;37803 B12864.14;39408 B12864.39;39773 B12864.40;40172 B12864.15;40323 B12864.1\
      6;37195 B12864.53;37488 B12864.54;39426 B12864.21;39791 B12864.22;37689 B12864.70;37810 \
      B12864.44;40190 B12864.23;40335 B12864.24;42268 B12864.55;42328 B12864.56;42655 B12864.2\
      9;42775 B12864.30;42662 B12864.47;42782 B12864.48;42819 B12864.31;42866 B12864.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10891 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-151833) 16777216, degreeTerms% "10891 1;10893 -\
    1;28241 -1;28904 -1;29436 -1;30221 -1;32831 -1;33069 -1;34005 -1;34370 -1;37177 -1;37477 -1;37\
    653 -1;37803 -1;39408 -1;39773 -1;40172 -1;40323 -1;40948 -1;41115 -1;41340 -1;41449 -1;41349 \
    -1;41459 -1;42026 -1;42053 -1;42268 -1;42328 -1;42655 -1;42775 -1;42662 -1;42782 -1;42819 -1;4\
    2866 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10893 B12864.0;28241 B12864.57;28904 B12864.58;29436 B12864.9;30221 B12864.10;32831 B12864.37;\
    33069 B12864.38;34005 B12864.11;34370 B12864.12;37177 B12864.51;37477 B12864.52;37653 B12864.1\
    3;37803 B12864.14;39408 B12864.39;39773 B12864.40;40172 B12864.15;40323 B12864.16;40948 B12864\
    .59;41115 B12864.60;41340 B12864.25;41449 B12864.64;41349 B12864.45;41459 B12864.46;42026 B128\
    64.27;42053 B12864.65;42268 B12864.55;42328 B12864.56;42655 B12864.29;42775 B12864.30;42662 B1\
    2864.47;42782 B12864.48;42819 B12864.31;42866 B12864.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10891 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-100513) 8388608, degreeTerms% "10891 1;1089\
    2 -1;28255 -1;28918 -1;32849 -1;33082 -1;29490 -1;30233 -1;34023 -1;34388 -1;37195 -1;3748\
    8 -1;39426 -1;39791 -1;37689 -1;37810 -1;40190 -1;40335 -1;40948 -1;41115 -1;41340 -1;4144\
    9 -1;41349 -1;41459 -1;42026 -1;42053 -1;42268 -1;42328 -1;42655 -1;42775 -1;42662 -1;4278\
    2 -1;42819 -1;42866 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10892 B12864.0;28255 B12864.61;28918 B12864.62;32849 B12864.17;33082 B12864.18;29490 B128\
      64.41;30233 B12864.42;34023 B12864.68;34388 B12864.20;37195 B12864.53;37488 B12864.54;39\
      426 B12864.21;39791 B12864.22;37689 B12864.70;37810 B12864.44;40190 B12864.23;40335 B128\
      64.24;40948 B12864.59;41115 B12864.60;41340 B12864.25;41449 B12864.64;41349 B12864.45;41\
      459 B12864.46;42026 B12864.27;42053 B12864.65;42268 B12864.55;42328 B12864.56;42655 B128\
      64.29;42775 B12864.30;42662 B12864.47;42782 B12864.48;42819 B12864.31;42866 B12864.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10898 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-373119) 16777216, degreeTerms% "10898 1;10904 -\
    1;18824 -1;20646 -1;20654 -1;21380 -1;27390 -1;29641 -1;29655 -1;32023 -1;28905 -1;30222 -1;33\
    070 -1;34371 -1;37479 -1;37804 -1;39774 -1;40324 -1;28915 -1;33080 -1;30231 -1;34386 -1;37489 \
    -1;39792 -1;37811 -1;40336 -1;41110 -1;41450 -1;41456 -1;42054 -1;42329 -1;42776 -1;42783 -1;4\
    2867 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10904 B12864.0;18824 B12864.63;20646 B12864.2;20654 B12864.34;21380 B12864.4;27390 B12864\
      .50;29641 B12864.6;29655 B12864.36;32023 B12864.8;28905 B12864.58;30222 B12864.10;33070 \
      B12864.38;34371 B12864.12;37479 B12864.52;37804 B12864.14;39774 B12864.40;40324 B12864.1\
      6;28915 B12864.62;33080 B12864.18;30231 B12864.42;34386 B12864.20;37489 B12864.54;39792 \
      B12864.22;37811 B12864.44;40336 B12864.24;41110 B12864.60;41450 B12864.26;41456 B12864.4\
      6;42054 B12864.28;42329 B12864.56;42776 B12864.30;42783 B12864.48;42867 B12864.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10898 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-120031) 4194304, degreeTerms% "10898 1;1090\
    3 -1;19682 -1;20646 -1;21266 -1;21380 -1;29049 -1;29641 -1;31884 -1;32023 -1;29438 -1;3022\
    2 -1;34006 -1;34371 -1;37656 -1;37804 -1;40173 -1;40324 -1;32844 -1;33080 -1;34021 -1;3438\
    6 -1;39427 -1;39792 -1;40191 -1;40336 -1;41335 -1;41450 -1;42021 -1;42054 -1;42656 -1;4277\
    6 -1;42820 -1;42867 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10903 B12864.0;19682 B12864.1;20646 B12864.2;21266 B12864.3;21380 B12864.4;29049 B12864.5;2964\
    1 B12864.6;31884 B12864.7;32023 B12864.8;29438 B12864.9;30222 B12864.10;34006 B12864.11;34371 \
    B12864.12;37656 B12864.13;37804 B12864.14;40173 B12864.15;40324 B12864.16;32844 B12864.17;3308\
    0 B12864.18;34021 B12864.19;34386 B12864.20;39427 B12864.21;39792 B12864.22;40191 B12864.23;40\
    336 B12864.24;41335 B12864.25;41450 B12864.26;42021 B12864.27;42054 B12864.28;42656 B12864.29;\
    42776 B12864.30;42820 B12864.31;42867 B12864.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10898 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1502065) 67108864, degreeTerms% "10898 1;10\
    902 -1;19724 -1;20654 -1;21266 -1;21380 -1;29079 -1;29655 -1;31884 -1;32023 -1;32832 -1;33\
    070 -1;34006 -1;34371 -1;39409 -1;39774 -1;40173 -1;40324 -1;29487 -1;30231 -1;34021 -1;34\
    386 -1;37690 -1;37811 -1;40191 -1;40336 -1;41346 -1;41456 -1;42021 -1;42054 -1;42663 -1;42\
    783 -1;42820 -1;42867 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10902 B12864.0;19724 B12864.33;20654 B12864.34;21266 B12864.3;21380 B12864.4;29079 B12864\
      .69;29655 B12864.36;31884 B12864.7;32023 B12864.8;32832 B12864.37;33070 B12864.38;34006 \
      B12864.11;34371 B12864.12;39409 B12864.39;39774 B12864.40;40173 B12864.15;40324 B12864.1\
      6;29487 B12864.41;30231 B12864.42;34021 B12864.19;34386 B12864.20;37690 B12864.70;37811 \
      B12864.44;40191 B12864.23;40336 B12864.24;41346 B12864.45;41456 B12864.46;42021 B12864.2\
      7;42054 B12864.28;42663 B12864.47;42783 B12864.48;42820 B12864.31;42867 B12864.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10898 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1006603) 33554432, degreeTerms% "10898 1;10\
    901 -1;26474 -1;27390 -1;29049 -1;29641 -1;29079 -1;29655 -1;31884 -1;32023 -1;37179 -1;37\
    479 -1;37656 -1;37804 -1;39409 -1;39774 -1;40173 -1;40324 -1;37197 -1;37489 -1;39427 -1;39\
    792 -1;37690 -1;37811 -1;40191 -1;40336 -1;42269 -1;42329 -1;42656 -1;42776 -1;42663 -1;42\
    783 -1;42820 -1;42867 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10901 B12864.0;26474 B12864.49;27390 B12864.50;29049 B12864.5;29641 B12864.6;29079 B12864\
      .69;29655 B12864.36;31884 B12864.7;32023 B12864.8;37179 B12864.51;37479 B12864.52;37656 \
      B12864.13;37804 B12864.14;39409 B12864.39;39774 B12864.40;40173 B12864.15;40324 B12864.1\
      6;37197 B12864.53;37489 B12864.54;39427 B12864.21;39792 B12864.22;37690 B12864.70;37811 \
      B12864.44;40191 B12864.23;40336 B12864.24;42269 B12864.55;42329 B12864.56;42656 B12864.2\
      9;42776 B12864.30;42663 B12864.47;42783 B12864.48;42820 B12864.31;42867 B12864.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10898 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-328433) 8388608, degreeTerms% "10898 1;1090\
    0 -1;28242 -1;28905 -1;29438 -1;30222 -1;32832 -1;33070 -1;34006 -1;34371 -1;37179 -1;3747\
    9 -1;37656 -1;37804 -1;39409 -1;39774 -1;40173 -1;40324 -1;40943 -1;41110 -1;41335 -1;4145\
    0 -1;41346 -1;41456 -1;42021 -1;42054 -1;42269 -1;42329 -1;42656 -1;42776 -1;42663 -1;4278\
    3 -1;42820 -1;42867 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10900 B12864.0;28242 B12864.57;28905 B12864.58;29438 B12864.9;30222 B12864.10;32832 B12864.37;\
    33070 B12864.38;34006 B12864.11;34371 B12864.12;37179 B12864.51;37479 B12864.52;37656 B12864.1\
    3;37804 B12864.14;39409 B12864.39;39774 B12864.40;40173 B12864.15;40324 B12864.16;40943 B12864\
    .59;41110 B12864.60;41335 B12864.25;41450 B12864.26;41346 B12864.45;41456 B12864.46;42021 B128\
    64.27;42054 B12864.28;42269 B12864.55;42329 B12864.56;42656 B12864.29;42776 B12864.30;42663 B1\
    2864.47;42783 B12864.48;42820 B12864.31;42867 B12864.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10898 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-480563) 16777216, degreeTerms% "10898 1;10\
    899 -1;28252 -1;28915 -1;32844 -1;33080 -1;29487 -1;30231 -1;34021 -1;34386 -1;37197 -1;37\
    489 -1;39427 -1;39792 -1;37690 -1;37811 -1;40191 -1;40336 -1;40943 -1;41110 -1;41335 -1;41\
    450 -1;41346 -1;41456 -1;42021 -1;42054 -1;42269 -1;42329 -1;42656 -1;42776 -1;42663 -1;42\
    783 -1;42820 -1;42867 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10899 B12864.0;28252 B12864.61;28915 B12864.62;32844 B12864.17;33080 B12864.18;29487 B128\
      64.41;30231 B12864.42;34021 B12864.19;34386 B12864.20;37197 B12864.53;37489 B12864.54;39\
      427 B12864.21;39792 B12864.22;37690 B12864.70;37811 B12864.44;40191 B12864.23;40336 B128\
      64.24;40943 B12864.59;41110 B12864.60;41335 B12864.25;41450 B12864.26;41346 B12864.45;41\
      456 B12864.46;42021 B12864.27;42054 B12864.28;42269 B12864.55;42329 B12864.56;42656 B128\
      64.29;42776 B12864.30;42663 B12864.47;42783 B12864.48;42820 B12864.31;42867 B12864.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10905 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-302661) 33554432, degreeTerms% "10905 1;10909 \
    -1;18825 -1;20647 -2;21381 -1;27389 -1;29642 -2;32024 -1;28908 -2;30224 -2;33072 -2;34374 -2;3\
    7480 -2;37805 -2;39776 -2;40326 -2;41116 -1;41454 -2;42057 -1;42330 -1;42777 -2;42868 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10909 B12864.78;18825 B12864.63;20647 B12864.2;20647 B12864.34;21381 B12864.4;27389 B12864.74;\
    29642 B12864.6;29642 B12864.36;32024 B12864.8;28908 B12864.58;30224 B12864.10;33072 B12864.38;\
    34374 B12864.12;37480 B12864.52;37805 B12864.14;39776 B12864.40;40326 B12864.16;28908 B12864.6\
    2;33072 B12864.18;30224 B12864.42;34374 B12864.20;37480 B12864.75;39776 B12864.22;37805 B12864\
    .44;40326 B12864.24;41116 B12864.60;41454 B12864.64;41454 B12864.82;42057 B12864.65;42330 B128\
    64.56;42777 B12864.30;42777 B12864.48;42868 B12864.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10905 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-21413) 8388608, degreeTerms% "10905 1;1090\
    8 -1;19688 -1;20647 -1;21267 -1;21381 -1;29054 -1;29642 -1;31885 -1;32024 -1;29445 -1;3022\
    4 -1;34011 -2;34374 -2;37661 -1;37805 -1;40175 -2;40326 -2;32835 -1;33072 -1;39411 -1;3977\
    6 -1;41342 -1;41454 -1;42027 -1;42057 -1;42657 -1;42777 -1;42821 -1;42868 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10908 B12864.78;19688 B12864.1;20647 B12864.2;21267 B12864.81;21381 B12864.4;29054 B12864.5;29\
    642 B12864.6;31885 B12864.7;32024 B12864.8;29445 B12864.9;30224 B12864.10;34011 B12864.11;3437\
    4 B12864.12;37661 B12864.13;37805 B12864.14;40175 B12864.15;40326 B12864.16;32835 B12864.17;33\
    072 B12864.18;34011 B12864.19;34374 B12864.20;39411 B12864.21;39776 B12864.22;40175 B12864.23;\
    40326 B12864.24;41342 B12864.25;41454 B12864.64;42027 B12864.27;42057 B12864.65;42657 B12864.2\
    9;42777 B12864.30;42821 B12864.31;42868 B12864.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10905 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-21413) 8388608, degreeTerms% "10905 1;1090\
    8 -1;19688 -1;20647 -1;21267 -1;21381 -1;29054 -1;29642 -1;31885 -1;32024 -1;32835 -1;3307\
    2 -1;34011 -2;34374 -2;39411 -1;39776 -1;40175 -2;40326 -2;29445 -1;30224 -1;37661 -1;3780\
    5 -1;41342 -1;41454 -1;42027 -1;42057 -1;42657 -1;42777 -1;42821 -1;42868 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10908 B12864.78;19688 B12864.1;20647 B12864.2;21267 B12864.81;21381 B12864.4;29054 B12864.5;29\
    642 B12864.6;31885 B12864.7;32024 B12864.8;29445 B12864.9;30224 B12864.10;34011 B12864.11;3437\
    4 B12864.12;37661 B12864.13;37805 B12864.14;40175 B12864.15;40326 B12864.16;32835 B12864.17;33\
    072 B12864.18;34011 B12864.19;34374 B12864.20;39411 B12864.21;39776 B12864.22;40175 B12864.23;\
    40326 B12864.24;41342 B12864.25;41454 B12864.64;42027 B12864.27;42057 B12864.65;42657 B12864.2\
    9;42777 B12864.30;42821 B12864.31;42868 B12864.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10905 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-386769) 33554432, degreeTerms% "10905 1;10907 \
    -1;26467 -1;27389 -1;29054 -2;29642 -2;31885 -1;32024 -1;37180 -2;37480 -2;37661 -2;37805 -2;3\
    9411 -2;39776 -2;40175 -2;40326 -2;42270 -1;42330 -1;42657 -2;42777 -2;42821 -1;42868 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10907 B12864.78;26467 B12864.49;27389 B12864.74;29054 B12864.5;29642 B12864.6;29054 B12864.35;\
    29642 B12864.36;31885 B12864.7;32024 B12864.8;37180 B12864.51;37480 B12864.52;37661 B12864.13;\
    37805 B12864.14;39411 B12864.39;39776 B12864.40;40175 B12864.15;40326 B12864.16;37180 B12864.5\
    3;37480 B12864.75;39411 B12864.21;39776 B12864.22;37661 B12864.43;37805 B12864.44;40175 B12864\
    .23;40326 B12864.24;42270 B12864.55;42330 B12864.56;42657 B12864.29;42777 B12864.30;42657 B128\
    64.47;42777 B12864.48;42821 B12864.31;42868 B12864.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10905 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-563479) 67108864, degreeTerms% "10905 1;10906 \
    -1;28245 -1;28908 -1;29445 -1;30224 -1;32835 -1;33072 -1;34011 -1;34374 -1;37180 -1;37480 -1;3\
    7661 -1;37805 -1;39411 -1;39776 -1;40175 -1;40326 -1;40949 -1;41116 -1;41342 -2;41454 -2;4202\
    7 -1;42057 -1;42270 -1;42330 -1;42657 -2;42777 -2;42821 -1;42868 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10906 B12864.78;28245 B12864.57;28908 B12864.58;29445 B12864.9;30224 B12864.10;32835 B128\
      64.37;33072 B12864.38;34011 B12864.11;34374 B12864.12;37180 B12864.51;37480 B12864.52;37\
      661 B12864.13;37805 B12864.14;39411 B12864.39;39776 B12864.40;40175 B12864.15;40326 B128\
      64.16;40949 B12864.59;41116 B12864.60;41342 B12864.25;41454 B12864.64;41342 B12864.45;41\
      454 B12864.82;42027 B12864.27;42057 B12864.65;42270 B12864.55;42330 B12864.56;42657 B128\
      64.29;42777 B12864.30;42657 B12864.47;42777 B12864.48;42821 B12864.31;42868 B12864.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12912
end
end

/- ENReplay.Batches.Degree.B0202 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12928


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10905 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-563479) 67108864, degreeTerms% "10905 1;10906 -\
    1;28245 -1;28908 -1;32835 -1;33072 -1;29445 -1;30224 -1;34011 -1;34374 -1;37180 -1;37480 -1;39\
    411 -1;39776 -1;37661 -1;37805 -1;40175 -1;40326 -1;40949 -1;41116 -1;41342 -2;41454 -2;42027 \
    -1;42057 -1;42270 -1;42330 -1;42657 -2;42777 -2;42821 -1;42868 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10906 B12864.78;28245 B12864.57;28908 B12864.58;29445 B12864.9;30224 B12864.10;32835 B128\
      64.37;33072 B12864.38;34011 B12864.11;34374 B12864.12;37180 B12864.51;37480 B12864.52;37\
      661 B12864.13;37805 B12864.14;39411 B12864.39;39776 B12864.40;40175 B12864.15;40326 B128\
      64.16;40949 B12864.59;41116 B12864.60;41342 B12864.25;41454 B12864.64;41342 B12864.45;41\
      454 B12864.82;42027 B12864.27;42057 B12864.65;42270 B12864.55;42330 B12864.56;42657 B128\
      64.29;42777 B12864.30;42657 B12864.47;42777 B12864.48;42821 B12864.31;42868 B12864.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10910 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1694135) 67108864, degreeTerms% "10910 1;10\
    916 -1;18826 -1;20648 -1;20651 -1;21383 -1;27391 -1;29643 -1;29651 -1;32026 -1;28906 -1;30\
    223 -1;33071 -1;34373 -1;37482 -1;37806 -1;39777 -1;40327 -1;28912 -1;33076 -1;30228 -1;34\
    379 -1;37485 -1;39782 -1;37808 -1;40330 -1;41112 -1;41453 -1;41452 -1;42056 -1;42331 -1;42\
    778 -1;42780 -1;42869 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10916 B12864.0;18826 B12864.63;20648 B12864.2;20651 B12864.34;21383 B12864.4;27391 B12864\
      .50;29643 B12864.6;29651 B12864.36;32026 B12864.8;28906 B12864.58;30223 B12864.10;33071 \
      B12864.38;34373 B12864.12;37482 B12864.52;37806 B12864.14;39777 B12864.40;40327 B12864.1\
      6;28912 B12864.62;33076 B12864.18;30228 B12864.42;34379 B12864.20;37485 B12864.54;39782 \
      B12864.22;37808 B12864.44;40330 B12864.24;41112 B12864.83;41453 B12864.64;41452 B12864.4\
      6;42056 B12864.84;42331 B12864.56;42778 B12864.30;42780 B12864.48;42869 B12864.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10910 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-343459) 16777216, degreeTerms% "10910 1;10915 -\
    1;19689 -1;20648 -1;21268 -1;21383 -1;29056 -1;29643 -1;31887 -1;32026 -1;29443 -1;30223 -1;34\
    009 -1;34373 -1;37663 -1;37806 -1;40176 -1;40327 -1;32840 -1;33076 -1;34017 -1;34379 -1;39417 \
    -1;39782 -1;40181 -1;40330 -1;41341 -1;41453 -1;42023 -1;42056 -1;42658 -1;42778 -1;42822 -1;4\
    2869 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10915 B12864.0;19689 B12864.1;20648 B12864.2;21268 B12864.3;21383 B12864.4;29056 B12864.5;2964\
    3 B12864.6;31887 B12864.7;32026 B12864.8;29443 B12864.9;30223 B12864.10;34009 B12864.11;34373 \
    B12864.12;37663 B12864.13;37806 B12864.14;40176 B12864.15;40327 B12864.16;32840 B12864.17;3307\
    6 B12864.18;34017 B12864.19;34379 B12864.20;39417 B12864.21;39782 B12864.22;40181 B12864.23;40\
    330 B12864.24;41341 B12864.25;41453 B12864.64;42023 B12864.85;42056 B12864.84;42658 B12864.29;\
    42778 B12864.30;42822 B12864.31;42869 B12864.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10910 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1358267) 67108864, degreeTerms% "10910 1;10\
    914 -1;19696 -1;20651 -1;21268 -1;21383 -1;29075 -1;29651 -1;31887 -1;32026 -1;32833 -1;33\
    071 -1;34009 -1;34373 -1;39412 -1;39777 -1;40176 -1;40327 -1;29462 -1;30228 -1;34017 -1;34\
    379 -1;37685 -1;37808 -1;40181 -1;40330 -1;41337 -1;41452 -1;42023 -1;42056 -1;42660 -1;42\
    780 -1;42822 -1;42869 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10914 B12864.0;19696 B12864.33;20651 B12864.34;21268 B12864.3;21383 B12864.4;29075 B12864\
      .35;29651 B12864.36;31887 B12864.7;32026 B12864.8;32833 B12864.37;33071 B12864.38;34009 \
      B12864.11;34373 B12864.12;39412 B12864.39;39777 B12864.40;40176 B12864.15;40327 B12864.1\
      6;29462 B12864.41;30228 B12864.42;34017 B12864.19;34379 B12864.20;37685 B12864.43;37808 \
      B12864.44;40181 B12864.23;40330 B12864.24;41337 B12864.45;41452 B12864.46;42023 B12864.8\
      5;42056 B12864.84;42660 B12864.47;42780 B12864.48;42822 B12864.31;42869 B12864.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10910 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-73633) 4194304, degreeTerms% "10910 1;1091\
    3 -1;26475 -1;27391 -1;29056 -1;29643 -1;29075 -1;29651 -1;31887 -1;32026 -1;37182 -1;3748\
    2 -1;37663 -1;37806 -1;39412 -1;39777 -1;40176 -1;40327 -1;37191 -1;37485 -1;39417 -1;3978\
    2 -1;37685 -1;37808 -1;40181 -1;40330 -1;42271 -1;42331 -1;42658 -1;42778 -1;42660 -1;4278\
    0 -1;42822 -1;42869 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10913 B12864.0;26475 B12864.49;27391 B12864.50;29056 B12864.5;29643 B12864.6;29075 B12864\
      .35;29651 B12864.36;31887 B12864.7;32026 B12864.8;37182 B12864.51;37482 B12864.52;37663 \
      B12864.13;37806 B12864.14;39412 B12864.39;39777 B12864.40;40176 B12864.15;40327 B12864.1\
      6;37191 B12864.53;37485 B12864.54;39417 B12864.21;39782 B12864.22;37685 B12864.43;37808 \
      B12864.44;40181 B12864.23;40330 B12864.24;42271 B12864.55;42331 B12864.56;42658 B12864.2\
      9;42778 B12864.30;42660 B12864.47;42780 B12864.48;42822 B12864.31;42869 B12864.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10910 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1055543) 67108864, degreeTerms% "10910 1;10\
    912 -1;28243 -1;28906 -1;29443 -1;30223 -1;32833 -1;33071 -1;34009 -1;34373 -1;37182 -1;37\
    482 -1;37663 -1;37806 -1;39412 -1;39777 -1;40176 -1;40327 -1;40945 -1;41112 -1;41341 -1;41\
    453 -1;41337 -1;41452 -1;42023 -1;42056 -1;42271 -1;42331 -1;42658 -1;42778 -1;42660 -1;42\
    780 -1;42822 -1;42869 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10912 B12864.0;28243 B12864.57;28906 B12864.58;29443 B12864.9;30223 B12864.10;32833 B12864.37;\
    33071 B12864.38;34009 B12864.11;34373 B12864.12;37182 B12864.51;37482 B12864.52;37663 B12864.1\
    3;37806 B12864.14;39412 B12864.39;39777 B12864.40;40176 B12864.15;40327 B12864.16;40945 B12864\
    .86;41112 B12864.83;41341 B12864.25;41453 B12864.64;41337 B12864.45;41452 B12864.46;42023 B128\
    64.85;42056 B12864.84;42271 B12864.55;42331 B12864.56;42658 B12864.29;42778 B12864.30;42660 B1\
    2864.47;42780 B12864.48;42822 B12864.31;42869 B12864.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10910 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-219463) 16777216, degreeTerms% "10910 1;10911 -\
    1;28249 -1;28912 -1;32840 -1;33076 -1;29462 -1;30228 -1;34017 -1;34379 -1;37191 -1;37485 -1;39\
    417 -1;39782 -1;37685 -1;37808 -1;40181 -1;40330 -1;40945 -1;41112 -1;41341 -1;41453 -1;41337 \
    -1;41452 -1;42023 -1;42056 -1;42271 -1;42331 -1;42658 -1;42778 -1;42660 -1;42780 -1;42822 -1;4\
    2869 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10911 B12864.0;28249 B12864.61;28912 B12864.62;32840 B12864.17;33076 B12864.18;29462 B128\
      64.41;30228 B12864.42;34017 B12864.19;34379 B12864.20;37191 B12864.53;37485 B12864.54;39\
      417 B12864.21;39782 B12864.22;37685 B12864.43;37808 B12864.44;40181 B12864.23;40330 B128\
      64.24;40945 B12864.86;41112 B12864.83;41341 B12864.25;41453 B12864.64;41337 B12864.45;41\
      452 B12864.46;42023 B12864.85;42056 B12864.84;42271 B12864.55;42331 B12864.56;42658 B128\
      64.29;42778 B12864.30;42660 B12864.47;42780 B12864.48;42822 B12864.31;42869 B12864.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10917 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-976583) 67108864, degreeTerms% "10917 1;10923 -\
    1;18827 -1;20649 -1;20655 -1;21384 -1;27392 -1;29650 -1;29657 -1;32028 -1;28909 -1;30226 -1;33\
    074 -1;34376 -1;37484 -1;37807 -1;39780 -1;40328 -1;28913 -1;33078 -1;30230 -1;34385 -1;37491 \
    -1;39795 -1;37814 -1;40339 -1;41109 -1;41449 -1;41455 -1;42053 -1;42332 -1;42779 -1;42784 -1;4\
    2870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10923 B12864.0;18827 B12864.63;20649 B12864.2;20655 B12864.34;21384 B12864.4;27392 B12864\
      .79;29650 B12864.6;29657 B12864.36;32028 B12864.8;28909 B12864.58;30226 B12864.10;33074 \
      B12864.38;34376 B12864.12;37484 B12864.80;37807 B12864.14;39780 B12864.40;40328 B12864.1\
      6;28913 B12864.62;33078 B12864.18;30230 B12864.42;34385 B12864.20;37491 B12864.54;39795 \
      B12864.22;37814 B12864.44;40339 B12864.24;41109 B12864.60;41449 B12864.26;41455 B12864.4\
      6;42053 B12864.28;42332 B12864.56;42779 B12864.30;42784 B12864.48;42870 B12864.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10917 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-800711) 67108864, degreeTerms% "10917 1;10922 -\
    1;19690 -1;20649 -1;21270 -1;21384 -1;29073 -1;29650 -1;31894 -1;32028 -1;29455 -1;30226 -1;34\
    013 -1;34376 -1;37683 -1;37807 -1;40179 -1;40328 -1;32842 -1;33078 -1;34019 -1;34385 -1;39430 \
    -1;39795 -1;40194 -1;40339 -1;41334 -1;41449 -1;42020 -1;42053 -1;42659 -1;42779 -1;42823 -1;4\
    2870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10922 B12864.0;19690 B12864.1;20649 B12864.2;21270 B12864.3;21384 B12864.4;29073 B12864.5;2965\
    0 B12864.6;31894 B12864.7;32028 B12864.8;29455 B12864.9;30226 B12864.10;34013 B12864.11;34376 \
    B12864.12;37683 B12864.13;37807 B12864.14;40179 B12864.15;40328 B12864.16;32842 B12864.17;3307\
    8 B12864.18;34019 B12864.19;34385 B12864.20;39430 B12864.21;39795 B12864.22;40194 B12864.23;40\
    339 B12864.24;41334 B12864.25;41449 B12864.26;42020 B12864.27;42053 B12864.28;42659 B12864.29;\
    42779 B12864.30;42823 B12864.31;42870 B12864.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10917 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-110111) 8388608, degreeTerms% "10917 1;1092\
    1 -1;19725 -1;20655 -1;21270 -1;21384 -1;29080 -1;29657 -1;31894 -1;32028 -1;32837 -1;3307\
    4 -1;34013 -1;34376 -1;39415 -1;39780 -1;40179 -1;40328 -1;29485 -1;30230 -1;34019 -1;3438\
    5 -1;37692 -1;37814 -1;40194 -1;40339 -1;41345 -1;41455 -1;42020 -1;42053 -1;42664 -1;4278\
    4 -1;42823 -1;42870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10921 B12864.0;19725 B12864.33;20655 B12864.34;21270 B12864.3;21384 B12864.4;29080 B12864\
      .69;29657 B12864.36;31894 B12864.7;32028 B12864.8;32837 B12864.37;33074 B12864.38;34013 \
      B12864.11;34376 B12864.12;39415 B12864.39;39780 B12864.40;40179 B12864.15;40328 B12864.1\
      6;29485 B12864.41;30230 B12864.42;34019 B12864.19;34385 B12864.20;37692 B12864.70;37814 \
      B12864.44;40194 B12864.23;40339 B12864.24;41345 B12864.45;41455 B12864.46;42020 B12864.2\
      7;42053 B12864.28;42664 B12864.47;42784 B12864.48;42823 B12864.31;42870 B12864.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10917 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-309829) 33554432, degreeTerms% "10917 1;10\
    920 -1;26495 -1;27392 -1;29073 -1;29650 -1;29080 -1;29657 -1;31894 -1;32028 -1;37190 -1;37\
    484 -1;37683 -1;37807 -1;39415 -1;39780 -1;40179 -1;40328 -1;37202 -1;37491 -1;39430 -1;39\
    795 -1;37692 -1;37814 -1;40194 -1;40339 -1;42272 -1;42332 -1;42659 -1;42779 -1;42664 -1;42\
    784 -1;42823 -1;42870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10920 B12864.0;26495 B12864.49;27392 B12864.79;29073 B12864.5;29650 B12864.6;29080 B12864\
      .69;29657 B12864.36;31894 B12864.7;32028 B12864.8;37190 B12864.51;37484 B12864.80;37683 \
      B12864.13;37807 B12864.14;39415 B12864.39;39780 B12864.40;40179 B12864.15;40328 B12864.1\
      6;37202 B12864.53;37491 B12864.54;39430 B12864.21;39795 B12864.22;37692 B12864.70;37814 \
      B12864.44;40194 B12864.23;40339 B12864.24;42272 B12864.55;42332 B12864.56;42659 B12864.2\
      9;42779 B12864.30;42664 B12864.47;42784 B12864.48;42823 B12864.31;42870 B12864.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10917 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-332311) 33554432, degreeTerms% "10917 1;10\
    919 -1;28246 -1;28909 -1;29455 -1;30226 -1;32837 -1;33074 -1;34013 -1;34376 -1;37190 -1;37\
    484 -1;37683 -1;37807 -1;39415 -1;39780 -1;40179 -1;40328 -1;40942 -1;41109 -1;41334 -1;41\
    449 -1;41345 -1;41455 -1;42020 -1;42053 -1;42272 -1;42332 -1;42659 -1;42779 -1;42664 -1;42\
    784 -1;42823 -1;42870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10919 B12864.0;28246 B12864.57;28909 B12864.58;29455 B12864.9;30226 B12864.10;32837 B12864.37;\
    33074 B12864.38;34013 B12864.11;34376 B12864.12;37190 B12864.51;37484 B12864.80;37683 B12864.1\
    3;37807 B12864.14;39415 B12864.39;39780 B12864.40;40179 B12864.15;40328 B12864.16;40942 B12864\
    .59;41109 B12864.60;41334 B12864.25;41449 B12864.26;41345 B12864.45;41455 B12864.46;42020 B128\
    64.27;42053 B12864.28;42272 B12864.55;42332 B12864.56;42659 B12864.29;42779 B12864.30;42664 B1\
    2864.47;42784 B12864.48;42823 B12864.31;42870 B12864.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10917 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-121395) 16777216, degreeTerms% "10917 1;10\
    918 -1;28250 -1;28913 -1;32842 -1;33078 -1;29485 -1;30230 -1;34019 -1;34385 -1;37202 -1;37\
    491 -1;39430 -1;39795 -1;37692 -1;37814 -1;40194 -1;40339 -1;40942 -1;41109 -1;41334 -1;41\
    449 -1;41345 -1;41455 -1;42020 -1;42053 -1;42272 -1;42332 -1;42659 -1;42779 -1;42664 -1;42\
    784 -1;42823 -1;42870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10918 B12864.0;28250 B12864.61;28913 B12864.62;32842 B12864.17;33078 B12864.18;29485 B128\
      64.41;30230 B12864.42;34019 B12864.19;34385 B12864.20;37202 B12864.53;37491 B12864.54;39\
      430 B12864.21;39795 B12864.22;37692 B12864.70;37814 B12864.44;40194 B12864.23;40339 B128\
      64.24;40942 B12864.59;41109 B12864.60;41334 B12864.25;41449 B12864.26;41345 B12864.45;41\
      455 B12864.46;42020 B12864.27;42053 B12864.28;42272 B12864.55;42332 B12864.56;42659 B128\
      64.29;42779 B12864.30;42664 B12864.47;42784 B12864.48;42823 B12864.31;42870 B12864.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10924 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-699195) 67108864, degreeTerms% "10924 1;10928 \
    -1;18828 -1;20652 -2;21385 -1;27393 -1;29652 -2;32029 -1;28910 -2;30227 -2;33075 -2;34378 -2;3\
    7486 -2;37809 -2;39783 -2;40331 -2;41111 -1;41451 -2;42055 -1;42333 -1;42781 -2;42871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10928 B12864.78;18828 B12864.63;20652 B12864.2;20652 B12864.34;21385 B12864.4;27393 B12864.79;\
    29652 B12864.6;29652 B12864.36;32029 B12864.8;28910 B12864.58;30227 B12864.10;33075 B12864.38;\
    34378 B12864.12;37486 B12864.80;37809 B12864.14;39783 B12864.40;40331 B12864.16;28910 B12864.6\
    2;33075 B12864.18;30227 B12864.42;34378 B12864.20;37486 B12864.54;39783 B12864.22;37809 B12864\
    .44;40331 B12864.24;41111 B12864.60;41451 B12864.26;41451 B12864.46;42055 B12864.28;42333 B128\
    64.56;42781 B12864.30;42781 B12864.48;42871 B12864.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10924 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-334339) 33554432, degreeTerms% "10924 1;10927 \
    -1;19697 -1;20652 -1;21272 -1;21385 -1;29077 -1;29652 -1;31895 -1;32029 -1;29460 -1;30227 -1;3\
    4015 -2;34378 -2;37687 -1;37809 -1;40182 -2;40331 -2;32838 -1;33075 -1;39418 -1;39783 -1;4133\
    6 -1;41451 -1;42022 -1;42055 -1;42661 -1;42781 -1;42824 -1;42871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10927 B12864.78;19697 B12864.1;20652 B12864.2;21272 B12864.81;21385 B12864.4;29077 B12864.5;29\
    652 B12864.6;31895 B12864.7;32029 B12864.8;29460 B12864.9;30227 B12864.10;34015 B12864.11;3437\
    8 B12864.12;37687 B12864.13;37809 B12864.14;40182 B12864.15;40331 B12864.16;32838 B12864.17;33\
    075 B12864.18;34015 B12864.19;34378 B12864.20;39418 B12864.21;39783 B12864.22;40182 B12864.23;\
    40331 B12864.24;41336 B12864.25;41451 B12864.26;42022 B12864.27;42055 B12864.28;42661 B12864.2\
    9;42781 B12864.30;42824 B12864.31;42871 B12864.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10924 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-334339) 33554432, degreeTerms% "10924 1;10927 \
    -1;19697 -1;20652 -1;21272 -1;21385 -1;29077 -1;29652 -1;31895 -1;32029 -1;32838 -1;33075 -1;3\
    4015 -2;34378 -2;39418 -1;39783 -1;40182 -2;40331 -2;29460 -1;30227 -1;37687 -1;37809 -1;4133\
    6 -1;41451 -1;42022 -1;42055 -1;42661 -1;42781 -1;42824 -1;42871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10927 B12864.78;19697 B12864.1;20652 B12864.2;21272 B12864.81;21385 B12864.4;29077 B12864.5;29\
    652 B12864.6;31895 B12864.7;32029 B12864.8;29460 B12864.9;30227 B12864.10;34015 B12864.11;3437\
    8 B12864.12;37687 B12864.13;37809 B12864.14;40182 B12864.15;40331 B12864.16;32838 B12864.17;33\
    075 B12864.18;34015 B12864.19;34378 B12864.20;39418 B12864.21;39783 B12864.22;40182 B12864.23;\
    40331 B12864.24;41336 B12864.25;41451 B12864.26;42022 B12864.27;42055 B12864.28;42661 B12864.2\
    9;42781 B12864.30;42824 B12864.31;42871 B12864.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12944


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10924 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-394051) 67108864, degreeTerms% "10924 1;10926 -\
    1;26496 -1;27393 -1;29077 -2;29652 -2;31895 -1;32029 -1;37193 -2;37486 -2;37687 -2;37809 -2;39\
    418 -2;39783 -2;40182 -2;40331 -2;42273 -1;42333 -1;42661 -2;42781 -2;42824 -1;42871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10926 B12864.78;26496 B12864.49;27393 B12864.79;29077 B12864.5;29652 B12864.6;29077 B12864.35;\
    29652 B12864.36;31895 B12864.7;32029 B12864.8;37193 B12864.51;37486 B12864.80;37687 B12864.13;\
    37809 B12864.14;39418 B12864.39;39783 B12864.40;40182 B12864.15;40331 B12864.16;37193 B12864.5\
    3;37486 B12864.54;39418 B12864.21;39783 B12864.22;37687 B12864.43;37809 B12864.44;40182 B12864\
    .23;40331 B12864.24;42273 B12864.55;42333 B12864.56;42661 B12864.29;42781 B12864.30;42661 B128\
    64.47;42781 B12864.48;42824 B12864.31;42871 B12864.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10924 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-696147) 67108864, degreeTerms% "10924 1;10925 -\
    1;28247 -1;28910 -1;29460 -1;30227 -1;32838 -1;33075 -1;34015 -1;34378 -1;37193 -1;37486 -1;37\
    687 -1;37809 -1;39418 -1;39783 -1;40182 -1;40331 -1;40944 -1;41111 -1;41336 -2;41451 -2;42022 \
    -1;42055 -1;42273 -1;42333 -1;42661 -2;42781 -2;42824 -1;42871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10925 B12864.78;28247 B12864.57;28910 B12864.58;29460 B12864.9;30227 B12864.10;32838 B128\
      64.37;33075 B12864.38;34015 B12864.11;34378 B12864.12;37193 B12864.51;37486 B12864.80;37\
      687 B12864.13;37809 B12864.14;39418 B12864.39;39783 B12864.40;40182 B12864.15;40331 B128\
      64.16;40944 B12864.59;41111 B12864.60;41336 B12864.25;41451 B12864.26;41336 B12864.45;41\
      451 B12864.46;42022 B12864.27;42055 B12864.28;42273 B12864.55;42333 B12864.56;42661 B128\
      64.29;42781 B12864.30;42661 B12864.47;42781 B12864.48;42824 B12864.31;42871 B12864.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10924 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-696147) 67108864, degreeTerms% "10924 1;10925 -\
    1;28247 -1;28910 -1;32838 -1;33075 -1;29460 -1;30227 -1;34015 -1;34378 -1;37193 -1;37486 -1;39\
    418 -1;39783 -1;37687 -1;37809 -1;40182 -1;40331 -1;40944 -1;41111 -1;41336 -2;41451 -2;42022 \
    -1;42055 -1;42273 -1;42333 -1;42661 -2;42781 -2;42824 -1;42871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10925 B12864.78;28247 B12864.57;28910 B12864.58;29460 B12864.9;30227 B12864.10;32838 B128\
      64.37;33075 B12864.38;34015 B12864.11;34378 B12864.12;37193 B12864.51;37486 B12864.80;37\
      687 B12864.13;37809 B12864.14;39418 B12864.39;39783 B12864.40;40182 B12864.15;40331 B128\
      64.16;40944 B12864.59;41111 B12864.60;41336 B12864.25;41451 B12864.26;41336 B12864.45;41\
      451 B12864.46;42022 B12864.27;42055 B12864.28;42273 B12864.55;42333 B12864.56;42661 B128\
      64.29;42781 B12864.30;42661 B12864.47;42781 B12864.48;42824 B12864.31;42871 B12864.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10929 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1655787) 33554432, degreeTerms% "10929 1;10932 \
    -1;19198 -1;20656 -1;21167 -1;21386 -1;27782 -1;29904 -2;33518 -2;34391 -2;27788 -1;29915 -1;3\
    3539 -1;34403 -1;37495 -1;40373 -2;40559 -2;33085 -1;35463 -1;36148 -1;36401 -1;42101 -1;4234\
    7 -2;33556 -1;40390 -1;42107 -1;42358 -1;42887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10932 B12864.87;19198 B12864.88;20656 B12864.89;21167 B12864.90;21386 B12864.91;27782 B12864.9\
    2;29904 B12864.93;33518 B12864.94;34391 B12864.95;27788 B12864.96;29915 B12864.97;33539 B12864\
    .98;34403 B12864.99;29904 B12864.100;37495 B12864.101;40373 B12864.102;40559 B12864.103;33085 \
    B12864.104;35463 B12864.105;36148 B12864.106;36401 B12864.107;33518 B12864.108;40373 B12864.10\
    9;42101 B12864.110;42347 B12864.111;33556 B12864.112;40390 B12864.113;42107 B12864.114;42358 B\
    12864.115;34391 B12864.116;40559 B12864.117;42347 B12864.118;42887 B12864.119"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10929 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (891433) 67108864, degreeTerms% "10929 1;1093\
    1 -1;19216 -1;20656 -1;21179 -1;21386 -1;27788 -1;29904 -1;33556 -1;34391 -1;27809 -1;2991\
    5 -2;33563 -2;34403 -2;37495 -1;40390 -2;40559 -2;33095 -1;35463 -1;36159 -1;36401 -1;3353\
    9 -1;40373 -1;42107 -1;42347 -1;42123 -1;42358 -2;42887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10931 B12864.87;19216 B12864.120;20656 B12864.89;21179 B12864.121;21386 B12864.91;27788 B12864\
    .122;29904 B12864.93;33556 B12864.123;34391 B12864.95;27809 B12864.124;29915 B12864.97;33563 B\
    12864.125;34403 B12864.99;29915 B12864.126;37495 B12864.101;40390 B12864.127;40559 B12864.103;\
    33095 B12864.128;35463 B12864.105;36159 B12864.129;36401 B12864.107;33539 B12864.130;40373 B12\
    864.109;42107 B12864.131;42347 B12864.111;33563 B12864.132;40390 B12864.113;42123 B12864.133;4\
    2358 B12864.115;34403 B12864.134;40559 B12864.117;42358 B12864.135;42887 B12864.119"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10929 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (184180516918461969862186257589209559)
    6072066657502822484839632301002326016, degreeTerms%
    "10929 1;10930 -1;20815 -1;21167 -1;21179 -1;21386 -1;33085 -1;33518 -1;33556 -1;34391 -1;\
      33095 -1;33539 -1;33563 -1;34403 -1;35463 -1;40373 -1;40390 -1;40559 -1;35681 -1;36148 -\
      2;36159 -2;36401 -2;42101 -1;42107 -2;42347 -2;42123 -1;42358 -2;42887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10930 B12864.87;20815 B12864.136;21167 B12864.90;21179 B12864.121;21386 B12864.91;33085 B12864\
    .137;33518 B12864.94;33556 B12864.123;34391 B12864.95;33095 B12864.138;33539 B12864.98;33563 B\
    12864.125;34403 B12864.99;35463 B12864.139;40373 B12864.102;40390 B12864.127;40559 B12864.103;\
    35681 B12864.140;36148 B12864.106;36159 B12864.129;36401 B12864.107;36148 B12864.141;42101 B12\
    864.110;42107 B12864.131;42347 B12864.111;36159 B12864.142;42107 B12864.114;42123 B12864.133;4\
    2358 B12864.115;36401 B12864.143;42347 B12864.118;42358 B12864.135;42887 B12864.119"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10929 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1655787) 33554432, degreeTerms% "10929 1;10932 \
    -1;19198 -1;27782 -1;27788 -1;29904 -2;33085 -1;33518 -2;33556 -1;34391 -2;20656 -1;29915 -1;3\
    7495 -1;35463 -1;40373 -2;40390 -1;40559 -2;21167 -1;33539 -1;36148 -1;42101 -1;42107 -1;4234\
    7 -2;21386 -1;34403 -1;36401 -1;42358 -1;42887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10932 B12864.87;19198 B12864.88;20656 B12864.89;21167 B12864.90;21386 B12864.91;27782 B12864.9\
    2;29904 B12864.93;33518 B12864.94;34391 B12864.95;27788 B12864.96;29915 B12864.97;33539 B12864\
    .98;34403 B12864.99;29904 B12864.100;37495 B12864.101;40373 B12864.102;40559 B12864.103;33085 \
    B12864.104;35463 B12864.105;36148 B12864.106;36401 B12864.107;33518 B12864.108;40373 B12864.10\
    9;42101 B12864.110;42347 B12864.111;33556 B12864.112;40390 B12864.113;42107 B12864.114;42358 B\
    12864.115;34391 B12864.116;40559 B12864.117;42347 B12864.118;42887 B12864.119"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10929 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (891433) 67108864, degreeTerms% "10929 1;1093\
    1 -1;19216 -1;27788 -1;27809 -1;29915 -2;33095 -1;33539 -1;33563 -2;34403 -2;20656 -1;2990\
    4 -1;37495 -1;35463 -1;40373 -1;40390 -2;40559 -2;21179 -1;33556 -1;36159 -1;42107 -1;4212\
    3 -1;42358 -2;21386 -1;34391 -1;36401 -1;42347 -1;42887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10931 B12864.87;19216 B12864.120;20656 B12864.89;21179 B12864.121;21386 B12864.91;27788 B12864\
    .122;29904 B12864.93;33556 B12864.123;34391 B12864.95;27809 B12864.124;29915 B12864.97;33563 B\
    12864.125;34403 B12864.99;29915 B12864.126;37495 B12864.101;40390 B12864.127;40559 B12864.103;\
    33095 B12864.128;35463 B12864.105;36159 B12864.129;36401 B12864.107;33539 B12864.130;40373 B12\
    864.109;42107 B12864.131;42347 B12864.111;33563 B12864.132;40390 B12864.113;42123 B12864.133;4\
    2358 B12864.115;34403 B12864.134;40559 B12864.117;42358 B12864.135;42887 B12864.119"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10929 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (508893) 16777216, degreeTerms% "10929 1;1093\
    0 -1;20815 -1;33085 -1;33095 -1;35463 -1;35681 -1;36148 -2;36159 -2;36401 -2;21167 -1;3351\
    8 -1;33539 -1;40373 -1;42101 -1;42107 -2;42347 -2;21179 -1;33556 -1;33563 -1;40390 -1;4212\
    3 -1;42358 -2;21386 -1;34391 -1;34403 -1;40559 -1;42887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10930 B12864.87;20815 B12864.136;21167 B12864.90;21179 B12864.121;21386 B12864.91;33085 B12864\
    .137;33518 B12864.94;33556 B12864.123;34391 B12864.95;33095 B12864.138;33539 B12864.98;33563 B\
    12864.125;34403 B12864.99;35463 B12864.139;40373 B12864.102;40390 B12864.127;40559 B12864.103;\
    35681 B12864.140;36148 B12864.106;36159 B12864.129;36401 B12864.107;36148 B12864.141;42101 B12\
    864.110;42107 B12864.131;42347 B12864.111;36159 B12864.142;42107 B12864.114;42123 B12864.133;4\
    2358 B12864.115;36401 B12864.143;42347 B12864.118;42358 B12864.135;42887 B12864.119"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10933 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (416695) 33554432, degreeTerms% "10933 1;1093\
    8 -1;19199 -1;20657 -1;21168 -1;21387 -1;27783 -2;29905 -2;33520 -2;34393 -2;29908 -1;3749\
    6 -1;40374 -1;40560 -1;33088 -1;35464 -1;36149 -1;36402 -1;33522 -2;40376 -2;42102 -2;4234\
    8 -2;34395 -1;40562 -1;42350 -1;42888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10938 B12864.144;19199 B12864.88;20657 B12864.89;21168 B12864.90;21387 B12864.91;27783 B12864.\
    92;29905 B12864.93;33520 B12864.94;34393 B12864.95;27783 B12864.96;29905 B12864.97;33520 B1286\
    4.98;34393 B12864.99;29908 B12864.100;37496 B12864.101;40374 B12864.102;40560 B12864.103;3308\
    8 B12864.104;35464 B12864.105;36149 B12864.106;36402 B12864.107;33522 B12864.108;40376 B12864.\
    109;42102 B12864.110;42348 B12864.111;33522 B12864.112;40376 B12864.113;42102 B12864.114;4234\
    8 B12864.115;34395 B12864.116;40562 B12864.117;42350 B12864.118;42888 B12864.119"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10933 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (591543) 16777216, degreeTerms% "10933 1;10937 -\
    1;19217 -1;20657 -1;21180 -1;21387 -1;27794 -2;29905 -2;33557 -2;34393 -2;29918 -1;37496 -1;40\
    391 -1;40560 -1;33097 -1;35464 -1;36160 -1;36402 -1;33542 -2;40376 -2;42110 -2;42348 -2;34405 \
    -1;40562 -1;42360 -1;42888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10937 B12864.144;19217 B12864.120;20657 B12864.89;21180 B12864.121;21387 B12864.91;27794 \
      B12864.122;29905 B12864.93;33557 B12864.123;34393 B12864.95;27794 B12864.145;29905 B1286\
      4.97;33557 B12864.125;34393 B12864.99;29918 B12864.126;37496 B12864.101;40391 B12864.127\
      \x3b40560 B12864.103;33097 B12864.128;35464 B12864.105;36160 B12864.129;36402 B12864.107\
      \x3b33542 B12864.130;40376 B12864.109;42110 B12864.131;42348 B12864.111;33542 B12864.132\
      \x3b40376 B12864.113;42110 B12864.146;42348 B12864.115;34405 B12864.134;40562 B12864.117\
      \x3b42360 B12864.135;42888 B12864.119"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10933 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-479596235152887216952767864835738199)
    13856374333745918986868891555570122752, degreeTerms%
    "10933 1;10936 -1;20816 -1;21168 -1;21180 -1;21387 -1;33086 -2;33520 -2;33557 -2;34393 -2;\
      35465 -1;40374 -1;40391 -1;40560 -1;35682 -1;36149 -1;36160 -1;36402 -1;36151 -2;42102 -\
      2;42110 -2;42348 -2;36403 -1;42350 -1;42360 -1;42888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10936 B12864.144;20816 B12864.136;21168 B12864.90;21180 B12864.121;21387 B12864.91;33086 \
      B12864.137;33520 B12864.94;33557 B12864.123;34393 B12864.95;33086 B12864.138;33520 B1286\
      4.98;33557 B12864.125;34393 B12864.99;35465 B12864.139;40374 B12864.102;40391 B12864.127\
      \x3b40560 B12864.103;35682 B12864.140;36149 B12864.106;36160 B12864.129;36402 B12864.107\
      \x3b36151 B12864.141;42102 B12864.110;42110 B12864.131;42348 B12864.111;36151 B12864.142\
      \x3b42102 B12864.114;42110 B12864.146;42348 B12864.115;36403 B12864.143;42350 B12864.118\
      \x3b42360 B12864.135;42888 B12864.119"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10933 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3343739) 67108864, degreeTerms% "10933 1;1\
    0935 -1;19202 -1;27783 -1;27794 -1;29905 -1;33086 -1;33520 -1;33557 -1;34393 -1;20659 -1;2\
    9908 -1;29918 -1;37496 -1;35465 -1;40374 -1;40391 -1;40560 -1;21170 -1;33522 -1;33542 -1;4\
    0376 -1;36151 -1;42102 -1;42110 -1;42348 -1;21389 -1;34395 -1;34405 -1;40562 -1;36403 -1;4\
    2350 -1;42360 -1;42888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10935 B12864.147;19202 B12864.148;27783 B12864.92;27794 B12864.122;29905 B12864.93;33086 B1286\
    4.137;33520 B12864.94;33557 B12864.123;34393 B12864.95;20659 B12864.149;29908 B12864.100;2991\
    8 B12864.126;37496 B12864.101;35465 B12864.139;40374 B12864.102;40391 B12864.127;40560 B12864.\
    103;21170 B12864.150;33522 B12864.108;33542 B12864.130;40376 B12864.109;36151 B12864.141;4210\
    2 B12864.110;42110 B12864.131;42348 B12864.111;21389 B12864.151;34395 B12864.116;34405 B12864.\
    134;40562 B12864.117;36403 B12864.143;42350 B12864.118;42360 B12864.135;42888 B12864.119"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3343739) 67108864, degreeTerms% "10933 1;1\
    0935 -1;19202 -1;27783 -1;27794 -1;29905 -1;33086 -1;33520 -1;33557 -1;34393 -1;20659 -1;2\
    9908 -1;29918 -1;37496 -1;35465 -1;40374 -1;40391 -1;40560 -1;21170 -1;33522 -1;33542 -1;4\
    0376 -1;36151 -1;42102 -1;42110 -1;42348 -1;21389 -1;34395 -1;34405 -1;40562 -1;36403 -1;4\
    2350 -1;42360 -1;42888 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10933 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (3834643) 33554432, degreeTerms% "10933 1;10934 \
    -1;20818 -1;33088 -1;33097 -1;35464 -1;35682 -1;36149 -1;36160 -1;36402 -1;21170 -2;33522 -2;3\
    3542 -2;40376 -2;36151 -2;42102 -2;42110 -2;42348 -2;21389 -1;34395 -1;34405 -1;40562 -1;3640\
    3 -1;42350 -1;42360 -1;42888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10934 B12864.144;20818 B12864.152;33088 B12864.104;33097 B12864.128;35464 B12864.105;35682 B12\
    864.140;36149 B12864.106;36160 B12864.129;36402 B12864.107;21170 B12864.150;33522 B12864.108;3\
    3542 B12864.130;40376 B12864.109;36151 B12864.141;42102 B12864.110;42110 B12864.131;42348 B128\
    64.111;21170 B12864.153;33522 B12864.112;33542 B12864.132;40376 B12864.113;36151 B12864.142;42\
    102 B12864.114;42110 B12864.146;42348 B12864.115;21389 B12864.151;34395 B12864.116;34405 B1286\
    4.134;40562 B12864.117;36403 B12864.143;42350 B12864.118;42360 B12864.135;42888 B12864.119"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10939 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2554497) 67108864, degreeTerms% "10939 1;1\
    0945 -1;19200 -1;20658 -1;21169 -1;21388 -1;27784 -1;29907 -1;33521 -1;34394 -1;27789 -1;2\
    9917 -1;33540 -1;34404 -1;29912 -1;37498 -1;40375 -1;40561 -1;33091 -1;35457 -1;36142 -1;3\
    6395 -1;33525 -1;40382 -1;42103 -1;42349 -1;33559 -1;40396 -1;42108 -1;42359 -1;34399 -1;4\
    0568 -1;42356 -1;42889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10945 B12864.144;19200 B12864.88;20658 B12864.89;21169 B12864.154;21388 B12864.91;27784 B12864\
    .92;29907 B12864.93;33521 B12864.94;34394 B12864.95;27789 B12864.96;29917 B12864.97;33540 B128\
    64.98;34404 B12864.99;29912 B12864.100;37498 B12864.101;40375 B12864.102;40561 B12864.103;3309\
    1 B12864.104;35457 B12864.105;36142 B12864.155;36395 B12864.107;33525 B12864.108;40382 B12864.\
    109;42103 B12864.110;42349 B12864.111;33559 B12864.112;40396 B12864.113;42108 B12864.114;4235\
    9 B12864.115;34399 B12864.116;40568 B12864.117;42356 B12864.118;42889 B12864.119"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12960


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10939 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (4787743) 33554432, degreeTerms% "10939 1;10944 -\
    1;19218 -1;20658 -1;21181 -1;21388 -1;27796 -1;29907 -1;33558 -1;34394 -1;27810 -1;29917 -1;33\
    564 -1;34404 -1;29923 -1;37498 -1;40392 -1;40561 -1;33101 -1;35457 -1;36155 -1;36395 -1;33546 \
    -1;40382 -1;42115 -1;42349 -1;33567 -1;40396 -1;42124 -1;42359 -1;34408 -1;40568 -1;42366 -1;4\
    2889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10944 B12864.144;19218 B12864.120;20658 B12864.89;21181 B12864.121;21388 B12864.91;27796 \
      B12864.122;29907 B12864.93;33558 B12864.123;34394 B12864.95;27810 B12864.124;29917 B1286\
      4.97;33564 B12864.125;34404 B12864.99;29923 B12864.126;37498 B12864.101;40392 B12864.127\
      \x3b40561 B12864.103;33101 B12864.128;35457 B12864.105;36155 B12864.129;36395 B12864.107\
      \x3b33546 B12864.130;40382 B12864.109;42115 B12864.131;42349 B12864.111;33567 B12864.132\
      \x3b40396 B12864.113;42124 B12864.133;42359 B12864.115;34408 B12864.134;40568 B12864.117\
      \x3b42366 B12864.135;42889 B12864.119"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10939 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (8555543) 67108864, degreeTerms% "10939 1;10943 -\
    1;20817 -1;21169 -1;21181 -1;21388 -1;33087 -1;33521 -1;33558 -1;34394 -1;33096 -1;33540 -1;33\
    564 -1;34404 -1;35467 -1;40375 -1;40392 -1;40561 -1;35679 -1;36142 -1;36155 -1;36395 -1;36151 \
    -1;42103 -1;42115 -1;42349 -1;36161 -1;42108 -1;42124 -1;42359 -1;36406 -1;42356 -1;42366 -1;4\
    2889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10943 B12864.144;20817 B12864.136;21169 B12864.154;21181 B12864.121;21388 B12864.91;33087 B128\
    64.137;33521 B12864.94;33558 B12864.123;34394 B12864.95;33096 B12864.138;33540 B12864.98;3356\
    4 B12864.125;34404 B12864.99;35467 B12864.139;40375 B12864.102;40392 B12864.127;40561 B12864.1\
    03;35679 B12864.156;36142 B12864.155;36155 B12864.129;36395 B12864.107;36151 B12864.157;42103 \
    B12864.110;42115 B12864.131;42349 B12864.111;36161 B12864.142;42108 B12864.114;42124 B12864.13\
    3;42359 B12864.115;36406 B12864.143;42356 B12864.118;42366 B12864.135;42889 B12864.119"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10939 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-522078633256605556669086143674531717)
    6928187166872959493434445777785061376, degreeTerms%
    "10939 1;10942 -1;19205 -1;27784 -1;27796 -1;29907 -1;33087 -1;33521 -1;33558 -1;34394 -1;\
      20662 -1;29912 -1;29923 -1;37498 -1;35467 -1;40375 -1;40392 -1;40561 -1;21170 -1;33525 -\
      1;33546 -1;40382 -1;36151 -1;42103 -1;42115 -1;42349 -1;21392 -1;34399 -1;34408 -1;4056\
      8 -1;36406 -1;42356 -1;42366 -1;42889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10942 B12864.144;19205 B12864.148;27784 B12864.92;27796 B12864.122;29907 B12864.93;33087 B1286\
    4.137;33521 B12864.94;33558 B12864.123;34394 B12864.95;20662 B12864.149;29912 B12864.100;2992\
    3 B12864.126;37498 B12864.101;35467 B12864.139;40375 B12864.102;40392 B12864.127;40561 B12864.\
    103;21170 B12864.158;33525 B12864.108;33546 B12864.130;40382 B12864.109;36151 B12864.157;4210\
    3 B12864.110;42115 B12864.131;42349 B12864.111;21392 B12864.151;34399 B12864.116;34408 B12864.\
    134;40568 B12864.117;36406 B12864.143;42356 B12864.118;42366 B12864.135;42889 B12864.119"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10939 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-6130643) 67108864, degreeTerms% "10939 1;10\
    941 -1;19219 -1;27789 -1;27810 -1;29917 -1;33096 -1;33540 -1;33564 -1;34404 -1;20662 -1;29\
    912 -1;29923 -1;37498 -1;35467 -1;40375 -1;40392 -1;40561 -1;21182 -1;33559 -1;33567 -1;40\
    396 -1;36161 -1;42108 -1;42124 -1;42359 -1;21392 -1;34399 -1;34408 -1;40568 -1;36406 -1;42\
    356 -1;42366 -1;42889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10941 B12864.144;19219 B12864.159;27789 B12864.96;27810 B12864.124;29917 B12864.97;33096 B1286\
    4.138;33540 B12864.98;33564 B12864.125;34404 B12864.99;20662 B12864.149;29912 B12864.100;2992\
    3 B12864.126;37498 B12864.101;35467 B12864.139;40375 B12864.102;40392 B12864.127;40561 B12864.\
    103;21182 B12864.153;33559 B12864.112;33567 B12864.132;40396 B12864.113;36161 B12864.142;4210\
    8 B12864.114;42124 B12864.133;42359 B12864.115;21392 B12864.151;34399 B12864.116;34408 B12864.\
    134;40568 B12864.117;36406 B12864.143;42356 B12864.118;42366 B12864.135;42889 B12864.119"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10939 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (17956949) 67108864, degreeTerms% "10939 1;10\
    940 -1;20809 -1;33091 -1;33101 -1;35457 -1;35679 -1;36142 -1;36155 -1;36395 -1;21170 -1;33\
    525 -1;33546 -1;40382 -1;36151 -1;42103 -1;42115 -1;42349 -1;21182 -1;33559 -1;33567 -1;40\
    396 -1;36161 -1;42108 -1;42124 -1;42359 -1;21392 -1;34399 -1;34408 -1;40568 -1;36406 -1;42\
    356 -1;42366 -1;42889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10940 B12864.144;20809 B12864.152;33091 B12864.104;33101 B12864.128;35457 B12864.105;35679 B12\
    864.156;36142 B12864.155;36155 B12864.129;36395 B12864.107;21170 B12864.158;33525 B12864.108;3\
    3546 B12864.130;40382 B12864.109;36151 B12864.157;42103 B12864.110;42115 B12864.131;42349 B128\
    64.111;21182 B12864.153;33559 B12864.112;33567 B12864.132;40396 B12864.113;36161 B12864.142;42\
    108 B12864.114;42124 B12864.133;42359 B12864.115;21392 B12864.151;34399 B12864.116;34408 B1286\
    4.134;40568 B12864.117;36406 B12864.143;42356 B12864.118;42366 B12864.135;42889 B12864.119"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10946 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-682745) 33554432, degreeTerms% "10946 1;10948 -\
    1;19203 -1;20660 -1;21171 -1;21390 -1;27786 -1;29909 -3;33523 -2;34397 -3;27791 -1;33541 -2;37\
    499 -1;40377 -3;40563 -2;33089 -1;35466 -1;36152 -1;36404 -1;42104 -1;42351 -3;42109 -1;42890 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10948 B12864.160;19203 B12864.88;20660 B12864.89;21171 B12864.90;21390 B12864.91;27786 B12864.\
    92;29909 B12864.93;33523 B12864.94;34397 B12864.95;27791 B12864.96;29909 B12864.161;33541 B128\
    64.98;34397 B12864.162;29909 B12864.100;37499 B12864.101;40377 B12864.102;40563 B12864.103;330\
    89 B12864.104;35466 B12864.105;36152 B12864.106;36404 B12864.107;33523 B12864.108;40377 B12864\
    .109;42104 B12864.110;42351 B12864.111;33541 B12864.112;40377 B12864.163;42109 B12864.114;4235\
    1 B12864.164;34397 B12864.116;40563 B12864.117;42351 B12864.118;42890 B12864.119"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10946 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-682745) 33554432, degreeTerms% "10946 1;10948 -\
    1;19203 -1;20660 -1;21171 -1;21390 -1;27791 -1;29909 -3;33541 -2;34397 -3;27786 -1;33523 -2;37\
    499 -1;40377 -3;40563 -2;33089 -1;35466 -1;36152 -1;36404 -1;42109 -1;42351 -3;42104 -1;42890 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10948 B12864.160;19203 B12864.88;20660 B12864.89;21171 B12864.90;21390 B12864.91;27786 B12864.\
    92;29909 B12864.93;33523 B12864.94;34397 B12864.95;27791 B12864.96;29909 B12864.161;33541 B128\
    64.98;34397 B12864.162;29909 B12864.100;37499 B12864.101;40377 B12864.102;40563 B12864.103;330\
    89 B12864.104;35466 B12864.105;36152 B12864.106;36404 B12864.107;33523 B12864.108;40377 B12864\
    .109;42104 B12864.110;42351 B12864.111;33541 B12864.112;40377 B12864.163;42109 B12864.114;4235\
    1 B12864.164;34397 B12864.116;40563 B12864.117;42351 B12864.118;42890 B12864.119"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10946 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1653534672575780437501117991055)
    35494216806390423241907689750528, degreeTerms%
    "10946 1;10947 -1;20819 -1;21171 -2;21390 -1;33089 -2;33523 -2;33541 -2;34397 -2;35466 -1;4037\
    7 -2;40563 -1;35683 -1;36152 -4;36404 -2;42104 -2;42109 -2;42351 -4;42890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10947 B12864.87;20819 B12864.136;21171 B12864.90;21171 B12864.165;21390 B12864.91;33089 B\
      12864.137;33523 B12864.94;33541 B12864.123;34397 B12864.95;33089 B12864.166;33541 B12864\
      .98;33523 B12864.125;34397 B12864.162;35466 B12864.139;40377 B12864.102;40377 B12864.167\
      \x3b40563 B12864.103;35683 B12864.140;36152 B12864.106;36152 B12864.168;36404 B12864.107\
      \x3b36152 B12864.141;42104 B12864.110;42109 B12864.169;42351 B12864.111;36152 B12864.170\
      \x3b42109 B12864.114;42104 B12864.133;42351 B12864.164;36404 B12864.143;42351 B12864.118\
      \x3b42351 B12864.171;42890 B12864.119"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10946 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-682745) 33554432, degreeTerms% "10946 1;10948 -\
    1;19203 -1;27786 -1;27791 -1;29909 -3;33089 -1;33523 -2;33541 -2;34397 -3;20660 -1;37499 -1;35\
    466 -1;40377 -3;40563 -2;21171 -1;36152 -1;42104 -1;42109 -1;42351 -3;21390 -1;36404 -1;42890 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10948 B12864.160;19203 B12864.88;20660 B12864.89;21171 B12864.90;21390 B12864.91;27786 B12864.\
    92;29909 B12864.93;33523 B12864.94;34397 B12864.95;27791 B12864.96;29909 B12864.161;33541 B128\
    64.98;34397 B12864.162;29909 B12864.100;37499 B12864.101;40377 B12864.102;40563 B12864.103;330\
    89 B12864.104;35466 B12864.105;36152 B12864.106;36404 B12864.107;33523 B12864.108;40377 B12864\
    .109;42104 B12864.110;42351 B12864.111;33541 B12864.112;40377 B12864.163;42109 B12864.114;4235\
    1 B12864.164;34397 B12864.116;40563 B12864.117;42351 B12864.118;42890 B12864.119"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10946 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-682745) 33554432, degreeTerms% "10946 1;10948 -\
    1;19203 -1;27791 -1;27786 -1;29909 -3;33089 -1;33541 -2;33523 -2;34397 -3;20660 -1;37499 -1;35\
    466 -1;40377 -3;40563 -2;21171 -1;36152 -1;42109 -1;42104 -1;42351 -3;21390 -1;36404 -1;42890 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10948 B12864.160;19203 B12864.88;20660 B12864.89;21171 B12864.90;21390 B12864.91;27786 B12864.\
    92;29909 B12864.93;33523 B12864.94;34397 B12864.95;27791 B12864.96;29909 B12864.161;33541 B128\
    64.98;34397 B12864.162;29909 B12864.100;37499 B12864.101;40377 B12864.102;40563 B12864.103;330\
    89 B12864.104;35466 B12864.105;36152 B12864.106;36404 B12864.107;33523 B12864.108;40377 B12864\
    .109;42104 B12864.110;42351 B12864.111;33541 B12864.112;40377 B12864.163;42109 B12864.114;4235\
    1 B12864.164;34397 B12864.116;40563 B12864.117;42351 B12864.118;42890 B12864.119"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10946 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1563167) 33554432, degreeTerms% "10946 1;10947 \
    -1;20819 -1;33089 -2;35466 -1;35683 -1;36152 -4;36404 -2;21171 -2;33523 -2;33541 -2;40377 -2;4\
    2104 -2;42109 -2;42351 -4;21390 -1;34397 -2;40563 -1;42890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10947 B12864.87;20819 B12864.136;21171 B12864.90;21171 B12864.165;21390 B12864.91;33089 B\
      12864.137;33523 B12864.94;33541 B12864.123;34397 B12864.95;33089 B12864.166;33541 B12864\
      .98;33523 B12864.125;34397 B12864.162;35466 B12864.139;40377 B12864.102;40377 B12864.167\
      \x3b40563 B12864.103;35683 B12864.140;36152 B12864.106;36152 B12864.168;36404 B12864.107\
      \x3b36152 B12864.141;42104 B12864.110;42109 B12864.169;42351 B12864.111;36152 B12864.170\
      \x3b42109 B12864.114;42104 B12864.133;42351 B12864.164;36404 B12864.143;42351 B12864.118\
      \x3b42351 B12864.171;42890 B12864.119"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10949 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-7779317) 67108864, degreeTerms% "10949 1;1\
    0955 -1;19204 -1;20661 -1;21172 -1;21391 -1;27787 -1;29911 -1;33524 -1;34398 -1;27795 -1;2\
    9920 -1;33543 -1;34406 -1;29914 -1;37501 -1;40378 -1;40564 -1;33093 -1;35460 -1;36150 -1;3\
    6397 -1;33527 -1;40383 -1;42105 -1;42352 -1;33561 -1;40397 -1;42111 -1;42361 -1;34401 -1;4\
    0569 -1;42357 -1;42891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10955 B12864.144;19204 B12864.88;20661 B12864.89;21172 B12864.90;21391 B12864.91;27787 B12864.\
    92;29911 B12864.93;33524 B12864.94;34398 B12864.95;27795 B12864.96;29920 B12864.97;33543 B1286\
    4.98;34406 B12864.99;29914 B12864.100;37501 B12864.101;40378 B12864.102;40564 B12864.103;3309\
    3 B12864.104;35460 B12864.172;36150 B12864.106;36397 B12864.173;33527 B12864.108;40383 B12864.\
    109;42105 B12864.110;42352 B12864.111;33561 B12864.112;40397 B12864.113;42111 B12864.114;4236\
    1 B12864.115;34401 B12864.116;40569 B12864.117;42357 B12864.118;42891 B12864.119"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10949 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (5473165) 33554432, degreeTerms% "10949 1;10\
    954 -1;19209 -1;20661 -1;21177 -1;21391 -1;27792 -1;29911 -1;33549 -1;34398 -1;27801 -1;29\
    920 -1;33550 -1;34406 -1;29921 -1;37501 -1;40385 -1;40564 -1;33099 -1;35460 -1;36146 -1;36\
    397 -1;33544 -1;40383 -1;42114 -1;42352 -1;33565 -1;40397 -1;42117 -1;42361 -1;34407 -1;40\
    569 -1;42365 -1;42891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10954 B12864.144;19209 B12864.120;20661 B12864.89;21177 B12864.174;21391 B12864.91;27792 \
      B12864.122;29911 B12864.93;33549 B12864.123;34398 B12864.95;27801 B12864.124;29920 B1286\
      4.97;33550 B12864.125;34406 B12864.99;29921 B12864.126;37501 B12864.101;40385 B12864.127\
      \x3b40564 B12864.103;33099 B12864.128;35460 B12864.172;36146 B12864.175;36397 B12864.173\
      \x3b33544 B12864.130;40383 B12864.109;42114 B12864.131;42352 B12864.111;33565 B12864.132\
      \x3b40397 B12864.113;42117 B12864.133;42361 B12864.115;34407 B12864.134;40569 B12864.117\
      \x3b42365 B12864.135;42891 B12864.119"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10949 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (20758041) 67108864, degreeTerms% "10949 1;1\
    0953 -1;20820 -1;21172 -1;21177 -1;21391 -1;33090 -1;33524 -1;33549 -1;34398 -1;33098 -1;3\
    3543 -1;33550 -1;34406 -1;35468 -1;40378 -1;40385 -1;40564 -1;35680 -1;36150 -1;36146 -1;3\
    6397 -1;36152 -1;42105 -1;42114 -1;42352 -1;36162 -1;42111 -1;42117 -1;42361 -1;36407 -1;4\
    2357 -1;42365 -1;42891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10953 B12864.144;20820 B12864.136;21172 B12864.90;21177 B12864.174;21391 B12864.91;33090 \
      B12864.137;33524 B12864.94;33549 B12864.123;34398 B12864.95;33098 B12864.138;33543 B1286\
      4.98;33550 B12864.125;34406 B12864.99;35468 B12864.139;40378 B12864.102;40385 B12864.127\
      \x3b40564 B12864.103;35680 B12864.176;36150 B12864.106;36146 B12864.175;36397 B12864.173\
      \x3b36152 B12864.157;42105 B12864.110;42114 B12864.131;42352 B12864.111;36162 B12864.142\
      \x3b42111 B12864.114;42117 B12864.133;42361 B12864.115;36407 B12864.143;42357 B12864.118\
      \x3b42365 B12864.135;42891 B12864.119"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10949 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-13098145133629380598584135555623)
    141976867225561692967630759002112, degreeTerms%
    "10949 1;10952 -1;19206 -1;27787 -1;27792 -1;29911 -1;33090 -1;33524 -1;33549 -1;34398 -1;\
      20663 -1;29914 -1;29921 -1;37501 -1;35468 -1;40378 -1;40385 -1;40564 -1;21171 -1;33527 -\
      1;33544 -1;40383 -1;36152 -1;42105 -1;42114 -1;42352 -1;21393 -1;34401 -1;34407 -1;4056\
      9 -1;36407 -1;42357 -1;42365 -1;42891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10952 B12864.144;19206 B12864.148;27787 B12864.92;27792 B12864.122;29911 B12864.93;33090 B1286\
    4.137;33524 B12864.94;33549 B12864.123;34398 B12864.95;20663 B12864.149;29914 B12864.100;2992\
    1 B12864.126;37501 B12864.101;35468 B12864.139;40378 B12864.102;40385 B12864.127;40564 B12864.\
    103;21171 B12864.158;33527 B12864.108;33544 B12864.130;40383 B12864.109;36152 B12864.157;4210\
    5 B12864.110;42114 B12864.131;42352 B12864.111;21393 B12864.151;34401 B12864.116;34407 B12864.\
    134;40569 B12864.117;36407 B12864.143;42357 B12864.118;42365 B12864.135;42891 B12864.119"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10949 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-6334205) 33554432, degreeTerms% "10949 1;1\
    0951 -1;19220 -1;27795 -1;27801 -1;29920 -1;33098 -1;33543 -1;33550 -1;34406 -1;20663 -1;2\
    9914 -1;29921 -1;37501 -1;35468 -1;40378 -1;40385 -1;40564 -1;21183 -1;33561 -1;33565 -1;4\
    0397 -1;36162 -1;42111 -1;42117 -1;42361 -1;21393 -1;34401 -1;34407 -1;40569 -1;36407 -1;4\
    2357 -1;42365 -1;42891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10951 B12864.144;19220 B12864.159;27795 B12864.96;27801 B12864.124;29920 B12864.97;33098 B1286\
    4.138;33543 B12864.98;33550 B12864.125;34406 B12864.99;20663 B12864.149;29914 B12864.100;2992\
    1 B12864.126;37501 B12864.101;35468 B12864.139;40378 B12864.102;40385 B12864.127;40564 B12864.\
    103;21183 B12864.153;33561 B12864.112;33565 B12864.132;40397 B12864.113;36162 B12864.142;4211\
    1 B12864.114;42117 B12864.133;42361 B12864.115;21393 B12864.151;34401 B12864.116;34407 B12864.\
    134;40569 B12864.117;36407 B12864.143;42357 B12864.118;42365 B12864.135;42891 B12864.119"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12976


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10949 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (3720001) 33554432, degreeTerms% "10949 1;10950 -\
    1;20810 -1;33093 -1;33099 -1;35460 -1;35680 -1;36150 -1;36146 -1;36397 -1;21171 -1;33527 -1;33\
    544 -1;40383 -1;36152 -1;42105 -1;42114 -1;42352 -1;21183 -1;33561 -1;33565 -1;40397 -1;36162 \
    -1;42111 -1;42117 -1;42361 -1;21393 -1;34401 -1;34407 -1;40569 -1;36407 -1;42357 -1;42365 -1;4\
    2891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10950 B12864.144;20810 B12864.177;33093 B12864.104;33099 B12864.128;35460 B12864.172;35680 B12\
    864.176;36150 B12864.106;36146 B12864.175;36397 B12864.173;21171 B12864.158;33527 B12864.108;3\
    3544 B12864.130;40383 B12864.109;36152 B12864.157;42105 B12864.110;42114 B12864.131;42352 B128\
    64.111;21183 B12864.153;33561 B12864.112;33565 B12864.132;40397 B12864.113;36162 B12864.142;42\
    111 B12864.114;42117 B12864.133;42361 B12864.115;21393 B12864.151;34401 B12864.116;34407 B1286\
    4.134;40569 B12864.117;36407 B12864.143;42357 B12864.118;42365 B12864.135;42891 B12864.119"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10956 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (8233239) 67108864, degreeTerms% "10956 1;10961 -\
    1;19207 -1;20664 -1;21173 -1;21394 -1;27797 -2;29931 -2;33548 -2;34410 -2;29936 -1;37508 -1;40\
    384 -1;40570 -1;33109 -1;35455 -1;36140 -1;36394 -1;33574 -2;40409 -2;42116 -2;42367 -2;34415 \
    -1;40582 -1;42386 -1;42892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10961 B12864.144;19207 B12864.88;20664 B12864.89;21173 B12864.154;21394 B12864.91;27797 B12864\
    .92;29931 B12864.93;33548 B12864.94;34410 B12864.95;27797 B12864.96;29931 B12864.97;33548 B128\
    64.98;34410 B12864.99;29936 B12864.100;37508 B12864.101;40384 B12864.102;40570 B12864.103;3310\
    9 B12864.104;35455 B12864.105;36140 B12864.155;36394 B12864.107;33574 B12864.108;40409 B12864.\
    109;42116 B12864.110;42367 B12864.111;33574 B12864.112;40409 B12864.113;42116 B12864.114;4236\
    7 B12864.115;34415 B12864.116;40582 B12864.117;42386 B12864.118;42892 B12864.119"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10956 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5662327) 67108864, degreeTerms% "10956 1;10960 \
    -1;19221 -1;20664 -1;21185 -1;21394 -1;27811 -2;29931 -2;33569 -2;34410 -2;29941 -1;37508 -1;4\
    0398 -1;40570 -1;33116 -1;35455 -1;36154 -1;36394 -1;33581 -2;40409 -2;42126 -2;42367 -2;3441\
    9 -1;40582 -1;42388 -1;42892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10960 B12864.144;19221 B12864.120;20664 B12864.89;21185 B12864.121;21394 B12864.91;27811 \
      B12864.178;29931 B12864.93;33569 B12864.123;34410 B12864.95;27811 B12864.124;29931 B1286\
      4.97;33569 B12864.125;34410 B12864.99;29941 B12864.126;37508 B12864.101;40398 B12864.127\
      \x3b40570 B12864.103;33116 B12864.128;35455 B12864.105;36154 B12864.129;36394 B12864.107\
      \x3b33581 B12864.130;40409 B12864.109;42126 B12864.169;42367 B12864.111;33581 B12864.132\
      \x3b40409 B12864.113;42126 B12864.133;42367 B12864.115;34419 B12864.134;40582 B12864.117\
      \x3b42388 B12864.135;42892 B12864.119"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10956 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-589168651108502212621006772963219213)
    12144133315005644969679264602004652032, degreeTerms%
    "10956 1;10959 -1;20821 -1;21173 -1;21185 -1;21394 -1;33103 -2;33548 -2;33569 -2;34410 -2;\
      35470 -1;40384 -1;40398 -1;40570 -1;35676 -1;36140 -1;36154 -1;36394 -1;36159 -2;42116 -\
      2;42126 -2;42367 -2;36412 -1;42386 -1;42388 -1;42892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10959 B12864.144;20821 B12864.136;21173 B12864.154;21185 B12864.121;21394 B12864.91;33103 B128\
    64.137;33548 B12864.94;33569 B12864.123;34410 B12864.95;33103 B12864.138;33548 B12864.98;3356\
    9 B12864.125;34410 B12864.99;35470 B12864.139;40384 B12864.102;40398 B12864.127;40570 B12864.1\
    03;35676 B12864.156;36140 B12864.155;36154 B12864.129;36394 B12864.107;36159 B12864.157;42116 \
    B12864.110;42126 B12864.169;42367 B12864.111;36159 B12864.179;42116 B12864.114;42126 B12864.13\
    3;42367 B12864.115;36412 B12864.143;42386 B12864.118;42388 B12864.135;42892 B12864.119"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10956 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-218337) 2097152, degreeTerms% "10956 1;1095\
    8 -1;19223 -1;27797 -1;27811 -1;29931 -1;33103 -1;33548 -1;33569 -1;34410 -1;20669 -1;2993\
    6 -1;29941 -1;37508 -1;35470 -1;40384 -1;40398 -1;40570 -1;21179 -1;33574 -1;33581 -1;4040\
    9 -1;36159 -1;42116 -1;42126 -1;42367 -1;21397 -1;34415 -1;34419 -1;40582 -1;36412 -1;4238\
    6 -1;42388 -1;42892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10958 B12864.147;19223 B12864.148;27797 B12864.92;27811 B12864.178;29931 B12864.93;33103 B1286\
    4.137;33548 B12864.94;33569 B12864.123;34410 B12864.95;20669 B12864.149;29936 B12864.100;2994\
    1 B12864.126;37508 B12864.101;35470 B12864.139;40384 B12864.102;40398 B12864.127;40570 B12864.\
    103;21179 B12864.158;33574 B12864.108;33581 B12864.130;40409 B12864.109;36159 B12864.157;4211\
    6 B12864.110;42126 B12864.169;42367 B12864.111;21397 B12864.151;34415 B12864.116;34419 B12864.\
    134;40582 B12864.117;36412 B12864.143;42386 B12864.118;42388 B12864.135;42892 B12864.119"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-218337) 2097152, degreeTerms% "10956 1;1095\
    8 -1;19223 -1;27797 -1;27811 -1;29931 -1;33103 -1;33548 -1;33569 -1;34410 -1;20669 -1;2993\
    6 -1;29941 -1;37508 -1;35470 -1;40384 -1;40398 -1;40570 -1;21179 -1;33574 -1;33581 -1;4040\
    9 -1;36159 -1;42116 -1;42126 -1;42367 -1;21397 -1;34415 -1;34419 -1;40582 -1;36412 -1;4238\
    6 -1;42388 -1;42892 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10956 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (184734858639503629656148100674031387)
    6072066657502822484839632301002326016, degreeTerms%
    "10956 1;10957 -1;20806 -1;33109 -1;33116 -1;35455 -1;35676 -1;36140 -1;36154 -1;36394 -1;\
      21179 -2;33574 -2;33581 -2;40409 -2;36159 -2;42116 -2;42126 -2;42367 -2;21397 -1;34415 -\
      1;34419 -1;40582 -1;36412 -1;42386 -1;42388 -1;42892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10957 B12864.144;20806 B12864.152;33109 B12864.104;33116 B12864.128;35455 B12864.105;35676 B12\
    864.156;36140 B12864.155;36154 B12864.129;36394 B12864.107;21179 B12864.158;33574 B12864.108;3\
    3581 B12864.130;40409 B12864.109;36159 B12864.157;42116 B12864.110;42126 B12864.169;42367 B128\
    64.111;21179 B12864.180;33574 B12864.112;33581 B12864.132;40409 B12864.113;36159 B12864.179;42\
    116 B12864.114;42126 B12864.133;42367 B12864.115;21397 B12864.151;34415 B12864.116;34419 B1286\
    4.134;40582 B12864.117;36412 B12864.143;42386 B12864.118;42388 B12864.135;42892 B12864.119"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10962 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (330559) 67108864, degreeTerms% "10962 1;1096\
    6 -1;19210 -1;20666 -1;21178 -1;21395 -1;27802 -2;29932 -2;33551 -2;34411 -2;29938 -1;3750\
    9 -1;40386 -1;40571 -1;33111 -1;35458 -1;36145 -1;36396 -1;33576 -2;40410 -2;42118 -2;4236\
    8 -2;34417 -1;40583 -1;42387 -1;42893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10966 B12864.181;19210 B12864.88;20666 B12864.89;21178 B12864.154;21395 B12864.91;27802 B12864\
    .92;29932 B12864.93;33551 B12864.94;34411 B12864.95;27802 B12864.96;29932 B12864.97;33551 B128\
    64.98;34411 B12864.99;29938 B12864.100;37509 B12864.101;40386 B12864.102;40571 B12864.103;3311\
    1 B12864.104;35458 B12864.105;36145 B12864.155;36396 B12864.107;33576 B12864.108;40410 B12864.\
    109;42118 B12864.110;42368 B12864.111;33576 B12864.112;40410 B12864.113;42118 B12864.114;4236\
    8 B12864.115;34417 B12864.116;40583 B12864.117;42387 B12864.118;42893 B12864.119"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (330559) 67108864, degreeTerms% "10962 1;1096\
    6 -1;19210 -1;20666 -1;21178 -1;21395 -1;27802 -2;29932 -2;33551 -2;34411 -2;29938 -1;3750\
    9 -1;40386 -1;40571 -1;33111 -1;35458 -1;36145 -1;36396 -1;33576 -2;40410 -2;42118 -2;4236\
    8 -2;34417 -1;40583 -1;42387 -1;42893 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10962 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1052129331831139570901563665806761)
    659827349225996142231851978836672512, degreeTerms%
    "10962 1;10965 -1;20822 -1;21178 -2;21395 -1;33104 -2;33551 -4;34411 -2;35471 -1;40386 -2;4057\
    1 -1;35677 -1;36145 -2;36396 -1;36160 -2;42118 -4;42368 -2;36413 -1;42387 -2;42893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10965 B12864.144;20822 B12864.136;21178 B12864.154;21178 B12864.174;21395 B12864.91;33104 B128\
    64.137;33551 B12864.94;33551 B12864.123;34411 B12864.95;33104 B12864.138;33551 B12864.98;3355\
    1 B12864.125;34411 B12864.99;35471 B12864.139;40386 B12864.102;40386 B12864.127;40571 B12864.1\
    03;35677 B12864.156;36145 B12864.155;36145 B12864.175;36396 B12864.107;36160 B12864.157;42118 \
    B12864.110;42118 B12864.169;42368 B12864.111;36160 B12864.179;42118 B12864.114;42118 B12864.13\
    3;42368 B12864.115;36413 B12864.143;42387 B12864.118;42387 B12864.135;42893 B12864.119"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10962 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-286835980882184570989831144293)
    10141204801825835211973625643008, degreeTerms%
    "10962 1;10964 -1;19224 -1;27802 -2;29932 -1;33104 -1;33551 -2;34411 -1;20670 -1;29938 -2;\
      37509 -1;35471 -1;40386 -2;40571 -1;21180 -1;33576 -2;40410 -1;36160 -1;42118 -2;42368 -\
      1;21398 -1;34417 -2;40583 -1;36413 -1;42387 -2;42893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10964 B12864.182;19224 B12864.148;27802 B12864.92;27802 B12864.178;29932 B12864.93;33104 B1286\
    4.137;33551 B12864.94;33551 B12864.123;34411 B12864.95;20670 B12864.149;29938 B12864.100;2993\
    8 B12864.126;37509 B12864.101;35471 B12864.139;40386 B12864.102;40386 B12864.127;40571 B12864.\
    103;21180 B12864.158;33576 B12864.108;33576 B12864.130;40410 B12864.109;36160 B12864.157;4211\
    8 B12864.110;42118 B12864.169;42368 B12864.111;21398 B12864.151;34417 B12864.116;34417 B12864.\
    134;40583 B12864.117;36413 B12864.143;42387 B12864.118;42387 B12864.135;42893 B12864.119"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1898123) 67108864, degreeTerms% "10962 1;1\
    0964 -1;19224 -1;27802 -2;29932 -1;33104 -1;33551 -2;34411 -1;20670 -1;29938 -2;37509 -1;3\
    5471 -1;40386 -2;40571 -1;21180 -1;33576 -2;40410 -1;36160 -1;42118 -2;42368 -1;21398 -1;3\
    4417 -2;40583 -1;36413 -1;42387 -2;42893 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10962 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (483658417150251270835404223727135501)
    13856374333745918986868891555570122752, degreeTerms%
    "10962 1;10963 -1;20807 -1;33111 -2;35458 -1;35677 -1;36145 -2;36396 -1;21180 -2;33576 -4;4041\
    0 -2;36160 -2;42118 -4;42368 -2;21398 -1;34417 -2;40583 -1;36413 -1;42387 -2;42893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10963 B12864.144;20807 B12864.152;33111 B12864.104;33111 B12864.128;35458 B12864.105;35677 B12\
    864.156;36145 B12864.155;36145 B12864.175;36396 B12864.107;21180 B12864.158;33576 B12864.108;3\
    3576 B12864.130;40410 B12864.109;36160 B12864.157;42118 B12864.110;42118 B12864.169;42368 B128\
    64.111;21180 B12864.180;33576 B12864.112;33576 B12864.132;40410 B12864.113;36160 B12864.179;42\
    118 B12864.114;42118 B12864.133;42368 B12864.115;21398 B12864.151;34417 B12864.116;34417 B1286\
    4.134;40583 B12864.117;36413 B12864.143;42387 B12864.118;42387 B12864.135;42893 B12864.119"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10967 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1199823) 16777216, degreeTerms% "10967 1;10970 \
    -1;19211 -1;20668 -1;21175 -1;21396 -1;27799 -1;29933 -2;33552 -2;34412 -2;27803 -1;29935 -1;3\
    3554 -1;34413 -1;37510 -1;40389 -2;40574 -2;33105 -1;35461 -1;36144 -1;36399 -1;42121 -1;4237\
    2 -2;33570 -1;40401 -1;42122 -1;42373 -1;42894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10970 B12864.87;19211 B12864.88;20668 B12864.89;21175 B12864.154;21396 B12864.91;27799 B12864.\
    92;29933 B12864.93;33552 B12864.94;34412 B12864.95;27803 B12864.96;29935 B12864.97;33554 B1286\
    4.98;34413 B12864.99;29933 B12864.100;37510 B12864.101;40389 B12864.102;40574 B12864.103;3310\
    5 B12864.104;35461 B12864.105;36144 B12864.155;36399 B12864.107;33552 B12864.108;40389 B12864.\
    109;42121 B12864.110;42372 B12864.111;33570 B12864.112;40401 B12864.113;42122 B12864.114;4237\
    3 B12864.115;34412 B12864.116;40574 B12864.117;42372 B12864.118;42894 B12864.119"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10967 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2881525) 16777216, degreeTerms% "10967 1;1\
    0969 -1;19222 -1;20668 -1;21184 -1;21396 -1;27803 -1;29933 -1;33570 -1;34412 -1;27812 -1;2\
    9935 -2;33572 -2;34413 -2;37510 -1;40401 -2;40574 -2;33107 -1;35461 -1;36157 -1;36399 -1;3\
    3554 -1;40389 -1;42122 -1;42372 -1;42129 -1;42373 -2;42894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10969 B12864.87;19222 B12864.120;20668 B12864.89;21184 B12864.174;21396 B12864.91;27803 B12864\
    .122;29933 B12864.93;33570 B12864.123;34412 B12864.95;27812 B12864.124;29935 B12864.97;33572 B\
    12864.125;34413 B12864.99;29935 B12864.126;37510 B12864.101;40401 B12864.127;40574 B12864.103;\
    33107 B12864.128;35461 B12864.105;36157 B12864.129;36399 B12864.107;33554 B12864.130;40389 B12\
    864.109;42122 B12864.131;42372 B12864.111;33572 B12864.132;40401 B12864.113;42129 B12864.133;4\
    2373 B12864.115;34413 B12864.134;40574 B12864.117;42373 B12864.135;42894 B12864.119"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10967 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (994385063106210062878283544248689)
    5111167220120220946834707324076032, degreeTerms%
    "10967 1;10968 -1;20811 -1;21175 -1;21184 -1;21396 -1;33105 -1;33552 -1;33570 -1;34412 -1;\
      33107 -1;33554 -1;33572 -1;34413 -1;35461 -1;40389 -1;40401 -1;40574 -1;35678 -1;36144 -\
      2;36157 -2;36399 -2;42121 -1;42122 -2;42372 -2;42129 -1;42373 -2;42894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10968 B12864.87;20811 B12864.136;21175 B12864.154;21184 B12864.174;21396 B12864.91;33105 \
      B12864.137;33552 B12864.94;33570 B12864.123;34412 B12864.95;33107 B12864.138;33554 B1286\
      4.98;33572 B12864.125;34413 B12864.99;35461 B12864.139;40389 B12864.102;40401 B12864.127\
      \x3b40574 B12864.103;35678 B12864.140;36144 B12864.155;36157 B12864.129;36399 B12864.107\
      \x3b36144 B12864.157;42121 B12864.110;42122 B12864.131;42372 B12864.111;36157 B12864.142\
      \x3b42122 B12864.114;42129 B12864.133;42373 B12864.115;36399 B12864.143;42372 B12864.118\
      \x3b42373 B12864.135;42894 B12864.119"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12976
end
end

/- ENReplay.Batches.Degree.B0203 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12992


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10967 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1199823) 16777216, degreeTerms% "10967 1;10970 -\
    1;19211 -1;27799 -1;27803 -1;29933 -2;33105 -1;33552 -2;33570 -1;34412 -2;20668 -1;29935 -1;37\
    510 -1;35461 -1;40389 -2;40401 -1;40574 -2;21175 -1;33554 -1;36144 -1;42121 -1;42122 -1;42372 \
    -2;21396 -1;34413 -1;36399 -1;42373 -1;42894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10970 B12864.87;19211 B12864.88;20668 B12864.89;21175 B12864.154;21396 B12864.91;27799 B12864.\
    92;29933 B12864.93;33552 B12864.94;34412 B12864.95;27803 B12864.96;29935 B12864.97;33554 B1286\
    4.98;34413 B12864.99;29933 B12864.100;37510 B12864.101;40389 B12864.102;40574 B12864.103;3310\
    5 B12864.104;35461 B12864.105;36144 B12864.155;36399 B12864.107;33552 B12864.108;40389 B12864.\
    109;42121 B12864.110;42372 B12864.111;33570 B12864.112;40401 B12864.113;42122 B12864.114;4237\
    3 B12864.115;34412 B12864.116;40574 B12864.117;42372 B12864.118;42894 B12864.119"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10967 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2881525) 16777216, degreeTerms% "10967 1;10969 \
    -1;19222 -1;27803 -1;27812 -1;29935 -2;33107 -1;33554 -1;33572 -2;34413 -2;20668 -1;29933 -1;3\
    7510 -1;35461 -1;40389 -1;40401 -2;40574 -2;21184 -1;33570 -1;36157 -1;42122 -1;42129 -1;4237\
    3 -2;21396 -1;34412 -1;36399 -1;42372 -1;42894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10969 B12864.87;19222 B12864.120;20668 B12864.89;21184 B12864.174;21396 B12864.91;27803 B12864\
    .122;29933 B12864.93;33570 B12864.123;34412 B12864.95;27812 B12864.124;29935 B12864.97;33572 B\
    12864.125;34413 B12864.99;29935 B12864.126;37510 B12864.101;40401 B12864.127;40574 B12864.103;\
    33107 B12864.128;35461 B12864.105;36157 B12864.129;36399 B12864.107;33554 B12864.130;40389 B12\
    864.109;42122 B12864.131;42372 B12864.111;33572 B12864.132;40401 B12864.113;42129 B12864.133;4\
    2373 B12864.115;34413 B12864.134;40574 B12864.117;42373 B12864.135;42894 B12864.119"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10967 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (13056123) 67108864, degreeTerms% "10967 1;10968 \
    -1;20811 -1;33105 -1;33107 -1;35461 -1;35678 -1;36144 -2;36157 -2;36399 -2;21175 -1;33552 -1;3\
    3554 -1;40389 -1;42121 -1;42122 -2;42372 -2;21184 -1;33570 -1;33572 -1;40401 -1;42129 -1;4237\
    3 -2;21396 -1;34412 -1;34413 -1;40574 -1;42894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10968 B12864.87;20811 B12864.136;21175 B12864.154;21184 B12864.174;21396 B12864.91;33105 \
      B12864.137;33552 B12864.94;33570 B12864.123;34412 B12864.95;33107 B12864.138;33554 B1286\
      4.98;33572 B12864.125;34413 B12864.99;35461 B12864.139;40389 B12864.102;40401 B12864.127\
      \x3b40574 B12864.103;35678 B12864.140;36144 B12864.155;36157 B12864.129;36399 B12864.107\
      \x3b36144 B12864.157;42121 B12864.110;42122 B12864.131;42372 B12864.111;36157 B12864.142\
      \x3b42122 B12864.114;42129 B12864.133;42373 B12864.115;36399 B12864.143;42372 B12864.118\
      \x3b42373 B12864.135;42894 B12864.119"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10971 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-13065) 4194304, degreeTerms% "10971 1;1097\
    5 -1;19225 -1;20671 -1;21187 -1;21399 -1;27879 -2;29942 -2;33584 -2;34422 -2;33867 -1;3751\
    1 -1;40411 -1;40584 -1;35003 -1;35474 -1;36165 -1;36416 -1;39335 -2;41491 -2;42132 -2;4238\
    9 -2;40578 -1;42895 -1;42991 -1;43050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10975 B12864.183;19225 B12864.184;20671 B12864.185;21187 B12864.186;21399 B12864.187;27879 B12\
    864.188;29942 B12864.189;33584 B12864.190;34422 B12864.191;27879 B12864.192;29942 B12864.193;3\
    3584 B12864.194;34422 B12864.195;33867 B12864.196;37511 B12864.197;40411 B12864.198;40584 B128\
    64.199;35003 B12864.200;35474 B12864.201;36165 B12864.202;36416 B12864.203;39335 B12864.204;41\
    491 B12864.205;42132 B12864.206;42389 B12864.207;39335 B12864.208;41491 B12864.209;42132 B1286\
    4.210;42389 B12864.211;40578 B12864.212;42895 B12864.213;42991 B12864.214;43050 B12864.215"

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
noncomputable def row4 : WeightedRow := ⟨mkRat (-13065) 4194304, degreeTerms% "10971 1;1097\
    5 -1;19225 -1;20671 -1;21187 -1;21399 -1;27879 -2;29942 -2;33584 -2;34422 -2;33867 -1;3751\
    1 -1;40411 -1;40584 -1;35003 -1;35474 -1;36165 -1;36416 -1;39335 -2;41491 -2;42132 -2;4238\
    9 -2;40578 -1;42895 -1;42991 -1;43050 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10971 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-96749) 67108864, degreeTerms% "10971 1;1097\
    4 -1;20942 -1;21187 -2;21399 -1;33119 -2;33584 -4;34422 -2;40341 -1;40411 -2;40584 -1;3589\
    4 -1;36165 -2;36416 -1;42058 -2;42132 -4;42389 -2;42936 -1;42991 -2;43050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10974 B12864.216;20942 B12864.217;21187 B12864.186;21187 B12864.218;21399 B12864.187;33119 B12\
    864.219;33584 B12864.190;33584 B12864.220;34422 B12864.191;33119 B12864.221;33584 B12864.194;3\
    3584 B12864.222;34422 B12864.195;40341 B12864.223;40411 B12864.198;40411 B12864.224;40584 B128\
    64.199;35894 B12864.225;36165 B12864.202;36165 B12864.226;36416 B12864.203;42058 B12864.227;42\
    132 B12864.206;42132 B12864.228;42389 B12864.207;42058 B12864.229;42132 B12864.210;42132 B1286\
    4.230;42389 B12864.211;42936 B12864.231;42991 B12864.214;42991 B12864.232;43050 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10971 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-539677) 67108864, degreeTerms% "10971 1;10973 -\
    1;22839 -1;27879 -2;29942 -1;33119 -1;33584 -2;34422 -1;23928 -1;33867 -2;37511 -1;40341 -1;40\
    411 -2;40584 -1;31540 -1;39335 -2;41491 -1;42058 -1;42132 -2;42389 -1;34421 -1;40578 -2;42895 \
    -1;42936 -1;42991 -2;43050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10973 B12864.233;22839 B12864.234;27879 B12864.188;27879 B12864.235;29942 B12864.189;33119 B12\
    864.219;33584 B12864.190;33584 B12864.220;34422 B12864.191;23928 B12864.236;33867 B12864.196;3\
    3867 B12864.237;37511 B12864.197;40341 B12864.223;40411 B12864.198;40411 B12864.224;40584 B128\
    64.199;31540 B12864.238;39335 B12864.204;39335 B12864.239;41491 B12864.205;42058 B12864.227;42\
    132 B12864.206;42132 B12864.228;42389 B12864.207;34421 B12864.240;40578 B12864.212;40578 B1286\
    4.241;42895 B12864.213;42936 B12864.231;42991 B12864.214;42991 B12864.232;43050 B12864.215"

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
noncomputable def row7 : WeightedRow := ⟨mkRat (-539677) 67108864, degreeTerms% "10971 1;10973 -\
    1;22839 -1;27879 -2;29942 -1;33119 -1;33584 -2;34422 -1;23928 -1;33867 -2;37511 -1;40341 -1;40\
    411 -2;40584 -1;31540 -1;39335 -2;41491 -1;42058 -1;42132 -2;42389 -1;34421 -1;40578 -2;42895 \
    -1;42936 -1;42991 -2;43050 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10971 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-24949) 16777216, degreeTerms% "10971 1;1097\
    2 -1;30323 -1;35003 -2;35474 -1;35894 -1;36165 -2;36416 -1;31540 -2;39335 -4;41491 -2;4205\
    8 -2;42132 -4;42389 -2;34421 -1;40578 -2;42895 -1;42936 -1;42991 -2;43050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10972 B12864.216;30323 B12864.242;35003 B12864.200;35003 B12864.243;35474 B12864.201;35894 B12\
    864.225;36165 B12864.202;36165 B12864.226;36416 B12864.203;31540 B12864.238;39335 B12864.204;3\
    9335 B12864.239;41491 B12864.205;42058 B12864.227;42132 B12864.206;42132 B12864.228;42389 B128\
    64.207;31540 B12864.244;39335 B12864.208;39335 B12864.245;41491 B12864.209;42058 B12864.229;42\
    132 B12864.210;42132 B12864.230;42389 B12864.211;34421 B12864.240;40578 B12864.212;40578 B1286\
    4.241;42895 B12864.213;42936 B12864.231;42991 B12864.214;42991 B12864.232;43050 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10976 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-411895) 33554432, degreeTerms% "10976 1;10982 -\
    1;19226 -1;20672 -1;21188 -1;21400 -1;27869 -1;29943 -1;33585 -1;34423 -1;27880 -1;29944 -1;33\
    587 -1;34424 -1;33839 -1;37512 -1;40413 -1;40586 -1;35006 -1;35476 -1;36168 -1;36419 -1;39275 \
    -1;41493 -1;42134 -1;42391 -1;39313 -1;41494 -1;42135 -1;42392 -1;40557 -1;42897 -1;42992 -1;4\
    3051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10982 B12864.216;19226 B12864.184;20672 B12864.185;21188 B12864.186;21400 B12864.187;27869 B12\
    864.188;29943 B12864.189;33585 B12864.190;34423 B12864.191;27880 B12864.192;29944 B12864.193;3\
    3587 B12864.194;34424 B12864.195;33839 B12864.196;37512 B12864.197;40413 B12864.198;40586 B128\
    64.199;35006 B12864.200;35476 B12864.201;36168 B12864.202;36419 B12864.203;39275 B12864.204;41\
    493 B12864.205;42134 B12864.206;42391 B12864.207;39313 B12864.208;41494 B12864.209;42135 B1286\
    4.210;42392 B12864.211;40557 B12864.212;42897 B12864.213;42992 B12864.214;43051 B12864.215"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10976 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-162465) 67108864, degreeTerms% "10976 1;10\
    981 -1;19229 -1;20672 -1;21191 -1;21400 -1;27883 -1;29943 -1;33589 -1;34423 -1;27886 -1;29\
    944 -1;33590 -1;34424 -1;33849 -1;37512 -1;40415 -1;40586 -1;35008 -1;35476 -1;36170 -1;36\
    419 -1;39286 -1;41493 -1;42137 -1;42391 -1;39320 -1;41494 -1;42138 -1;42392 -1;40566 -1;42\
    897 -1;42994 -1;43051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10981 B12864.216;19229 B12864.246;20672 B12864.185;21191 B12864.218;21400 B12864.187;27883 B12\
    864.235;29943 B12864.189;33589 B12864.220;34423 B12864.191;27886 B12864.247;29944 B12864.193;3\
    3590 B12864.222;34424 B12864.195;33849 B12864.237;37512 B12864.197;40415 B12864.224;40586 B128\
    64.199;35008 B12864.243;35476 B12864.201;36170 B12864.226;36419 B12864.203;39286 B12864.239;41\
    493 B12864.205;42137 B12864.228;42391 B12864.207;39320 B12864.245;41494 B12864.209;42138 B1286\
    4.230;42392 B12864.211;40566 B12864.241;42897 B12864.213;42994 B12864.232;43051 B12864.215"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10976 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-471703) 67108864, degreeTerms% "10976 1;10\
    980 -1;20943 -1;21188 -1;21191 -1;21400 -1;33120 -1;33585 -1;33589 -1;34423 -1;33121 -1;33\
    587 -1;33590 -1;34424 -1;40342 -1;40413 -1;40415 -1;40586 -1;35896 -1;36168 -1;36170 -1;36\
    419 -1;42059 -1;42134 -1;42137 -1;42391 -1;42060 -1;42135 -1;42138 -1;42392 -1;42937 -1;42\
    992 -1;42994 -1;43051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10980 B12864.216;20943 B12864.217;21188 B12864.186;21191 B12864.218;21400 B12864.187;33120 B12\
    864.219;33585 B12864.190;33589 B12864.220;34423 B12864.191;33121 B12864.221;33587 B12864.194;3\
    3590 B12864.222;34424 B12864.195;40342 B12864.223;40413 B12864.198;40415 B12864.224;40586 B128\
    64.199;35896 B12864.225;36168 B12864.202;36170 B12864.226;36419 B12864.203;42059 B12864.227;42\
    134 B12864.206;42137 B12864.228;42391 B12864.207;42060 B12864.248;42135 B12864.210;42138 B1286\
    4.230;42392 B12864.211;42937 B12864.231;42992 B12864.214;42994 B12864.232;43051 B12864.215"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10976 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-411507) 33554432, degreeTerms% "10976 1;10\
    979 -1;22816 -1;27869 -1;27883 -1;29943 -1;33120 -1;33585 -1;33589 -1;34423 -1;23919 -1;33\
    839 -1;33849 -1;37512 -1;40342 -1;40413 -1;40415 -1;40586 -1;31522 -1;39275 -1;39286 -1;41\
    493 -1;42059 -1;42134 -1;42137 -1;42391 -1;34402 -1;40557 -1;40566 -1;42897 -1;42937 -1;42\
    992 -1;42994 -1;43051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10979 B12864.216;22816 B12864.234;27869 B12864.188;27883 B12864.235;29943 B12864.189;33120 B12\
    864.219;33585 B12864.190;33589 B12864.220;34423 B12864.191;23919 B12864.236;33839 B12864.196;3\
    3849 B12864.237;37512 B12864.197;40342 B12864.223;40413 B12864.198;40415 B12864.224;40586 B128\
    64.199;31522 B12864.238;39275 B12864.204;39286 B12864.239;41493 B12864.205;42059 B12864.227;42\
    134 B12864.206;42137 B12864.228;42391 B12864.207;34402 B12864.240;40557 B12864.212;40566 B1286\
    4.241;42897 B12864.213;42937 B12864.231;42992 B12864.214;42994 B12864.232;43051 B12864.215"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10976 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1110831) 67108864, degreeTerms% "10976 1;1\
    0978 -1;22833 -1;27880 -1;27886 -1;29944 -1;33121 -1;33587 -1;33590 -1;34424 -1;23919 -1;3\
    3839 -1;33849 -1;37512 -1;40342 -1;40413 -1;40415 -1;40586 -1;31536 -1;39313 -1;39320 -1;4\
    1494 -1;42060 -1;42135 -1;42138 -1;42392 -1;34402 -1;40557 -1;40566 -1;42897 -1;42937 -1;4\
    2992 -1;42994 -1;43051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10978 B12864.216;22833 B12864.249;27880 B12864.192;27886 B12864.247;29944 B12864.193;33121 B12\
    864.221;33587 B12864.194;33590 B12864.222;34424 B12864.195;23919 B12864.236;33839 B12864.196;3\
    3849 B12864.237;37512 B12864.197;40342 B12864.223;40413 B12864.198;40415 B12864.224;40586 B128\
    64.199;31536 B12864.244;39313 B12864.208;39320 B12864.245;41494 B12864.209;42060 B12864.248;42\
    135 B12864.210;42138 B12864.230;42392 B12864.211;34402 B12864.240;40557 B12864.212;40566 B1286\
    4.241;42897 B12864.213;42937 B12864.231;42992 B12864.214;42994 B12864.232;43051 B12864.215"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10976 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1488045) 67108864, degreeTerms% "10976 1;1\
    0977 -1;30319 -1;35006 -1;35008 -1;35476 -1;35896 -1;36168 -1;36170 -1;36419 -1;31522 -1;3\
    9275 -1;39286 -1;41493 -1;42059 -1;42134 -1;42137 -1;42391 -1;31536 -1;39313 -1;39320 -1;4\
    1494 -1;42060 -1;42135 -1;42138 -1;42392 -1;34402 -1;40557 -1;40566 -1;42897 -1;42937 -1;4\
    2992 -1;42994 -1;43051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10977 B12864.216;30319 B12864.242;35006 B12864.200;35008 B12864.243;35476 B12864.201;35896 B12\
    864.225;36168 B12864.202;36170 B12864.226;36419 B12864.203;31522 B12864.238;39275 B12864.204;3\
    9286 B12864.239;41493 B12864.205;42059 B12864.227;42134 B12864.206;42137 B12864.228;42391 B128\
    64.207;31536 B12864.244;39313 B12864.208;39320 B12864.245;41494 B12864.209;42060 B12864.248;42\
    135 B12864.210;42138 B12864.230;42392 B12864.211;34402 B12864.240;40557 B12864.212;40566 B1286\
    4.241;42897 B12864.213;42937 B12864.231;42992 B12864.214;42994 B12864.232;43051 B12864.215"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10983 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (64869) 67108864, degreeTerms% "10983 1;1098\
    8 -1;19227 -1;20673 -1;21190 -1;21401 -1;27881 -2;29946 -2;33588 -2;34425 -2;33868 -1;3751\
    4 -1;40414 -1;40587 -1;35004 -1;35475 -1;36167 -1;36418 -1;39331 -2;41495 -2;42136 -2;4239\
    3 -2;40576 -1;42898 -1;42993 -1;43052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10988 B12864.216;19227 B12864.184;20673 B12864.185;21190 B12864.186;21401 B12864.187;27881 B12\
    864.188;29946 B12864.189;33588 B12864.190;34425 B12864.191;27881 B12864.192;29946 B12864.193;3\
    3588 B12864.194;34425 B12864.195;33868 B12864.196;37514 B12864.197;40414 B12864.198;40587 B128\
    64.199;35004 B12864.200;35475 B12864.201;36167 B12864.202;36418 B12864.203;39331 B12864.204;41\
    495 B12864.205;42136 B12864.206;42393 B12864.207;39331 B12864.208;41495 B12864.209;42136 B1286\
    4.210;42393 B12864.211;40576 B12864.212;42898 B12864.213;42993 B12864.214;43052 B12864.215"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13008


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10983 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (14583) 16777216, degreeTerms% "10983 1;1098\
    7 -1;19230 -1;20673 -1;21192 -1;21401 -1;27887 -2;29946 -2;33591 -2;34425 -2;33870 -1;3751\
    4 -1;40416 -1;40587 -1;35007 -1;35475 -1;36169 -1;36418 -1;39337 -2;41495 -2;42139 -2;4239\
    3 -2;40580 -1;42898 -1;42995 -1;43052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10987 B12864.216;19230 B12864.246;20673 B12864.185;21192 B12864.218;21401 B12864.187;27887 B12\
    864.235;29946 B12864.189;33591 B12864.220;34425 B12864.191;27887 B12864.247;29946 B12864.193;3\
    3591 B12864.222;34425 B12864.195;33870 B12864.237;37514 B12864.197;40416 B12864.224;40587 B128\
    64.199;35007 B12864.243;35475 B12864.201;36169 B12864.226;36418 B12864.203;39337 B12864.239;41\
    495 B12864.205;42139 B12864.228;42393 B12864.207;39337 B12864.245;41495 B12864.209;42139 B1286\
    4.230;42393 B12864.211;40580 B12864.241;42898 B12864.213;42995 B12864.232;43052 B12864.215"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10983 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-280239) 67108864, degreeTerms% "10983 1;10986 -\
    1;20944 -1;21190 -1;21192 -1;21401 -1;33122 -2;33588 -2;33591 -2;34425 -2;40343 -1;40414 -1;40\
    416 -1;40587 -1;35895 -1;36167 -1;36169 -1;36418 -1;42060 -2;42136 -2;42139 -2;42393 -2;42938 \
    -1;42993 -1;42995 -1;43052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10986 B12864.216;20944 B12864.217;21190 B12864.186;21192 B12864.218;21401 B12864.187;33122 B12\
    864.219;33588 B12864.190;33591 B12864.220;34425 B12864.191;33122 B12864.221;33588 B12864.194;3\
    3591 B12864.222;34425 B12864.195;40343 B12864.223;40414 B12864.198;40416 B12864.224;40587 B128\
    64.199;35895 B12864.225;36167 B12864.202;36169 B12864.226;36418 B12864.203;42060 B12864.227;42\
    136 B12864.206;42139 B12864.228;42393 B12864.207;42060 B12864.229;42136 B12864.210;42139 B1286\
    4.230;42393 B12864.211;42938 B12864.231;42993 B12864.214;42995 B12864.232;43052 B12864.215"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10983 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (10739) 2097152, degreeTerms% "10983 1;10985 \
    -1;22840 -1;27881 -1;27887 -1;29946 -1;33122 -1;33588 -1;33591 -1;34425 -1;23929 -1;33868 \
    -1;33870 -1;37514 -1;40343 -1;40414 -1;40416 -1;40587 -1;31536 -1;39331 -1;39337 -1;41495 \
    -1;42060 -1;42136 -1;42139 -1;42393 -1;34418 -1;40576 -1;40580 -1;42898 -1;42938 -1;42993 \
    -1;42995 -1;43052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10985 B12864.233;22840 B12864.234;27881 B12864.188;27887 B12864.235;29946 B12864.189;33122 B12\
    864.219;33588 B12864.190;33591 B12864.220;34425 B12864.191;23929 B12864.236;33868 B12864.196;3\
    3870 B12864.237;37514 B12864.197;40343 B12864.223;40414 B12864.198;40416 B12864.224;40587 B128\
    64.199;31536 B12864.250;39331 B12864.204;39337 B12864.239;41495 B12864.205;42060 B12864.227;42\
    136 B12864.206;42139 B12864.228;42393 B12864.207;34418 B12864.240;40576 B12864.212;40580 B1286\
    4.241;42898 B12864.213;42938 B12864.231;42993 B12864.214;42995 B12864.232;43052 B12864.215"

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

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (10739) 2097152, degreeTerms% "10983 1;10985 \
    -1;22840 -1;27881 -1;27887 -1;29946 -1;33122 -1;33588 -1;33591 -1;34425 -1;23929 -1;33868 \
    -1;33870 -1;37514 -1;40343 -1;40414 -1;40416 -1;40587 -1;31536 -1;39331 -1;39337 -1;41495 \
    -1;42060 -1;42136 -1;42139 -1;42393 -1;34418 -1;40576 -1;40580 -1;42898 -1;42938 -1;42993 \
    -1;42995 -1;43052 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10983 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (49897) 67108864, degreeTerms% "10983 1;1098\
    4 -1;30308 -1;35004 -1;35007 -1;35475 -1;35895 -1;36167 -1;36169 -1;36418 -1;31536 -2;3933\
    1 -2;39337 -2;41495 -2;42060 -2;42136 -2;42139 -2;42393 -2;34418 -1;40576 -1;40580 -1;4289\
    8 -1;42938 -1;42993 -1;42995 -1;43052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10984 B12864.216;30308 B12864.242;35004 B12864.200;35007 B12864.243;35475 B12864.201;35895 B12\
    864.225;36167 B12864.202;36169 B12864.226;36418 B12864.203;31536 B12864.250;39331 B12864.204;3\
    9337 B12864.239;41495 B12864.205;42060 B12864.227;42136 B12864.206;42139 B12864.228;42393 B128\
    64.207;31536 B12864.251;39331 B12864.208;39337 B12864.245;41495 B12864.209;42060 B12864.229;42\
    136 B12864.210;42139 B12864.230;42393 B12864.211;34418 B12864.240;40576 B12864.212;40580 B1286\
    4.241;42898 B12864.213;42938 B12864.231;42993 B12864.214;42995 B12864.232;43052 B12864.215"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10989 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-64735) 8388608, degreeTerms% "10989 1;1099\
    4 -1;19231 -1;20674 -1;21193 -1;21402 -1;27884 -1;29947 -1;33592 -1;34426 -1;27888 -1;2994\
    9 -1;33594 -1;34427 -1;33863 -1;37516 -1;40419 -1;40590 -1;35009 -1;35477 -1;36172 -1;3642\
    1 -1;39305 -1;41498 -1;42143 -1;42397 -1;39326 -1;41499 -1;42144 -1;42398 -1;40573 -1;4290\
    1 -1;42996 -1;43053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10994 B12864.183;19231 B12864.184;20674 B12864.185;21193 B12864.186;21402 B12864.187;27884 B12\
    864.188;29947 B12864.189;33592 B12864.190;34426 B12864.191;27888 B12864.192;29949 B12864.193;3\
    3594 B12864.194;34427 B12864.195;33863 B12864.196;37516 B12864.197;40419 B12864.198;40590 B128\
    64.199;35009 B12864.200;35477 B12864.201;36172 B12864.202;36421 B12864.203;39305 B12864.204;41\
    498 B12864.205;42143 B12864.206;42397 B12864.207;39326 B12864.208;41499 B12864.209;42144 B1286\
    4.210;42398 B12864.211;40573 B12864.212;42901 B12864.213;42996 B12864.214;43053 B12864.215"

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

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-64735) 8388608, degreeTerms% "10989 1;1099\
    4 -1;19231 -1;20674 -1;21193 -1;21402 -1;27884 -1;29947 -1;33592 -1;34426 -1;27888 -1;2994\
    9 -1;33594 -1;34427 -1;33863 -1;37516 -1;40419 -1;40590 -1;35009 -1;35477 -1;36172 -1;3642\
    1 -1;39305 -1;41498 -1;42143 -1;42397 -1;39326 -1;41499 -1;42144 -1;42398 -1;40573 -1;4290\
    1 -1;42996 -1;43053 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10989 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-184651) 33554432, degreeTerms% "10989 1;10993 -\
    1;20934 -1;21193 -2;21402 -1;33123 -1;33592 -2;34426 -1;33125 -1;33594 -2;34427 -1;40345 -1;40\
    419 -2;40590 -1;35889 -1;36172 -2;36421 -1;42062 -1;42143 -2;42397 -1;42063 -1;42144 -2;42398 \
    -1;42939 -1;42996 -2;43053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10993 B12864.216;20934 B12864.217;21193 B12864.186;21193 B12864.218;21402 B12864.187;33123 B12\
    864.219;33592 B12864.190;33592 B12864.220;34426 B12864.191;33125 B12864.221;33594 B12864.194;3\
    3594 B12864.222;34427 B12864.195;40345 B12864.223;40419 B12864.198;40419 B12864.224;40590 B128\
    64.199;35889 B12864.225;36172 B12864.202;36172 B12864.226;36421 B12864.203;42062 B12864.227;42\
    143 B12864.206;42143 B12864.228;42397 B12864.207;42063 B12864.229;42144 B12864.210;42144 B1286\
    4.230;42398 B12864.211;42939 B12864.231;42996 B12864.214;42996 B12864.232;43053 B12864.215"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10989 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-658791) 33554432, degreeTerms% "10989 1;10992 -\
    1;22823 -1;27884 -2;29947 -1;33123 -1;33592 -2;34426 -1;23926 -1;33863 -2;37516 -1;40345 -1;40\
    419 -2;40590 -1;31529 -1;39305 -2;41498 -1;42062 -1;42143 -2;42397 -1;34414 -1;40573 -2;42901 \
    -1;42939 -1;42996 -2;43053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10992 B12864.216;22823 B12864.234;27884 B12864.188;27884 B12864.235;29947 B12864.189;33123 B12\
    864.219;33592 B12864.190;33592 B12864.220;34426 B12864.191;23926 B12864.236;33863 B12864.196;3\
    3863 B12864.237;37516 B12864.197;40345 B12864.223;40419 B12864.198;40419 B12864.224;40590 B128\
    64.199;31529 B12864.250;39305 B12864.204;39305 B12864.239;41498 B12864.205;42062 B12864.227;42\
    143 B12864.206;42143 B12864.228;42397 B12864.207;34414 B12864.240;40573 B12864.212;40573 B1286\
    4.241;42901 B12864.213;42939 B12864.231;42996 B12864.214;42996 B12864.232;43053 B12864.215"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10989 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (184381) 67108864, degreeTerms% "10989 1;1099\
    1 -1;22837 -1;27888 -2;29949 -1;33125 -1;33594 -2;34427 -1;23926 -1;33863 -2;37516 -1;4034\
    5 -1;40419 -2;40590 -1;31539 -1;39326 -2;41499 -1;42063 -1;42144 -2;42398 -1;34414 -1;4057\
    3 -2;42901 -1;42939 -1;42996 -2;43053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10991 B12864.216;22837 B12864.249;27888 B12864.192;27888 B12864.247;29949 B12864.193;33125 B12\
    864.221;33594 B12864.194;33594 B12864.222;34427 B12864.195;23926 B12864.236;33863 B12864.196;3\
    3863 B12864.237;37516 B12864.197;40345 B12864.223;40419 B12864.198;40419 B12864.224;40590 B128\
    64.199;31539 B12864.244;39326 B12864.208;39326 B12864.245;41499 B12864.209;42063 B12864.229;42\
    144 B12864.210;42144 B12864.230;42398 B12864.211;34414 B12864.240;40573 B12864.212;40573 B1286\
    4.241;42901 B12864.213;42939 B12864.231;42996 B12864.214;42996 B12864.232;43053 B12864.215"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10989 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-222517) 33554432, degreeTerms% "10989 1;10990 \
    -1;30322 -1;35009 -2;35477 -1;35889 -1;36172 -2;36421 -1;31529 -1;39305 -2;41498 -1;42062 -1;4\
    2143 -2;42397 -1;31539 -1;39326 -2;41499 -1;42063 -1;42144 -2;42398 -1;34414 -1;40573 -2;4290\
    1 -1;42939 -1;42996 -2;43053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10990 B12864.216;30322 B12864.242;35009 B12864.200;35009 B12864.243;35477 B12864.201;35889 B12\
    864.225;36172 B12864.202;36172 B12864.226;36421 B12864.203;31529 B12864.250;39305 B12864.204;3\
    9305 B12864.239;41498 B12864.205;42062 B12864.227;42143 B12864.206;42143 B12864.228;42397 B128\
    64.207;31539 B12864.244;39326 B12864.208;39326 B12864.245;41499 B12864.209;42063 B12864.229;42\
    144 B12864.210;42144 B12864.230;42398 B12864.211;34414 B12864.240;40573 B12864.212;40573 B1286\
    4.241;42901 B12864.213;42939 B12864.231;42996 B12864.214;42996 B12864.232;43053 B12864.215"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10995 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (569917) 67108864, degreeTerms% "10995 1;11001 -\
    1;19232 -1;20675 -1;21195 -1;21403 -1;27868 -1;29950 -1;33596 -1;34429 -1;27889 -1;29961 -1;33\
    617 -1;34441 -1;33831 -1;37517 -1;40428 -1;40600 -1;35024 -1;35487 -1;36189 -1;36439 -1;39267 \
    -1;41512 -1;42157 -1;42412 -1;39309 -1;41522 -1;42168 -1;42423 -1;40550 -1;42902 -1;42997 -1;4\
    3054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11001 B12864.216;19232 B12864.184;20675 B12864.185;21195 B12864.186;21403 B12864.187;27868 B12\
    864.188;29950 B12864.189;33596 B12864.190;34429 B12864.191;27889 B12864.192;29961 B12864.193;3\
    3617 B12864.194;34441 B12864.195;33831 B12864.196;37517 B12864.197;40428 B12864.198;40600 B128\
    64.199;35024 B12864.200;35487 B12864.201;36189 B12864.202;36439 B12864.203;39267 B12864.204;41\
    512 B12864.205;42157 B12864.206;42412 B12864.207;39309 B12864.208;41522 B12864.209;42168 B1286\
    4.210;42423 B12864.211;40550 B12864.212;42902 B12864.213;42997 B12864.214;43054 B12864.215"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10995 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-236335) 67108864, degreeTerms% "10995 1;11\
    000 -1;19250 -1;20675 -1;21216 -1;21403 -1;27913 -1;29950 -1;33634 -1;34429 -1;27928 -1;29\
    961 -1;33641 -1;34441 -1;33843 -1;37517 -1;40445 -1;40600 -1;35036 -1;35487 -1;36203 -1;36\
    439 -1;39279 -1;41512 -1;42187 -1;42412 -1;39317 -1;41522 -1;42195 -1;42423 -1;40559 -1;42\
    902 -1;43009 -1;43054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11000 B12864.216;19250 B12864.246;20675 B12864.185;21216 B12864.218;21403 B12864.187;27913 B12\
    864.235;29950 B12864.189;33634 B12864.220;34429 B12864.191;27928 B12864.247;29961 B12864.193;3\
    3641 B12864.222;34441 B12864.195;33843 B12864.237;37517 B12864.197;40445 B12864.224;40600 B128\
    64.199;35036 B12864.243;35487 B12864.201;36203 B12864.226;36439 B12864.203;39279 B12864.239;41\
    512 B12864.205;42187 B12864.228;42412 B12864.207;39317 B12864.245;41522 B12864.209;42195 B1286\
    4.230;42423 B12864.211;40559 B12864.241;42902 B12864.213;43009 B12864.232;43054 B12864.215"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10995 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1502147) 67108864, degreeTerms% "10995 1;1\
    0999 -1;20945 -1;21195 -1;21216 -1;21403 -1;33127 -1;33596 -1;33634 -1;34429 -1;33137 -1;3\
    3617 -1;33641 -1;34441 -1;40346 -1;40428 -1;40445 -1;40600 -1;35903 -1;36189 -1;36203 -1;3\
    6439 -1;42064 -1;42157 -1;42187 -1;42412 -1;42071 -1;42168 -1;42195 -1;42423 -1;42940 -1;4\
    2997 -1;43009 -1;43054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10999 B12864.216;20945 B12864.217;21195 B12864.186;21216 B12864.218;21403 B12864.187;33127 B12\
    864.219;33596 B12864.190;33634 B12864.220;34429 B12864.191;33137 B12864.221;33617 B12864.194;3\
    3641 B12864.222;34441 B12864.195;40346 B12864.223;40428 B12864.198;40445 B12864.224;40600 B128\
    64.199;35903 B12864.225;36189 B12864.202;36203 B12864.226;36439 B12864.203;42064 B12864.227;42\
    157 B12864.206;42187 B12864.228;42412 B12864.207;42071 B12864.248;42168 B12864.210;42195 B1286\
    4.230;42423 B12864.211;42940 B12864.231;42997 B12864.214;43009 B12864.232;43054 B12864.215"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10995 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (383677) 67108864, degreeTerms% "10995 1;10998 -\
    1;22809 -1;27868 -1;27913 -1;29950 -1;33127 -1;33596 -1;33634 -1;34429 -1;23913 -1;33831 -1;33\
    843 -1;37517 -1;40346 -1;40428 -1;40445 -1;40600 -1;31516 -1;39267 -1;39279 -1;41512 -1;42064 \
    -1;42157 -1;42187 -1;42412 -1;34391 -1;40550 -1;40559 -1;42902 -1;42940 -1;42997 -1;43009 -1;4\
    3054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10998 B12864.216;22809 B12864.234;27868 B12864.188;27913 B12864.235;29950 B12864.189;33127 B12\
    864.219;33596 B12864.190;33634 B12864.220;34429 B12864.191;23913 B12864.236;33831 B12864.196;3\
    3843 B12864.237;37517 B12864.197;40346 B12864.223;40428 B12864.198;40445 B12864.224;40600 B128\
    64.199;31516 B12864.238;39267 B12864.204;39279 B12864.239;41512 B12864.205;42064 B12864.227;42\
    157 B12864.206;42187 B12864.228;42412 B12864.207;34391 B12864.240;40550 B12864.212;40559 B1286\
    4.241;42902 B12864.213;42940 B12864.231;42997 B12864.214;43009 B12864.232;43054 B12864.215"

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

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10995 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (8497) 67108864, degreeTerms% "10995 1;1099\
    7 -1;22830 -1;27889 -1;27928 -1;29961 -1;33137 -1;33617 -1;33641 -1;34441 -1;23913 -1;3383\
    1 -1;33843 -1;37517 -1;40346 -1;40428 -1;40445 -1;40600 -1;31530 -1;39309 -1;39317 -1;4152\
    2 -1;42071 -1;42168 -1;42195 -1;42423 -1;34391 -1;40550 -1;40559 -1;42902 -1;42940 -1;4299\
    7 -1;43009 -1;43054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10997 B12864.216;22830 B12864.249;27889 B12864.192;27928 B12864.247;29961 B12864.193;33137 B12\
    864.221;33617 B12864.194;33641 B12864.222;34441 B12864.195;23913 B12864.236;33831 B12864.196;3\
    3843 B12864.237;37517 B12864.197;40346 B12864.223;40428 B12864.198;40445 B12864.224;40600 B128\
    64.199;31530 B12864.244;39309 B12864.208;39317 B12864.245;41522 B12864.209;42071 B12864.248;42\
    168 B12864.210;42195 B12864.230;42423 B12864.211;34391 B12864.240;40550 B12864.212;40559 B1286\
    4.241;42902 B12864.213;42940 B12864.231;42997 B12864.214;43009 B12864.232;43054 B12864.215"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13024


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10995 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-308549) 16777216, degreeTerms% "10995 1;10996 -\
    1;30313 -1;35024 -1;35036 -1;35487 -1;35903 -1;36189 -1;36203 -1;36439 -1;31516 -1;39267 -1;39\
    279 -1;41512 -1;42064 -1;42157 -1;42187 -1;42412 -1;31530 -1;39309 -1;39317 -1;41522 -1;42071 \
    -1;42168 -1;42195 -1;42423 -1;34391 -1;40550 -1;40559 -1;42902 -1;42940 -1;42997 -1;43009 -1;4\
    3054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10996 B12864.216;30313 B12864.242;35024 B12864.200;35036 B12864.243;35487 B12864.201;35903 B12\
    864.225;36189 B12864.202;36203 B12864.226;36439 B12864.203;31516 B12864.238;39267 B12864.204;3\
    9279 B12864.239;41512 B12864.205;42064 B12864.227;42157 B12864.206;42187 B12864.228;42412 B128\
    64.207;31530 B12864.244;39309 B12864.208;39317 B12864.245;41522 B12864.209;42071 B12864.248;42\
    168 B12864.210;42195 B12864.230;42423 B12864.211;34391 B12864.240;40550 B12864.212;40559 B1286\
    4.241;42902 B12864.213;42940 B12864.231;42997 B12864.214;43009 B12864.232;43054 B12864.215"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11002 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (43075) 67108864, degreeTerms% "11002 1;1100\
    7 -1;19233 -1;20676 -1;21196 -1;21404 -1;27870 -2;29951 -2;33598 -2;34431 -2;33835 -1;3751\
    8 -1;40429 -1;40601 -1;35025 -1;35488 -1;36190 -1;36440 -1;39271 -2;41513 -2;42158 -2;4241\
    3 -2;40553 -1;42903 -1;42998 -1;43055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11007 B12864.216;19233 B12864.184;20676 B12864.185;21196 B12864.186;21404 B12864.187;27870 B12\
    864.188;29951 B12864.189;33598 B12864.190;34431 B12864.191;27870 B12864.192;29951 B12864.193;3\
    3598 B12864.194;34431 B12864.195;33835 B12864.196;37518 B12864.197;40429 B12864.198;40601 B128\
    64.199;35025 B12864.200;35488 B12864.201;36190 B12864.202;36440 B12864.203;39271 B12864.204;41\
    513 B12864.205;42158 B12864.206;42413 B12864.207;39271 B12864.208;41513 B12864.209;42158 B1286\
    4.210;42413 B12864.211;40553 B12864.212;42903 B12864.213;42998 B12864.214;43055 B12864.215"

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

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11002 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-308905) 33554432, degreeTerms% "11002 1;11006 -\
    1;19251 -1;20676 -1;21217 -1;21404 -1;27916 -2;29951 -2;33635 -2;34431 -2;33846 -1;37518 -1;40\
    446 -1;40601 -1;35037 -1;35488 -1;36204 -1;36440 -1;39283 -2;41513 -2;42188 -2;42413 -2;40562 \
    -1;42903 -1;43010 -1;43055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11006 B12864.216;19251 B12864.246;20676 B12864.185;21217 B12864.218;21404 B12864.187;27916 B12\
    864.235;29951 B12864.189;33635 B12864.220;34431 B12864.191;27916 B12864.247;29951 B12864.193;3\
    3635 B12864.222;34431 B12864.195;33846 B12864.237;37518 B12864.197;40446 B12864.224;40601 B128\
    64.199;35037 B12864.243;35488 B12864.201;36204 B12864.226;36440 B12864.203;39283 B12864.239;41\
    513 B12864.205;42188 B12864.228;42413 B12864.207;39283 B12864.245;41513 B12864.209;42188 B1286\
    4.230;42413 B12864.211;40562 B12864.241;42903 B12864.213;43010 B12864.232;43055 B12864.215"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11002 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1067997) 67108864, degreeTerms% "11002 1;11005 \
    -1;20946 -1;21196 -1;21217 -1;21404 -1;33128 -2;33598 -2;33635 -2;34431 -2;40347 -1;40429 -1;4\
    0446 -1;40601 -1;35904 -1;36190 -1;36204 -1;36440 -1;42065 -2;42158 -2;42188 -2;42413 -2;4294\
    1 -1;42998 -1;43010 -1;43055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11005 B12864.216;20946 B12864.217;21196 B12864.186;21217 B12864.218;21404 B12864.187;33128 B12\
    864.219;33598 B12864.190;33635 B12864.220;34431 B12864.191;33128 B12864.221;33598 B12864.194;3\
    3635 B12864.222;34431 B12864.195;40347 B12864.223;40429 B12864.198;40446 B12864.224;40601 B128\
    64.199;35904 B12864.225;36190 B12864.202;36204 B12864.226;36440 B12864.203;42065 B12864.252;42\
    158 B12864.206;42188 B12864.228;42413 B12864.207;42065 B12864.248;42158 B12864.210;42188 B1286\
    4.230;42413 B12864.211;42941 B12864.231;42998 B12864.214;43010 B12864.232;43055 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11002 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-154005) 67108864, degreeTerms% "11002 1;11004 -\
    1;22813 -1;27870 -1;27916 -1;29951 -1;33128 -1;33598 -1;33635 -1;34431 -1;23916 -1;33835 -1;33\
    846 -1;37518 -1;40347 -1;40429 -1;40446 -1;40601 -1;31519 -1;39271 -1;39283 -1;41513 -1;42065 \
    -1;42158 -1;42188 -1;42413 -1;34395 -1;40553 -1;40562 -1;42903 -1;42941 -1;42998 -1;43010 -1;4\
    3055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11004 B12864.233;22813 B12864.234;27870 B12864.188;27916 B12864.235;29951 B12864.189;33128 B12\
    864.219;33598 B12864.190;33635 B12864.220;34431 B12864.191;23916 B12864.236;33835 B12864.196;3\
    3846 B12864.237;37518 B12864.197;40347 B12864.223;40429 B12864.198;40446 B12864.224;40601 B128\
    64.199;31519 B12864.238;39271 B12864.204;39283 B12864.239;41513 B12864.205;42065 B12864.252;42\
    158 B12864.206;42188 B12864.228;42413 B12864.207;34395 B12864.240;40553 B12864.212;40562 B1286\
    4.241;42903 B12864.213;42941 B12864.231;42998 B12864.214;43010 B12864.232;43055 B12864.215"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-154005) 67108864, degreeTerms% "11002 1;11004 -\
    1;22813 -1;27870 -1;27916 -1;29951 -1;33128 -1;33598 -1;33635 -1;34431 -1;23916 -1;33835 -1;33\
    846 -1;37518 -1;40347 -1;40429 -1;40446 -1;40601 -1;31519 -1;39271 -1;39283 -1;41513 -1;42065 \
    -1;42158 -1;42188 -1;42413 -1;34395 -1;40553 -1;40562 -1;42903 -1;42941 -1;42998 -1;43010 -1;4\
    3055 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11002 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-757601) 67108864, degreeTerms% "11002 1;11003 -\
    1;30316 -1;35025 -1;35037 -1;35488 -1;35904 -1;36190 -1;36204 -1;36440 -1;31519 -2;39271 -2;39\
    283 -2;41513 -2;42065 -2;42158 -2;42188 -2;42413 -2;34395 -1;40553 -1;40562 -1;42903 -1;42941 \
    -1;42998 -1;43010 -1;43055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11003 B12864.216;30316 B12864.242;35025 B12864.200;35037 B12864.243;35488 B12864.201;35904 B12\
    864.225;36190 B12864.202;36204 B12864.226;36440 B12864.203;31519 B12864.238;39271 B12864.204;3\
    9283 B12864.239;41513 B12864.205;42065 B12864.252;42158 B12864.206;42188 B12864.228;42413 B128\
    64.207;31519 B12864.244;39271 B12864.208;39283 B12864.245;41513 B12864.209;42065 B12864.248;42\
    158 B12864.210;42188 B12864.230;42413 B12864.211;34395 B12864.240;40553 B12864.212;40562 B1286\
    4.241;42903 B12864.213;42941 B12864.231;42998 B12864.214;43010 B12864.232;43055 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11008 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-491087) 67108864, degreeTerms% "11008 1;11014 -\
    1;19234 -1;20677 -1;21198 -1;21405 -1;27871 -1;29953 -1;33599 -1;34432 -1;27890 -1;29963 -1;33\
    618 -1;34442 -1;33840 -1;37520 -1;40430 -1;40602 -1;35013 -1;35481 -1;36183 -1;36433 -1;39274 \
    -1;41514 -1;42159 -1;42414 -1;39312 -1;41523 -1;42169 -1;42424 -1;40556 -1;42904 -1;42999 -1;4\
    3056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11014 B12864.216;19234 B12864.184;20677 B12864.185;21198 B12864.186;21405 B12864.187;27871 B12\
    864.188;29953 B12864.189;33599 B12864.190;34432 B12864.191;27890 B12864.192;29963 B12864.193;3\
    3618 B12864.194;34442 B12864.195;33840 B12864.196;37520 B12864.197;40430 B12864.198;40602 B128\
    64.199;35013 B12864.200;35481 B12864.201;36183 B12864.202;36433 B12864.203;39274 B12864.204;41\
    514 B12864.205;42159 B12864.206;42414 B12864.207;39312 B12864.208;41523 B12864.209;42169 B1286\
    4.210;42424 B12864.211;40556 B12864.212;42904 B12864.213;42999 B12864.214;43056 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11008 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-243545) 33554432, degreeTerms% "11008 1;11013 -\
    1;19252 -1;20677 -1;21218 -1;21405 -1;27917 -1;29953 -1;33636 -1;34432 -1;27929 -1;29963 -1;33\
    642 -1;34442 -1;33852 -1;37520 -1;40447 -1;40602 -1;35033 -1;35481 -1;36199 -1;36433 -1;39288 \
    -1;41514 -1;42189 -1;42414 -1;39322 -1;41523 -1;42196 -1;42424 -1;40568 -1;42904 -1;43011 -1;4\
    3056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11013 B12864.216;19252 B12864.246;20677 B12864.185;21218 B12864.218;21405 B12864.187;27917 B12\
    864.235;29953 B12864.189;33636 B12864.220;34432 B12864.191;27929 B12864.247;29963 B12864.193;3\
    3642 B12864.222;34442 B12864.195;33852 B12864.237;37520 B12864.197;40447 B12864.224;40602 B128\
    64.199;35033 B12864.243;35481 B12864.201;36199 B12864.226;36433 B12864.203;39288 B12864.239;41\
    514 B12864.205;42189 B12864.228;42414 B12864.207;39322 B12864.245;41523 B12864.209;42196 B1286\
    4.230;42424 B12864.211;40568 B12864.241;42904 B12864.213;43011 B12864.232;43056 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11008 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1627973) 33554432, degreeTerms% "11008 1;11\
    012 -1;20947 -1;21198 -1;21218 -1;21405 -1;33129 -1;33599 -1;33636 -1;34432 -1;33138 -1;33\
    618 -1;33642 -1;34442 -1;40348 -1;40430 -1;40447 -1;40602 -1;35899 -1;36183 -1;36199 -1;36\
    433 -1;42065 -1;42159 -1;42189 -1;42414 -1;42072 -1;42169 -1;42196 -1;42424 -1;42942 -1;42\
    999 -1;43011 -1;43056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11012 B12864.216;20947 B12864.217;21198 B12864.186;21218 B12864.218;21405 B12864.187;33129 B12\
    864.219;33599 B12864.190;33636 B12864.220;34432 B12864.191;33138 B12864.221;33618 B12864.194;3\
    3642 B12864.222;34442 B12864.195;40348 B12864.223;40430 B12864.198;40447 B12864.224;40602 B128\
    64.199;35899 B12864.225;36183 B12864.202;36199 B12864.226;36433 B12864.203;42065 B12864.227;42\
    159 B12864.206;42189 B12864.228;42414 B12864.207;42072 B12864.229;42169 B12864.210;42196 B1286\
    4.230;42424 B12864.211;42942 B12864.231;42999 B12864.214;43011 B12864.232;43056 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11008 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-177999) 33554432, degreeTerms% "11008 1;11\
    011 -1;22817 -1;27871 -1;27917 -1;29953 -1;33129 -1;33599 -1;33636 -1;34432 -1;23920 -1;33\
    840 -1;33852 -1;37520 -1;40348 -1;40430 -1;40447 -1;40602 -1;31519 -1;39274 -1;39288 -1;41\
    514 -1;42065 -1;42159 -1;42189 -1;42414 -1;34399 -1;40556 -1;40568 -1;42904 -1;42942 -1;42\
    999 -1;43011 -1;43056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11011 B12864.216;22817 B12864.234;27871 B12864.188;27917 B12864.235;29953 B12864.189;33129 B12\
    864.219;33599 B12864.190;33636 B12864.220;34432 B12864.191;23920 B12864.236;33840 B12864.196;3\
    3852 B12864.237;37520 B12864.197;40348 B12864.223;40430 B12864.198;40447 B12864.224;40602 B128\
    64.199;31519 B12864.250;39274 B12864.204;39288 B12864.239;41514 B12864.205;42065 B12864.227;42\
    159 B12864.206;42189 B12864.228;42414 B12864.207;34399 B12864.240;40556 B12864.212;40568 B1286\
    4.241;42904 B12864.213;42942 B12864.231;42999 B12864.214;43011 B12864.232;43056 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11008 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-882061) 67108864, degreeTerms% "11008 1;11\
    010 -1;22834 -1;27890 -1;27929 -1;29963 -1;33138 -1;33618 -1;33642 -1;34442 -1;23920 -1;33\
    840 -1;33852 -1;37520 -1;40348 -1;40430 -1;40447 -1;40602 -1;31533 -1;39312 -1;39322 -1;41\
    523 -1;42072 -1;42169 -1;42196 -1;42424 -1;34399 -1;40556 -1;40568 -1;42904 -1;42942 -1;42\
    999 -1;43011 -1;43056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11010 B12864.216;22834 B12864.249;27890 B12864.192;27929 B12864.247;29963 B12864.193;33138 B12\
    864.221;33618 B12864.194;33642 B12864.222;34442 B12864.195;23920 B12864.236;33840 B12864.196;3\
    3852 B12864.237;37520 B12864.197;40348 B12864.223;40430 B12864.198;40447 B12864.224;40602 B128\
    64.199;31533 B12864.244;39312 B12864.208;39322 B12864.245;41523 B12864.209;42072 B12864.229;42\
    169 B12864.210;42196 B12864.230;42424 B12864.211;34399 B12864.240;40556 B12864.212;40568 B1286\
    4.241;42904 B12864.213;42942 B12864.231;42999 B12864.214;43011 B12864.232;43056 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11008 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-500449) 16777216, degreeTerms% "11008 1;11\
    009 -1;30305 -1;35013 -1;35033 -1;35481 -1;35899 -1;36183 -1;36199 -1;36433 -1;31519 -1;39\
    274 -1;39288 -1;41514 -1;42065 -1;42159 -1;42189 -1;42414 -1;31533 -1;39312 -1;39322 -1;41\
    523 -1;42072 -1;42169 -1;42196 -1;42424 -1;34399 -1;40556 -1;40568 -1;42904 -1;42942 -1;42\
    999 -1;43011 -1;43056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11009 B12864.216;30305 B12864.242;35013 B12864.200;35033 B12864.243;35481 B12864.201;35899 B12\
    864.225;36183 B12864.202;36199 B12864.226;36433 B12864.203;31519 B12864.250;39274 B12864.204;3\
    9288 B12864.239;41514 B12864.205;42065 B12864.227;42159 B12864.206;42189 B12864.228;42414 B128\
    64.207;31533 B12864.244;39312 B12864.208;39322 B12864.245;41523 B12864.209;42072 B12864.229;42\
    169 B12864.210;42196 B12864.230;42424 B12864.211;34399 B12864.240;40556 B12864.212;40568 B1286\
    4.241;42904 B12864.213;42942 B12864.231;42999 B12864.214;43011 B12864.232;43056 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11015 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5000813) 67108864, degreeTerms% "11015 1;1\
    1020 -1;19236 -1;20678 -1;21199 -1;21406 -1;27873 -1;29954 -1;33600 -1;34433 -1;27895 -1;2\
    9964 -1;33620 -1;34443 -1;33832 -1;37521 -1;40431 -1;40603 -1;35027 -1;35489 -1;36192 -1;3\
    6441 -1;39268 -1;41515 -1;42160 -1;42415 -1;39310 -1;41524 -1;42171 -1;42425 -1;40551 -1;4\
    2905 -1;43000 -1;43057 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11020 B12864.183;19236 B12864.184;20678 B12864.185;21199 B12864.186;21406 B12864.187;27873 B12\
    864.188;29954 B12864.189;33600 B12864.190;34433 B12864.191;27895 B12864.192;29964 B12864.193;3\
    3620 B12864.194;34443 B12864.195;33832 B12864.196;37521 B12864.197;40431 B12864.198;40603 B128\
    64.199;35027 B12864.200;35489 B12864.201;36192 B12864.202;36441 B12864.203;39268 B12864.204;41\
    515 B12864.205;42160 B12864.206;42415 B12864.207;39310 B12864.208;41524 B12864.209;42171 B1286\
    4.210;42425 B12864.211;40551 B12864.212;42905 B12864.213;43000 B12864.214;43057 B12864.215"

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
noncomputable def row14 : WeightedRow := ⟨mkRat (-5000813) 67108864, degreeTerms% "11015 1;1\
    1020 -1;19236 -1;20678 -1;21199 -1;21406 -1;27873 -1;29954 -1;33600 -1;34433 -1;27895 -1;2\
    9964 -1;33620 -1;34443 -1;33832 -1;37521 -1;40431 -1;40603 -1;35027 -1;35489 -1;36192 -1;3\
    6441 -1;39268 -1;41515 -1;42160 -1;42415 -1;39310 -1;41524 -1;42171 -1;42425 -1;40551 -1;4\
    2905 -1;43000 -1;43057 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11015 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-445183) 67108864, degreeTerms% "11015 1;11019 \
    -1;20948 -1;21199 -2;21406 -1;33130 -1;33600 -2;34433 -1;33139 -1;33620 -2;34443 -1;40349 -1;4\
    0431 -2;40603 -1;35905 -1;36192 -2;36441 -1;42066 -1;42160 -2;42415 -1;42073 -1;42171 -2;4242\
    5 -1;42943 -1;43000 -2;43057 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11019 B12864.216;20948 B12864.217;21199 B12864.186;21199 B12864.218;21406 B12864.187;33130 B12\
    864.219;33600 B12864.190;33600 B12864.220;34433 B12864.191;33139 B12864.221;33620 B12864.194;3\
    3620 B12864.222;34443 B12864.195;40349 B12864.223;40431 B12864.198;40431 B12864.224;40603 B128\
    64.199;35905 B12864.225;36192 B12864.202;36192 B12864.226;36441 B12864.203;42066 B12864.227;42\
    160 B12864.206;42160 B12864.228;42415 B12864.207;42073 B12864.248;42171 B12864.210;42171 B1286\
    4.230;42425 B12864.211;42943 B12864.231;43000 B12864.214;43000 B12864.232;43057 B12864.215"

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

end EN.Certificate.ReplayDegreeRows.Rows13024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13040


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11015 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (434095) 67108864, degreeTerms% "11015 1;1101\
    8 -1;22810 -1;27873 -2;29954 -1;33130 -1;33600 -2;34433 -1;23914 -1;33832 -2;37521 -1;4034\
    9 -1;40431 -2;40603 -1;31517 -1;39268 -2;41515 -1;42066 -1;42160 -2;42415 -1;34392 -1;4055\
    1 -2;42905 -1;42943 -1;43000 -2;43057 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11018 B12864.216;22810 B12864.234;27873 B12864.188;27873 B12864.235;29954 B12864.189;33130 B12\
    864.219;33600 B12864.190;33600 B12864.220;34433 B12864.191;23914 B12864.236;33832 B12864.196;3\
    3832 B12864.237;37521 B12864.197;40349 B12864.223;40431 B12864.198;40431 B12864.224;40603 B128\
    64.199;31517 B12864.238;39268 B12864.204;39268 B12864.239;41515 B12864.205;42066 B12864.227;42\
    160 B12864.206;42160 B12864.228;42415 B12864.207;34392 B12864.240;40551 B12864.212;40551 B1286\
    4.241;42905 B12864.213;42943 B12864.231;43000 B12864.214;43000 B12864.232;43057 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11015 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1328193) 67108864, degreeTerms% "11015 1;11017 \
    -1;22831 -1;27895 -2;29964 -1;33139 -1;33620 -2;34443 -1;23914 -1;33832 -2;37521 -1;40349 -1;4\
    0431 -2;40603 -1;31531 -1;39310 -2;41524 -1;42073 -1;42171 -2;42425 -1;34392 -1;40551 -2;4290\
    5 -1;42943 -1;43000 -2;43057 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11017 B12864.216;22831 B12864.249;27895 B12864.192;27895 B12864.247;29964 B12864.193;33139 B12\
    864.221;33620 B12864.194;33620 B12864.222;34443 B12864.195;23914 B12864.236;33832 B12864.196;3\
    3832 B12864.237;37521 B12864.197;40349 B12864.223;40431 B12864.198;40431 B12864.224;40603 B128\
    64.199;31531 B12864.244;39310 B12864.208;39310 B12864.245;41524 B12864.209;42073 B12864.248;42\
    171 B12864.210;42171 B12864.230;42425 B12864.211;34392 B12864.240;40551 B12864.212;40551 B1286\
    4.241;42905 B12864.213;42943 B12864.231;43000 B12864.214;43000 B12864.232;43057 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11015 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-919875) 16777216, degreeTerms% "11015 1;11016 -\
    1;30314 -1;35027 -2;35489 -1;35905 -1;36192 -2;36441 -1;31517 -1;39268 -2;41515 -1;42066 -1;42\
    160 -2;42415 -1;31531 -1;39310 -2;41524 -1;42073 -1;42171 -2;42425 -1;34392 -1;40551 -2;42905 \
    -1;42943 -1;43000 -2;43057 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11016 B12864.216;30314 B12864.242;35027 B12864.200;35027 B12864.243;35489 B12864.201;35905 B12\
    864.225;36192 B12864.202;36192 B12864.226;36441 B12864.203;31517 B12864.238;39268 B12864.204;3\
    9268 B12864.239;41515 B12864.205;42066 B12864.227;42160 B12864.206;42160 B12864.228;42415 B128\
    64.207;31531 B12864.244;39310 B12864.208;39310 B12864.245;41524 B12864.209;42073 B12864.248;42\
    171 B12864.210;42171 B12864.230;42425 B12864.211;34392 B12864.240;40551 B12864.212;40551 B1286\
    4.241;42905 B12864.213;42943 B12864.231;43000 B12864.214;43000 B12864.232;43057 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11021 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4498829) 67108864, degreeTerms% "11021 1;11025 \
    -1;19237 -1;20679 -1;21200 -1;21407 -1;27876 -1;29955 -2;33601 -1;34435 -2;27892 -1;33619 -1;3\
    3836 -1;37522 -1;40432 -1;40604 -1;35028 -1;35490 -1;36193 -1;36442 -1;39272 -1;41516 -2;4216\
    1 -1;42416 -2;39282 -1;42170 -1;40554 -1;42906 -1;43001 -1;43058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11025 B12864.253;19237 B12864.184;20679 B12864.185;21200 B12864.186;21407 B12864.187;27876 B12\
    864.188;29955 B12864.189;33601 B12864.190;34435 B12864.191;27892 B12864.192;29955 B12864.254;3\
    3619 B12864.194;34435 B12864.255;33836 B12864.196;37522 B12864.197;40432 B12864.198;40604 B128\
    64.199;35028 B12864.200;35490 B12864.201;36193 B12864.202;36442 B12864.203;39272 B12864.204;41\
    516 B12864.205;42161 B12864.206;42416 B12864.207;39282 B12864.208;41516 B12864.256;42170 B1286\
    4.210;42416 B12864.257;40554 B12864.212;42906 B12864.213;43001 B12864.214;43058 B12864.215"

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

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11021 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4498829) 67108864, degreeTerms% "11021 1;11025 \
    -1;19237 -1;20679 -1;21200 -1;21407 -1;27892 -1;29955 -2;33619 -1;34435 -2;27876 -1;33601 -1;3\
    3836 -1;37522 -1;40432 -1;40604 -1;35028 -1;35490 -1;36193 -1;36442 -1;39282 -1;41516 -2;4217\
    0 -1;42416 -2;39272 -1;42161 -1;40554 -1;42906 -1;43001 -1;43058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11025 B12864.253;19237 B12864.184;20679 B12864.185;21200 B12864.186;21407 B12864.187;27876 B12\
    864.188;29955 B12864.189;33601 B12864.190;34435 B12864.191;27892 B12864.192;29955 B12864.254;3\
    3619 B12864.194;34435 B12864.255;33836 B12864.196;37522 B12864.197;40432 B12864.198;40604 B128\
    64.199;35028 B12864.200;35490 B12864.201;36193 B12864.202;36442 B12864.203;39272 B12864.204;41\
    516 B12864.205;42161 B12864.206;42416 B12864.207;39282 B12864.208;41516 B12864.256;42170 B1286\
    4.210;42416 B12864.257;40554 B12864.212;42906 B12864.213;43001 B12864.214;43058 B12864.215"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11021 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-561433) 33554432, degreeTerms% "11021 1;11024 -\
    1;20949 -1;21200 -2;21407 -1;33131 -2;33601 -2;33619 -2;34435 -2;40350 -1;40432 -2;40604 -1;35\
    906 -1;36193 -2;36442 -1;42067 -2;42161 -2;42170 -2;42416 -2;42944 -1;43001 -2;43058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11024 B12864.216;20949 B12864.217;21200 B12864.186;21200 B12864.258;21407 B12864.187;33131 B12\
    864.219;33601 B12864.190;33619 B12864.220;34435 B12864.191;33131 B12864.259;33619 B12864.194;3\
    3601 B12864.222;34435 B12864.255;40350 B12864.223;40432 B12864.198;40432 B12864.260;40604 B128\
    64.199;35906 B12864.225;36193 B12864.202;36193 B12864.261;36442 B12864.203;42067 B12864.252;42\
    161 B12864.206;42170 B12864.228;42416 B12864.207;42067 B12864.262;42170 B12864.210;42161 B1286\
    4.230;42416 B12864.257;42944 B12864.231;43001 B12864.214;43001 B12864.263;43058 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11021 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1552341) 67108864, degreeTerms% "11021 1;11023 \
    -1;22814 -1;27876 -1;27892 -1;29955 -1;33131 -1;33601 -1;33619 -1;34435 -1;23917 -1;33836 -2;3\
    7522 -1;40350 -1;40432 -2;40604 -1;31520 -1;39272 -1;39282 -1;41516 -1;42067 -1;42161 -1;4217\
    0 -1;42416 -1;34396 -1;40554 -2;42906 -1;42944 -1;43001 -2;43058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11023 B12864.253;22814 B12864.234;27876 B12864.188;27892 B12864.235;29955 B12864.189;33131 B12\
    864.219;33601 B12864.190;33619 B12864.220;34435 B12864.191;23917 B12864.236;33836 B12864.196;3\
    3836 B12864.264;37522 B12864.197;40350 B12864.223;40432 B12864.198;40432 B12864.260;40604 B128\
    64.199;31520 B12864.238;39272 B12864.204;39282 B12864.239;41516 B12864.205;42067 B12864.252;42\
    161 B12864.206;42170 B12864.228;42416 B12864.207;34396 B12864.240;40554 B12864.212;40554 B1286\
    4.265;42906 B12864.213;42944 B12864.231;43001 B12864.214;43001 B12864.263;43058 B12864.215"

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

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11021 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1552341) 67108864, degreeTerms% "11021 1;11023 \
    -1;22814 -1;27892 -1;27876 -1;29955 -1;33131 -1;33619 -1;33601 -1;34435 -1;23917 -1;33836 -2;3\
    7522 -1;40350 -1;40432 -2;40604 -1;31520 -1;39282 -1;39272 -1;41516 -1;42067 -1;42170 -1;4216\
    1 -1;42416 -1;34396 -1;40554 -2;42906 -1;42944 -1;43001 -2;43058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11023 B12864.253;22814 B12864.234;27876 B12864.188;27892 B12864.235;29955 B12864.189;33131 B12\
    864.219;33601 B12864.190;33619 B12864.220;34435 B12864.191;23917 B12864.236;33836 B12864.196;3\
    3836 B12864.264;37522 B12864.197;40350 B12864.223;40432 B12864.198;40432 B12864.260;40604 B128\
    64.199;31520 B12864.238;39272 B12864.204;39282 B12864.239;41516 B12864.205;42067 B12864.252;42\
    161 B12864.206;42170 B12864.228;42416 B12864.207;34396 B12864.240;40554 B12864.212;40554 B1286\
    4.265;42906 B12864.213;42944 B12864.231;43001 B12864.214;43001 B12864.263;43058 B12864.215"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11021 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1307623) 16777216, degreeTerms% "11021 1;11022 \
    -1;30317 -1;35028 -2;35490 -1;35906 -1;36193 -2;36442 -1;31520 -2;39272 -2;39282 -2;41516 -2;4\
    2067 -2;42161 -2;42170 -2;42416 -2;34396 -1;40554 -2;42906 -1;42944 -1;43001 -2;43058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11022 B12864.216;30317 B12864.242;35028 B12864.200;35028 B12864.266;35490 B12864.201;35906 B12\
    864.225;36193 B12864.202;36193 B12864.261;36442 B12864.203;31520 B12864.238;39272 B12864.204;3\
    9282 B12864.239;41516 B12864.205;42067 B12864.252;42161 B12864.206;42170 B12864.228;42416 B128\
    64.207;31520 B12864.267;39282 B12864.208;39272 B12864.245;41516 B12864.256;42067 B12864.262;42\
    170 B12864.210;42161 B12864.230;42416 B12864.257;34396 B12864.240;40554 B12864.212;40554 B1286\
    4.265;42906 B12864.213;42944 B12864.231;43001 B12864.214;43001 B12864.263;43058 B12864.215"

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
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11026 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5903521) 33554432, degreeTerms% "11026 1;11\
    032 -1;19238 -1;20680 -1;21201 -1;21408 -1;27877 -1;29957 -1;33602 -1;34436 -1;27896 -1;29\
    966 -1;33621 -1;34444 -1;33842 -1;37524 -1;40433 -1;40605 -1;35026 -1;35484 -1;36191 -1;36\
    435 -1;39277 -1;41517 -1;42162 -1;42417 -1;39315 -1;41525 -1;42172 -1;42426 -1;40558 -1;42\
    907 -1;43002 -1;43059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11032 B12864.216;19238 B12864.184;20680 B12864.185;21201 B12864.186;21408 B12864.187;27877 B12\
    864.188;29957 B12864.189;33602 B12864.190;34436 B12864.191;27896 B12864.192;29966 B12864.193;3\
    3621 B12864.194;34444 B12864.195;33842 B12864.196;37524 B12864.197;40433 B12864.198;40605 B128\
    64.199;35026 B12864.200;35484 B12864.268;36191 B12864.202;36435 B12864.269;39277 B12864.204;41\
    517 B12864.205;42162 B12864.206;42417 B12864.207;39315 B12864.208;41525 B12864.209;42172 B1286\
    4.210;42426 B12864.211;40558 B12864.212;42907 B12864.213;43002 B12864.214;43059 B12864.215"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11026 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-965323) 33554432, degreeTerms% "11026 1;11\
    031 -1;19243 -1;20680 -1;21212 -1;21408 -1;27900 -1;29957 -1;33627 -1;34436 -1;27903 -1;29\
    966 -1;33628 -1;34444 -1;33850 -1;37524 -1;40440 -1;40605 -1;35015 -1;35484 -1;36185 -1;36\
    435 -1;39285 -1;41517 -1;42179 -1;42417 -1;39319 -1;41525 -1;42180 -1;42426 -1;40565 -1;42\
    907 -1;43006 -1;43059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11031 B12864.216;19243 B12864.246;20680 B12864.185;21212 B12864.218;21408 B12864.187;27900 B12\
    864.235;29957 B12864.189;33627 B12864.220;34436 B12864.191;27903 B12864.247;29966 B12864.193;3\
    3628 B12864.222;34444 B12864.195;33850 B12864.237;37524 B12864.197;40440 B12864.224;40605 B128\
    64.199;35015 B12864.243;35484 B12864.268;36185 B12864.226;36435 B12864.269;39285 B12864.239;41\
    517 B12864.205;42179 B12864.228;42417 B12864.207;39319 B12864.245;41525 B12864.209;42180 B1286\
    4.230;42426 B12864.211;40565 B12864.241;42907 B12864.213;43006 B12864.232;43059 B12864.215"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11026 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1141779) 67108864, degreeTerms% "11026 1;1\
    1030 -1;20950 -1;21201 -1;21212 -1;21408 -1;33132 -1;33602 -1;33627 -1;34436 -1;33140 -1;3\
    3621 -1;33628 -1;34444 -1;40351 -1;40433 -1;40440 -1;40605 -1;35901 -1;36191 -1;36185 -1;3\
    6435 -1;42067 -1;42162 -1;42179 -1;42417 -1;42074 -1;42172 -1;42180 -1;42426 -1;42945 -1;4\
    3002 -1;43006 -1;43059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11030 B12864.216;20950 B12864.217;21201 B12864.186;21212 B12864.218;21408 B12864.187;33132 B12\
    864.219;33602 B12864.190;33627 B12864.220;34436 B12864.191;33140 B12864.221;33621 B12864.194;3\
    3628 B12864.222;34444 B12864.195;40351 B12864.223;40433 B12864.198;40440 B12864.224;40605 B128\
    64.199;35901 B12864.270;36191 B12864.202;36185 B12864.226;36435 B12864.269;42067 B12864.227;42\
    162 B12864.206;42179 B12864.228;42417 B12864.207;42074 B12864.248;42172 B12864.210;42180 B1286\
    4.230;42426 B12864.211;42945 B12864.231;43002 B12864.214;43006 B12864.232;43059 B12864.215"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11026 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-307917) 33554432, degreeTerms% "11026 1;11\
    029 -1;22818 -1;27877 -1;27900 -1;29957 -1;33132 -1;33602 -1;33627 -1;34436 -1;23921 -1;33\
    842 -1;33850 -1;37524 -1;40351 -1;40433 -1;40440 -1;40605 -1;31520 -1;39277 -1;39285 -1;41\
    517 -1;42067 -1;42162 -1;42179 -1;42417 -1;34400 -1;40558 -1;40565 -1;42907 -1;42945 -1;43\
    002 -1;43006 -1;43059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11029 B12864.216;22818 B12864.234;27877 B12864.188;27900 B12864.235;29957 B12864.189;33132 B12\
    864.219;33602 B12864.190;33627 B12864.220;34436 B12864.191;23921 B12864.236;33842 B12864.196;3\
    3850 B12864.237;37524 B12864.197;40351 B12864.223;40433 B12864.198;40440 B12864.224;40605 B128\
    64.199;31520 B12864.250;39277 B12864.204;39285 B12864.239;41517 B12864.205;42067 B12864.227;42\
    162 B12864.206;42179 B12864.228;42417 B12864.207;34400 B12864.240;40558 B12864.212;40565 B1286\
    4.241;42907 B12864.213;42945 B12864.231;43002 B12864.214;43006 B12864.232;43059 B12864.215"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11026 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-17505) 1048576, degreeTerms% "11026 1;1102\
    8 -1;22835 -1;27896 -1;27903 -1;29966 -1;33140 -1;33621 -1;33628 -1;34444 -1;23921 -1;3384\
    2 -1;33850 -1;37524 -1;40351 -1;40433 -1;40440 -1;40605 -1;31534 -1;39315 -1;39319 -1;4152\
    5 -1;42074 -1;42172 -1;42180 -1;42426 -1;34400 -1;40558 -1;40565 -1;42907 -1;42945 -1;4300\
    2 -1;43006 -1;43059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11028 B12864.216;22835 B12864.249;27896 B12864.192;27903 B12864.247;29966 B12864.193;33140 B12\
    864.221;33621 B12864.194;33628 B12864.222;34444 B12864.195;23921 B12864.236;33842 B12864.196;3\
    3850 B12864.237;37524 B12864.197;40351 B12864.223;40433 B12864.198;40440 B12864.224;40605 B128\
    64.199;31534 B12864.244;39315 B12864.208;39319 B12864.245;41525 B12864.209;42074 B12864.248;42\
    172 B12864.210;42180 B12864.230;42426 B12864.211;34400 B12864.240;40558 B12864.212;40565 B1286\
    4.241;42907 B12864.213;42945 B12864.231;43002 B12864.214;43006 B12864.232;43059 B12864.215"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11026 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-526575) 4194304, degreeTerms% "11026 1;11027 -\
    1;30306 -1;35026 -1;35015 -1;35484 -1;35901 -1;36191 -1;36185 -1;36435 -1;31520 -1;39277 -1;39\
    285 -1;41517 -1;42067 -1;42162 -1;42179 -1;42417 -1;31534 -1;39315 -1;39319 -1;41525 -1;42074 \
    -1;42172 -1;42180 -1;42426 -1;34400 -1;40558 -1;40565 -1;42907 -1;42945 -1;43002 -1;43006 -1;4\
    3059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11027 B12864.216;30306 B12864.271;35026 B12864.200;35015 B12864.243;35484 B12864.268;35901 B12\
    864.270;36191 B12864.202;36185 B12864.226;36435 B12864.269;31520 B12864.250;39277 B12864.204;3\
    9285 B12864.239;41517 B12864.205;42067 B12864.227;42162 B12864.206;42179 B12864.228;42417 B128\
    64.207;31534 B12864.244;39315 B12864.208;39319 B12864.245;41525 B12864.209;42074 B12864.248;42\
    172 B12864.210;42180 B12864.230;42426 B12864.211;34400 B12864.240;40558 B12864.212;40565 B1286\
    4.241;42907 B12864.213;42945 B12864.231;43002 B12864.214;43006 B12864.232;43059 B12864.215"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11033 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3559847) 67108864, degreeTerms% "11033 1;1\
    1039 -1;19239 -1;20681 -1;21202 -1;21409 -1;27874 -1;29958 -1;33603 -1;34437 -1;27897 -1;2\
    9969 -1;33624 -1;34446 -1;33834 -1;37526 -1;40437 -1;40609 -1;35029 -1;35491 -1;36195 -1;3\
    6444 -1;39270 -1;41520 -1;42166 -1;42421 -1;39311 -1;41529 -1;42177 -1;42431 -1;40552 -1;4\
    2908 -1;43003 -1;43060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11039 B12864.216;19239 B12864.184;20681 B12864.185;21202 B12864.186;21409 B12864.187;27874 B12\
    864.188;29958 B12864.189;33603 B12864.190;34437 B12864.191;27897 B12864.192;29969 B12864.193;3\
    3624 B12864.194;34446 B12864.195;33834 B12864.196;37526 B12864.197;40437 B12864.198;40609 B128\
    64.199;35029 B12864.200;35491 B12864.201;36195 B12864.202;36444 B12864.203;39270 B12864.204;41\
    520 B12864.205;42166 B12864.206;42421 B12864.207;39311 B12864.208;41529 B12864.209;42177 B1286\
    4.210;42431 B12864.211;40552 B12864.212;42908 B12864.213;43003 B12864.214;43060 B12864.215"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13040
end
end
