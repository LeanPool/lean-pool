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
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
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
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P066

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0196 -/
section
/- ENReplay.Batches.Degree.B0196 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12544


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-262891) 67108864, degreeTerms% "10467 1;10468 -\
    1;28150 -1;28792 -1;32714 -1;32964 -1;29379 -1;30075 -1;33939 -1;34203 -1;37110 -1;37401 -1;39\
    273 -1;39612 -1;37609 -1;37704 -1;40011 -1;40208 -1;39140 -1;41000 -1;41148 -1;41275 -1;41192 \
    -1;41362 -1;41930 -1;41987 -1;42100 -1;42156 -1;42346 -1;42411 -1;42464 -1;42521 -1;42628 -1;4\
    2748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10468 B12480.69;28150 B12480.132;28792 B12480.86;32714 B12480.110;32964 B12480.87;29379 B12480\
    .122;30075 B12480.88;33939 B12480.111;34203 B12480.89;37110 B12480.128;37401 B12480.90;39273 B\
    12480.112;39612 B12480.91;37609 B12480.123;37704 B12480.92;40011 B12480.113;40208 B12480.93;39\
    140 B12480.131;41000 B12480.94;41148 B12480.114;41275 B12480.95;41192 B12480.124;41362 B12480.\
    96;41930 B12480.115;41987 B12480.97;42100 B12480.129;42156 B12480.98;42346 B12480.116;42411 B1\
    2480.99;42464 B12480.125;42521 B12480.100;42628 B12480.117;42748 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (363655) 33554432, degreeTerms% "10474 1;1048\
    0 -1;18746 -1;20511 -1;20559 -1;21309 -1;27336 -1;29425 -1;29503 -1;31939 -1;28609 -1;3005\
    1 -1;32921 -1;34140 -1;37328 -1;37665 -1;39539 -1;40122 -1;28796 -1;32979 -1;30100 -1;3423\
    1 -1;37394 -1;39630 -1;37709 -1;40214 -1;41034 -1;41300 -1;41374 -1;41989 -1;42157 -1;4241\
    2 -1;42524 -1;42749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10480 B12480.69;18746 B12480.70;20511 B12480.71;20559 B12480.72;21309 B12480.73;27336 B12480.1\
    39;29425 B12480.75;29503 B12480.76;31939 B12480.77;28609 B12480.78;30051 B12480.79;32921 B1248\
    0.80;34140 B12480.81;37328 B12480.82;37665 B12480.83;39539 B12480.84;40122 B12480.85;28796 B12\
    480.86;32979 B12480.87;30100 B12480.88;34231 B12480.89;37394 B12480.140;39630 B12480.91;37709 \
    B12480.92;40214 B12480.93;41034 B12480.94;41300 B12480.95;41374 B12480.141;41989 B12480.142;42\
    157 B12480.98;42412 B12480.99;42524 B12480.100;42749 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (8375) 33554432, degreeTerms% "10474 1;10479 \
    -1;19183 -1;20511 -1;21155 -1;21309 -1;27913 -1;29425 -1;31781 -1;31939 -1;28016 -1;30051 \
    -1;33497 -1;34140 -1;35807 -1;37665 -1;39953 -1;40122 -1;32729 -1;32979 -1;33954 -1;34231 \
    -1;39279 -1;39630 -1;40017 -1;40214 -1;41156 -1;41300 -1;41939 -1;41989 -1;42347 -1;42412 \
    -1;42629 -1;42749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10479 B12480.69;19183 B12480.102;20511 B12480.71;21155 B12480.103;21309 B12480.73;27913 B12480\
    .104;29425 B12480.75;31781 B12480.105;31939 B12480.77;28016 B12480.106;30051 B12480.79;33497 B\
    12480.107;34140 B12480.81;35807 B12480.108;37665 B12480.83;39953 B12480.109;40122 B12480.85;32\
    729 B12480.110;32979 B12480.87;33954 B12480.111;34231 B12480.89;39279 B12480.112;39630 B12480.\
    91;40017 B12480.113;40214 B12480.93;41156 B12480.133;41300 B12480.95;41939 B12480.134;41989 B1\
    2480.142;42347 B12480.116;42412 B12480.99;42629 B12480.117;42749 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (109687) 67108864, degreeTerms% "10474 1;1047\
    8 -1;19645 -1;20559 -1;21155 -1;21309 -1;29014 -1;29503 -1;31781 -1;31939 -1;32663 -1;3292\
    1 -1;33497 -1;34140 -1;39201 -1;39539 -1;39953 -1;40122 -1;29398 -1;30100 -1;33954 -1;3423\
    1 -1;37614 -1;37709 -1;40017 -1;40214 -1;41219 -1;41374 -1;41939 -1;41989 -1;42467 -1;4252\
    4 -1;42629 -1;42749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10478 B12480.69;19645 B12480.118;20559 B12480.72;21155 B12480.103;21309 B12480.73;29014 B12480\
    .119;29503 B12480.76;31781 B12480.105;31939 B12480.77;32663 B12480.120;32921 B12480.80;33497 B\
    12480.107;34140 B12480.81;39201 B12480.121;39539 B12480.84;39953 B12480.109;40122 B12480.85;29\
    398 B12480.122;30100 B12480.88;33954 B12480.111;34231 B12480.89;37614 B12480.123;37709 B12480.\
    92;40017 B12480.113;40214 B12480.93;41219 B12480.124;41374 B12480.141;41939 B12480.134;41989 B\
    12480.142;42467 B12480.125;42524 B12480.100;42629 B12480.117;42749 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-198739) 33554432, degreeTerms% "10474 1;10477 -\
    1;25783 -1;27336 -1;27913 -1;29425 -1;29014 -1;29503 -1;31781 -1;31939 -1;33172 -1;37328 -1;35\
    807 -1;37665 -1;39201 -1;39539 -1;39953 -1;40122 -1;37091 -1;37394 -1;39279 -1;39630 -1;37614 \
    -1;37709 -1;40017 -1;40214 -1;42101 -1;42157 -1;42347 -1;42412 -1;42467 -1;42524 -1;42629 -1;4\
    2749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10477 B12480.69;25783 B12480.126;27336 B12480.139;27913 B12480.104;29425 B12480.75;29014 B1248\
    0.119;29503 B12480.76;31781 B12480.105;31939 B12480.77;33172 B12480.127;37328 B12480.82;35807 \
    B12480.108;37665 B12480.83;39201 B12480.121;39539 B12480.84;39953 B12480.109;40122 B12480.85;3\
    7091 B12480.128;37394 B12480.140;39279 B12480.112;39630 B12480.91;37614 B12480.123;37709 B1248\
    0.92;40017 B12480.113;40214 B12480.93;42101 B12480.137;42157 B12480.98;42347 B12480.116;42412 \
    B12480.99;42467 B12480.125;42524 B12480.100;42629 B12480.117;42749 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-114577) 67108864, degreeTerms% "10474 1;10476 -\
    1;26646 -1;28609 -1;28016 -1;30051 -1;32663 -1;32921 -1;33497 -1;34140 -1;33172 -1;37328 -1;35\
    807 -1;37665 -1;39201 -1;39539 -1;39953 -1;40122 -1;39186 -1;41034 -1;41156 -1;41300 -1;41219 \
    -1;41374 -1;41939 -1;41989 -1;42101 -1;42157 -1;42347 -1;42412 -1;42467 -1;42524 -1;42629 -1;4\
    2749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10476 B12480.69;26646 B12480.130;28609 B12480.78;28016 B12480.106;30051 B12480.79;32663 B12480\
    .120;32921 B12480.80;33497 B12480.107;34140 B12480.81;33172 B12480.127;37328 B12480.82;35807 B\
    12480.108;37665 B12480.83;39201 B12480.121;39539 B12480.84;39953 B12480.109;40122 B12480.85;39\
    186 B12480.131;41034 B12480.94;41156 B12480.133;41300 B12480.95;41219 B12480.124;41374 B12480.\
    141;41939 B12480.134;41989 B12480.142;42101 B12480.137;42157 B12480.98;42347 B12480.116;42412 \
    B12480.99;42467 B12480.125;42524 B12480.100;42629 B12480.117;42749 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-15363) 1048576, degreeTerms% "10474 1;1047\
    5 -1;28154 -1;28796 -1;32729 -1;32979 -1;29398 -1;30100 -1;33954 -1;34231 -1;37091 -1;3739\
    4 -1;39279 -1;39630 -1;37614 -1;37709 -1;40017 -1;40214 -1;39186 -1;41034 -1;41156 -1;4130\
    0 -1;41219 -1;41374 -1;41939 -1;41989 -1;42101 -1;42157 -1;42347 -1;42412 -1;42467 -1;4252\
    4 -1;42629 -1;42749 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10475 B12480.69;28154 B12480.132;28796 B12480.86;32729 B12480.110;32979 B12480.87;29398 B12480\
    .122;30100 B12480.88;33954 B12480.111;34231 B12480.89;37091 B12480.128;37394 B12480.140;39279 \
    B12480.112;39630 B12480.91;37614 B12480.123;37709 B12480.92;40017 B12480.113;40214 B12480.93;3\
    9186 B12480.131;41034 B12480.94;41156 B12480.133;41300 B12480.95;41219 B12480.124;41374 B12480\
    .141;41939 B12480.134;41989 B12480.142;42101 B12480.137;42157 B12480.98;42347 B12480.116;4241\
    2 B12480.99;42467 B12480.125;42524 B12480.100;42629 B12480.117;42749 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-467333) 16777216, degreeTerms% "10481 1;10487 -\
    1;18747 -1;20512 -1;20561 -1;21311 -1;27338 -1;29427 -1;29506 -1;31941 -1;28600 -1;30033 -1;32\
    912 -1;34130 -1;37329 -1;37666 -1;39540 -1;40123 -1;28798 -1;32980 -1;30101 -1;34232 -1;37398 \
    -1;39632 -1;37711 -1;40216 -1;41017 -1;41290 -1;41375 -1;41990 -1;42158 -1;42413 -1;42526 -1;4\
    2750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10487 B12480.69;18747 B12480.70;20512 B12480.71;20561 B12480.72;21311 B12480.73;27338 B12480.1\
    39;29427 B12480.75;29506 B12480.76;31941 B12480.77;28600 B12480.78;30033 B12480.79;32912 B1248\
    0.80;34130 B12480.81;37329 B12480.82;37666 B12480.83;39540 B12480.84;40123 B12480.85;28798 B12\
    480.86;32980 B12480.87;30101 B12480.88;34232 B12480.89;37398 B12480.140;39632 B12480.91;37711 \
    B12480.92;40216 B12480.93;41017 B12480.94;41290 B12480.95;41375 B12480.96;41990 B12480.97;4215\
    8 B12480.98;42413 B12480.99;42526 B12480.100;42750 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3212087) 67108864, degreeTerms% "10481 1;10\
    486 -1;19184 -1;20512 -1;21156 -1;21311 -1;27914 -1;29427 -1;31782 -1;31941 -1;28011 -1;30\
    033 -1;33491 -1;34130 -1;35809 -1;37666 -1;39954 -1;40123 -1;32730 -1;32980 -1;33955 -1;34\
    232 -1;39281 -1;39632 -1;40019 -1;40216 -1;41151 -1;41290 -1;41933 -1;41990 -1;42348 -1;42\
    413 -1;42630 -1;42750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10486 B12480.69;19184 B12480.102;20512 B12480.71;21156 B12480.103;21311 B12480.73;27914 B12480\
    .104;29427 B12480.75;31782 B12480.105;31941 B12480.77;28011 B12480.106;30033 B12480.79;33491 B\
    12480.107;34130 B12480.81;35809 B12480.108;37666 B12480.83;39954 B12480.109;40123 B12480.85;32\
    730 B12480.110;32980 B12480.87;33955 B12480.111;34232 B12480.89;39281 B12480.112;39632 B12480.\
    91;40019 B12480.113;40216 B12480.93;41151 B12480.133;41290 B12480.95;41933 B12480.134;41990 B1\
    2480.97;42348 B12480.116;42413 B12480.99;42630 B12480.117;42750 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-8461) 262144, degreeTerms% "10481 1;10485 -1;19\
    647 -1;20561 -1;21156 -1;21311 -1;29016 -1;29506 -1;31782 -1;31941 -1;32654 -1;32912 -1;33491 \
    -1;34130 -1;39202 -1;39540 -1;39954 -1;40123 -1;29399 -1;30101 -1;33955 -1;34232 -1;37616 -1;3\
    7711 -1;40019 -1;40216 -1;41210 -1;41375 -1;41933 -1;41990 -1;42469 -1;42526 -1;42630 -1;4275\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10485 B12480.69;19647 B12480.118;20561 B12480.72;21156 B12480.103;21311 B12480.73;29016 B12480\
    .119;29506 B12480.76;31782 B12480.105;31941 B12480.77;32654 B12480.120;32912 B12480.80;33491 B\
    12480.107;34130 B12480.81;39202 B12480.121;39540 B12480.84;39954 B12480.109;40123 B12480.85;29\
    399 B12480.122;30101 B12480.88;33955 B12480.111;34232 B12480.89;37616 B12480.123;37711 B12480.\
    92;40019 B12480.113;40216 B12480.93;41210 B12480.124;41375 B12480.96;41933 B12480.134;41990 B1\
    2480.97;42469 B12480.125;42526 B12480.100;42630 B12480.117;42750 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-297217) 16777216, degreeTerms% "10481 1;10\
    484 -1;25788 -1;27338 -1;27914 -1;29427 -1;29016 -1;29506 -1;31782 -1;31941 -1;33175 -1;37\
    329 -1;35809 -1;37666 -1;39202 -1;39540 -1;39954 -1;40123 -1;37094 -1;37398 -1;39281 -1;39\
    632 -1;37616 -1;37711 -1;40019 -1;40216 -1;42102 -1;42158 -1;42348 -1;42413 -1;42469 -1;42\
    526 -1;42630 -1;42750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10484 B12480.69;25788 B12480.126;27338 B12480.139;27914 B12480.104;29427 B12480.75;29016 B1248\
    0.119;29506 B12480.76;31782 B12480.105;31941 B12480.77;33175 B12480.127;37329 B12480.82;35809 \
    B12480.108;37666 B12480.83;39202 B12480.121;39540 B12480.84;39954 B12480.109;40123 B12480.85;3\
    7094 B12480.128;37398 B12480.140;39281 B12480.112;39632 B12480.91;37616 B12480.123;37711 B1248\
    0.92;40019 B12480.113;40216 B12480.93;42102 B12480.129;42158 B12480.98;42348 B12480.116;42413 \
    B12480.99;42469 B12480.125;42526 B12480.100;42630 B12480.117;42750 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1241209) 67108864, degreeTerms% "10481 1;1\
    0483 -1;26604 -1;28600 -1;28011 -1;30033 -1;32654 -1;32912 -1;33491 -1;34130 -1;33175 -1;3\
    7329 -1;35809 -1;37666 -1;39202 -1;39540 -1;39954 -1;40123 -1;39132 -1;41017 -1;41151 -1;4\
    1290 -1;41210 -1;41375 -1;41933 -1;41990 -1;42102 -1;42158 -1;42348 -1;42413 -1;42469 -1;4\
    2526 -1;42630 -1;42750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10483 B12480.69;26604 B12480.130;28600 B12480.78;28011 B12480.106;30033 B12480.79;32654 B12480\
    .120;32912 B12480.80;33491 B12480.107;34130 B12480.81;33175 B12480.127;37329 B12480.82;35809 B\
    12480.108;37666 B12480.83;39202 B12480.121;39540 B12480.84;39954 B12480.109;40123 B12480.85;39\
    132 B12480.131;41017 B12480.94;41151 B12480.133;41290 B12480.95;41210 B12480.124;41375 B12480.\
    96;41933 B12480.134;41990 B12480.97;42102 B12480.129;42158 B12480.98;42348 B12480.116;42413 B1\
    2480.99;42469 B12480.125;42526 B12480.100;42630 B12480.117;42750 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1296485) 33554432, degreeTerms% "10481 1;1\
    0482 -1;28155 -1;28798 -1;32730 -1;32980 -1;29399 -1;30101 -1;33955 -1;34232 -1;37094 -1;3\
    7398 -1;39281 -1;39632 -1;37616 -1;37711 -1;40019 -1;40216 -1;39132 -1;41017 -1;41151 -1;4\
    1290 -1;41210 -1;41375 -1;41933 -1;41990 -1;42102 -1;42158 -1;42348 -1;42413 -1;42469 -1;4\
    2526 -1;42630 -1;42750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10482 B12480.69;28155 B12480.132;28798 B12480.86;32730 B12480.110;32980 B12480.87;29399 B12480\
    .122;30101 B12480.88;33955 B12480.111;34232 B12480.89;37094 B12480.128;37398 B12480.140;39281 \
    B12480.112;39632 B12480.91;37616 B12480.123;37711 B12480.92;40019 B12480.113;40216 B12480.93;3\
    9132 B12480.131;41017 B12480.94;41151 B12480.133;41290 B12480.95;41210 B12480.124;41375 B12480\
    .96;41933 B12480.134;41990 B12480.97;42102 B12480.129;42158 B12480.98;42348 B12480.116;42413 B\
    12480.99;42469 B12480.125;42526 B12480.100;42630 B12480.117;42750 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3607) 1048576, degreeTerms% "10488 1;1049\
    4 -1;18748 -1;20513 -1;20560 -1;21312 -1;27339 -1;29428 -1;29505 -1;31942 -1;28611 -1;3005\
    2 -1;32922 -1;34141 -1;37331 -1;37667 -1;39541 -1;40124 -1;28777 -1;32970 -1;30081 -1;3422\
    1 -1;37395 -1;39631 -1;37710 -1;40215 -1;41026 -1;41301 -1;41369 -1;41991 -1;42159 -1;4241\
    4 -1;42525 -1;42751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10494 B12480.69;18748 B12480.70;20513 B12480.71;20560 B12480.72;21312 B12480.73;27339 B12480.1\
    39;29428 B12480.75;29505 B12480.76;31942 B12480.77;28611 B12480.78;30052 B12480.79;32922 B1248\
    0.80;34141 B12480.81;37331 B12480.82;37667 B12480.83;39541 B12480.84;40124 B12480.85;28777 B12\
    480.86;32970 B12480.87;30081 B12480.88;34221 B12480.89;37395 B12480.140;39631 B12480.91;37710 \
    B12480.92;40215 B12480.93;41026 B12480.94;41301 B12480.95;41369 B12480.141;41991 B12480.142;42\
    159 B12480.98;42414 B12480.99;42525 B12480.100;42751 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-521049) 33554432, degreeTerms% "10488 1;10\
    493 -1;19185 -1;20513 -1;21157 -1;21312 -1;27915 -1;29428 -1;31783 -1;31942 -1;28017 -1;30\
    052 -1;33498 -1;34141 -1;35811 -1;37667 -1;39955 -1;40124 -1;32720 -1;32970 -1;33945 -1;34\
    221 -1;39280 -1;39631 -1;40018 -1;40215 -1;41157 -1;41301 -1;41940 -1;41991 -1;42349 -1;42\
    414 -1;42631 -1;42751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10493 B12480.69;19185 B12480.102;20513 B12480.71;21157 B12480.103;21312 B12480.73;27915 B12480\
    .104;29428 B12480.75;31783 B12480.105;31942 B12480.77;28017 B12480.106;30052 B12480.79;33498 B\
    12480.107;34141 B12480.81;35811 B12480.108;37667 B12480.83;39955 B12480.109;40124 B12480.85;32\
    720 B12480.110;32970 B12480.87;33945 B12480.111;34221 B12480.89;39280 B12480.112;39631 B12480.\
    91;40018 B12480.113;40215 B12480.93;41157 B12480.114;41301 B12480.95;41940 B12480.115;41991 B1\
    2480.142;42349 B12480.116;42414 B12480.99;42631 B12480.117;42751 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1943585) 67108864, degreeTerms% "10488 1;1\
    0492 -1;19646 -1;20560 -1;21157 -1;21312 -1;29015 -1;29505 -1;31783 -1;31942 -1;32664 -1;3\
    2922 -1;33498 -1;34141 -1;39203 -1;39541 -1;39955 -1;40124 -1;29387 -1;30081 -1;33945 -1;3\
    4221 -1;37615 -1;37710 -1;40018 -1;40215 -1;41200 -1;41369 -1;41940 -1;41991 -1;42468 -1;4\
    2525 -1;42631 -1;42751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10492 B12480.69;19646 B12480.118;20560 B12480.72;21157 B12480.103;21312 B12480.73;29015 B12480\
    .119;29505 B12480.76;31783 B12480.105;31942 B12480.77;32664 B12480.120;32922 B12480.80;33498 B\
    12480.107;34141 B12480.81;39203 B12480.121;39541 B12480.84;39955 B12480.109;40124 B12480.85;29\
    387 B12480.122;30081 B12480.88;33945 B12480.111;34221 B12480.89;37615 B12480.123;37710 B12480.\
    92;40018 B12480.113;40215 B12480.93;41200 B12480.124;41369 B12480.141;41940 B12480.115;41991 B\
    12480.142;42468 B12480.125;42525 B12480.100;42631 B12480.117;42751 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12560


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2597087) 67108864, degreeTerms% "10488 1;10\
    491 -1;25789 -1;27339 -1;27915 -1;29428 -1;29015 -1;29505 -1;31783 -1;31942 -1;33181 -1;37\
    331 -1;35811 -1;37667 -1;39203 -1;39541 -1;39955 -1;40124 -1;37092 -1;37395 -1;39280 -1;39\
    631 -1;37615 -1;37710 -1;40018 -1;40215 -1;42103 -1;42159 -1;42349 -1;42414 -1;42468 -1;42\
    525 -1;42631 -1;42751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10491 B12480.69;25789 B12480.126;27339 B12480.139;27915 B12480.104;29428 B12480.75;29015 B1248\
    0.119;29505 B12480.76;31783 B12480.105;31942 B12480.77;33181 B12480.127;37331 B12480.82;35811 \
    B12480.108;37667 B12480.83;39203 B12480.121;39541 B12480.84;39955 B12480.109;40124 B12480.85;3\
    7092 B12480.128;37395 B12480.140;39280 B12480.112;39631 B12480.91;37615 B12480.123;37710 B1248\
    0.92;40018 B12480.113;40215 B12480.93;42103 B12480.129;42159 B12480.98;42349 B12480.116;42414 \
    B12480.99;42468 B12480.125;42525 B12480.100;42631 B12480.117;42751 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-757661) 33554432, degreeTerms% "10488 1;10490 -\
    1;26647 -1;28611 -1;28017 -1;30052 -1;32664 -1;32922 -1;33498 -1;34141 -1;33181 -1;37331 -1;35\
    811 -1;37667 -1;39203 -1;39541 -1;39955 -1;40124 -1;39166 -1;41026 -1;41157 -1;41301 -1;41200 \
    -1;41369 -1;41940 -1;41991 -1;42103 -1;42159 -1;42349 -1;42414 -1;42468 -1;42525 -1;42631 -1;4\
    2751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10490 B12480.69;26647 B12480.130;28611 B12480.78;28017 B12480.106;30052 B12480.79;32664 B12480\
    .120;32922 B12480.80;33498 B12480.107;34141 B12480.81;33181 B12480.127;37331 B12480.82;35811 B\
    12480.108;37667 B12480.83;39203 B12480.121;39541 B12480.84;39955 B12480.109;40124 B12480.85;39\
    166 B12480.131;41026 B12480.94;41157 B12480.114;41301 B12480.95;41200 B12480.124;41369 B12480.\
    141;41940 B12480.115;41991 B12480.142;42103 B12480.129;42159 B12480.98;42349 B12480.116;42414 \
    B12480.99;42468 B12480.125;42525 B12480.100;42631 B12480.117;42751 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1077591) 16777216, degreeTerms% "10488 1;10\
    489 -1;28137 -1;28777 -1;32720 -1;32970 -1;29387 -1;30081 -1;33945 -1;34221 -1;37092 -1;37\
    395 -1;39280 -1;39631 -1;37615 -1;37710 -1;40018 -1;40215 -1;39166 -1;41026 -1;41157 -1;41\
    301 -1;41200 -1;41369 -1;41940 -1;41991 -1;42103 -1;42159 -1;42349 -1;42414 -1;42468 -1;42\
    525 -1;42631 -1;42751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10489 B12480.69;28137 B12480.132;28777 B12480.86;32720 B12480.110;32970 B12480.87;29387 B12480\
    .122;30081 B12480.88;33945 B12480.111;34221 B12480.89;37092 B12480.128;37395 B12480.140;39280 \
    B12480.112;39631 B12480.91;37615 B12480.123;37710 B12480.92;40018 B12480.113;40215 B12480.93;3\
    9166 B12480.131;41026 B12480.94;41157 B12480.114;41301 B12480.95;41200 B12480.124;41369 B12480\
    .141;41940 B12480.115;41991 B12480.142;42103 B12480.129;42159 B12480.98;42349 B12480.116;4241\
    4 B12480.99;42468 B12480.125;42525 B12480.100;42631 B12480.117;42751 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2635707) 67108864, degreeTerms% "10495 1;10\
    501 -1;18750 -1;20514 -1;20562 -1;21313 -1;27344 -1;29429 -1;29507 -1;31943 -1;28612 -1;30\
    036 -1;32923 -1;34142 -1;37333 -1;37669 -1;39542 -1;40126 -1;28799 -1;32981 -1;30102 -1;34\
    233 -1;37400 -1;39633 -1;37712 -1;40217 -1;41035 -1;41303 -1;41377 -1;41996 -1;42163 -1;42\
    418 -1;42530 -1;42752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10501 B12480.69;18750 B12480.70;20514 B12480.71;20562 B12480.72;21313 B12480.73;27344 B12480.1\
    39;29429 B12480.75;29507 B12480.76;31943 B12480.77;28612 B12480.78;30036 B12480.135;32923 B124\
    80.80;34142 B12480.81;37333 B12480.82;37669 B12480.83;39542 B12480.84;40126 B12480.85;28799 B1\
    2480.86;32981 B12480.87;30102 B12480.88;34233 B12480.89;37400 B12480.140;39633 B12480.91;3771\
    2 B12480.92;40217 B12480.93;41035 B12480.94;41303 B12480.95;41377 B12480.141;41996 B12480.142;\
    42163 B12480.98;42418 B12480.99;42530 B12480.100;42752 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-566573) 33554432, degreeTerms% "10495 1;10500 -\
    1;19157 -1;20514 -1;21139 -1;21313 -1;27892 -1;29429 -1;31784 -1;31943 -1;27981 -1;30036 -1;33\
    457 -1;34142 -1;35800 -1;37669 -1;39956 -1;40126 -1;32731 -1;32981 -1;33938 -1;34233 -1;39282 \
    -1;39633 -1;40020 -1;40217 -1;41159 -1;41303 -1;41942 -1;41996 -1;42353 -1;42418 -1;42632 -1;4\
    2752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10500 B12480.69;19157 B12480.102;20514 B12480.71;21139 B12480.143;21313 B12480.73;27892 B12480\
    .104;29429 B12480.75;31784 B12480.105;31943 B12480.77;27981 B12480.106;30036 B12480.135;33457 \
    B12480.107;34142 B12480.81;35800 B12480.108;37669 B12480.83;39956 B12480.109;40126 B12480.85;3\
    2731 B12480.110;32981 B12480.87;33938 B12480.144;34233 B12480.89;39282 B12480.112;39633 B12480\
    .91;40020 B12480.113;40217 B12480.93;41159 B12480.133;41303 B12480.95;41942 B12480.134;41996 B\
    12480.142;42353 B12480.116;42418 B12480.99;42632 B12480.117;42752 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-382427) 67108864, degreeTerms% "10495 1;10499 -\
    1;19610 -1;20562 -1;21139 -1;21313 -1;29017 -1;29507 -1;31784 -1;31943 -1;32665 -1;32923 -1;33\
    457 -1;34142 -1;39204 -1;39542 -1;39956 -1;40126 -1;29353 -1;30102 -1;33938 -1;34233 -1;37617 \
    -1;37712 -1;40020 -1;40217 -1;41220 -1;41377 -1;41942 -1;41996 -1;42473 -1;42530 -1;42632 -1;4\
    2752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10499 B12480.69;19610 B12480.118;20562 B12480.72;21139 B12480.143;21313 B12480.73;29017 B12480\
    .119;29507 B12480.76;31784 B12480.105;31943 B12480.77;32665 B12480.120;32923 B12480.80;33457 B\
    12480.107;34142 B12480.81;39204 B12480.121;39542 B12480.84;39956 B12480.109;40126 B12480.85;29\
    353 B12480.122;30102 B12480.88;33938 B12480.144;34233 B12480.89;37617 B12480.123;37712 B12480.\
    92;40020 B12480.113;40217 B12480.93;41220 B12480.124;41377 B12480.141;41942 B12480.134;41996 B\
    12480.142;42473 B12480.125;42530 B12480.100;42632 B12480.117;42752 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (601673) 67108864, degreeTerms% "10495 1;1049\
    8 -1;25790 -1;27344 -1;27892 -1;29429 -1;29017 -1;29507 -1;31784 -1;31943 -1;33180 -1;3733\
    3 -1;35800 -1;37669 -1;39204 -1;39542 -1;39956 -1;40126 -1;37095 -1;37400 -1;39282 -1;3963\
    3 -1;37617 -1;37712 -1;40020 -1;40217 -1;42106 -1;42163 -1;42353 -1;42418 -1;42473 -1;4253\
    0 -1;42632 -1;42752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10498 B12480.69;25790 B12480.126;27344 B12480.139;27892 B12480.104;29429 B12480.75;29017 B1248\
    0.119;29507 B12480.76;31784 B12480.105;31943 B12480.77;33180 B12480.127;37333 B12480.82;35800 \
    B12480.108;37669 B12480.83;39204 B12480.121;39542 B12480.84;39956 B12480.109;40126 B12480.85;3\
    7095 B12480.128;37400 B12480.140;39282 B12480.112;39633 B12480.91;37617 B12480.123;37712 B1248\
    0.92;40020 B12480.113;40217 B12480.93;42106 B12480.129;42163 B12480.98;42353 B12480.116;42418 \
    B12480.99;42473 B12480.125;42530 B12480.100;42632 B12480.117;42752 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-582531) 33554432, degreeTerms% "10495 1;10497 -\
    1;26639 -1;28612 -1;27981 -1;30036 -1;32665 -1;32923 -1;33457 -1;34142 -1;33180 -1;37333 -1;35\
    800 -1;37669 -1;39204 -1;39542 -1;39956 -1;40126 -1;39184 -1;41035 -1;41159 -1;41303 -1;41220 \
    -1;41377 -1;41942 -1;41996 -1;42106 -1;42163 -1;42353 -1;42418 -1;42473 -1;42530 -1;42632 -1;4\
    2752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10497 B12480.69;26639 B12480.130;28612 B12480.78;27981 B12480.106;30036 B12480.135;32665 B1248\
    0.120;32923 B12480.80;33457 B12480.107;34142 B12480.81;33180 B12480.127;37333 B12480.82;35800 \
    B12480.108;37669 B12480.83;39204 B12480.121;39542 B12480.84;39956 B12480.109;40126 B12480.85;3\
    9184 B12480.131;41035 B12480.94;41159 B12480.133;41303 B12480.95;41220 B12480.124;41377 B12480\
    .141;41942 B12480.134;41996 B12480.142;42106 B12480.129;42163 B12480.98;42353 B12480.116;4241\
    8 B12480.99;42473 B12480.125;42530 B12480.100;42632 B12480.117;42752 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-387271) 33554432, degreeTerms% "10495 1;10496 -\
    1;28156 -1;28799 -1;32731 -1;32981 -1;29353 -1;30102 -1;33938 -1;34233 -1;37095 -1;37400 -1;39\
    282 -1;39633 -1;37617 -1;37712 -1;40020 -1;40217 -1;39184 -1;41035 -1;41159 -1;41303 -1;41220 \
    -1;41377 -1;41942 -1;41996 -1;42106 -1;42163 -1;42353 -1;42418 -1;42473 -1;42530 -1;42632 -1;4\
    2752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10496 B12480.69;28156 B12480.132;28799 B12480.86;32731 B12480.110;32981 B12480.87;29353 B12480\
    .122;30102 B12480.88;33938 B12480.144;34233 B12480.89;37095 B12480.128;37400 B12480.140;39282 \
    B12480.112;39633 B12480.91;37617 B12480.123;37712 B12480.92;40020 B12480.113;40217 B12480.93;3\
    9184 B12480.131;41035 B12480.94;41159 B12480.133;41303 B12480.95;41220 B12480.124;41377 B12480\
    .141;41942 B12480.134;41996 B12480.142;42106 B12480.129;42163 B12480.98;42353 B12480.116;4241\
    8 B12480.99;42473 B12480.125;42530 B12480.100;42632 B12480.117;42752 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-187007) 33554432, degreeTerms% "10502 1;10508 -\
    1;18751 -1;20515 -1;20565 -1;21314 -1;27341 -1;29430 -1;29511 -1;31944 -1;28613 -1;30045 -1;32\
    924 -1;34144 -1;37332 -1;37657 -1;39543 -1;40127 -1;28804 -1;32985 -1;30107 -1;34239 -1;37402 \
    -1;39637 -1;37715 -1;40221 -1;41037 -1;41304 -1;41383 -1;41997 -1;42164 -1;42419 -1;42533 -1;4\
    2753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10508 B12480.69;18751 B12480.70;20515 B12480.71;20565 B12480.72;21314 B12480.73;27341 B12480.1\
    39;29430 B12480.75;29511 B12480.76;31944 B12480.77;28613 B12480.78;30045 B12480.135;32924 B124\
    80.80;34144 B12480.81;37332 B12480.82;37657 B12480.136;39543 B12480.84;40127 B12480.85;28804 B\
    12480.86;32985 B12480.87;30107 B12480.88;34239 B12480.89;37402 B12480.140;39637 B12480.91;3771\
    5 B12480.92;40221 B12480.93;41037 B12480.94;41304 B12480.95;41383 B12480.141;41997 B12480.142;\
    42164 B12480.98;42419 B12480.99;42533 B12480.100;42753 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-213775) 33554432, degreeTerms% "10502 1;10\
    507 -1;19165 -1;20515 -1;21144 -1;21314 -1;27883 -1;29430 -1;31785 -1;31944 -1;27990 -1;30\
    045 -1;33476 -1;34144 -1;35778 -1;37657 -1;39957 -1;40127 -1;32736 -1;32985 -1;33960 -1;34\
    239 -1;39286 -1;39637 -1;40025 -1;40221 -1;41160 -1;41304 -1;41943 -1;41997 -1;42354 -1;42\
    419 -1;42633 -1;42753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10507 B12480.69;19165 B12480.102;20515 B12480.71;21144 B12480.103;21314 B12480.73;27883 B12480\
    .104;29430 B12480.75;31785 B12480.105;31944 B12480.77;27990 B12480.106;30045 B12480.135;33476 \
    B12480.107;34144 B12480.81;35778 B12480.108;37657 B12480.136;39957 B12480.109;40127 B12480.85;\
    32736 B12480.110;32985 B12480.87;33960 B12480.111;34239 B12480.89;39286 B12480.112;39637 B1248\
    0.91;40025 B12480.113;40221 B12480.93;41160 B12480.133;41304 B12480.95;41943 B12480.134;41997 \
    B12480.142;42354 B12480.116;42419 B12480.99;42633 B12480.117;42753 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-873545) 33554432, degreeTerms% "10502 1;10\
    506 -1;19648 -1;20565 -1;21144 -1;21314 -1;29020 -1;29511 -1;31785 -1;31944 -1;32666 -1;32\
    924 -1;33476 -1;34144 -1;39205 -1;39543 -1;39957 -1;40127 -1;29402 -1;30107 -1;33960 -1;34\
    239 -1;37620 -1;37715 -1;40025 -1;40221 -1;41225 -1;41383 -1;41943 -1;41997 -1;42476 -1;42\
    533 -1;42633 -1;42753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10506 B12480.69;19648 B12480.118;20565 B12480.72;21144 B12480.103;21314 B12480.73;29020 B12480\
    .119;29511 B12480.76;31785 B12480.105;31944 B12480.77;32666 B12480.120;32924 B12480.80;33476 B\
    12480.107;34144 B12480.81;39205 B12480.121;39543 B12480.84;39957 B12480.109;40127 B12480.85;29\
    402 B12480.122;30107 B12480.88;33960 B12480.111;34239 B12480.89;37620 B12480.123;37715 B12480.\
    92;40025 B12480.113;40221 B12480.93;41225 B12480.124;41383 B12480.141;41943 B12480.134;41997 B\
    12480.142;42476 B12480.125;42533 B12480.100;42633 B12480.117;42753 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (216661) 33554432, degreeTerms% "10502 1;10505 -\
    1;25784 -1;27341 -1;27883 -1;29430 -1;29020 -1;29511 -1;31785 -1;31944 -1;33162 -1;37332 -1;35\
    778 -1;37657 -1;39205 -1;39543 -1;39957 -1;40127 -1;37093 -1;37402 -1;39286 -1;39637 -1;37620 \
    -1;37715 -1;40025 -1;40221 -1;42090 -1;42164 -1;42354 -1;42419 -1;42476 -1;42533 -1;42633 -1;4\
    2753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10505 B12480.69;25784 B12480.126;27341 B12480.139;27883 B12480.104;29430 B12480.75;29020 B1248\
    0.119;29511 B12480.76;31785 B12480.105;31944 B12480.77;33162 B12480.127;37332 B12480.82;35778 \
    B12480.108;37657 B12480.136;39205 B12480.121;39543 B12480.84;39957 B12480.109;40127 B12480.85;\
    37093 B12480.138;37402 B12480.140;39286 B12480.112;39637 B12480.91;37620 B12480.123;37715 B124\
    80.92;40025 B12480.113;40221 B12480.93;42090 B12480.137;42164 B12480.98;42354 B12480.116;4241\
    9 B12480.99;42476 B12480.125;42533 B12480.100;42633 B12480.117;42753 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (28835) 4194304, degreeTerms% "10502 1;1050\
    4 -1;26634 -1;28613 -1;27990 -1;30045 -1;32666 -1;32924 -1;33476 -1;34144 -1;33162 -1;3733\
    2 -1;35778 -1;37657 -1;39205 -1;39543 -1;39957 -1;40127 -1;39177 -1;41037 -1;41160 -1;4130\
    4 -1;41225 -1;41383 -1;41943 -1;41997 -1;42090 -1;42164 -1;42354 -1;42419 -1;42476 -1;4253\
    3 -1;42633 -1;42753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10504 B12480.69;26634 B12480.130;28613 B12480.78;27990 B12480.106;30045 B12480.135;32666 B1248\
    0.120;32924 B12480.80;33476 B12480.107;34144 B12480.81;33162 B12480.127;37332 B12480.82;35778 \
    B12480.108;37657 B12480.136;39205 B12480.121;39543 B12480.84;39957 B12480.109;40127 B12480.85;\
    39177 B12480.131;41037 B12480.94;41160 B12480.133;41304 B12480.95;41225 B12480.124;41383 B1248\
    0.141;41943 B12480.134;41997 B12480.142;42090 B12480.137;42164 B12480.98;42354 B12480.116;4241\
    9 B12480.99;42476 B12480.125;42533 B12480.100;42633 B12480.117;42753 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (27997) 33554432, degreeTerms% "10502 1;1050\
    3 -1;28161 -1;28804 -1;32736 -1;32985 -1;29402 -1;30107 -1;33960 -1;34239 -1;37093 -1;3740\
    2 -1;39286 -1;39637 -1;37620 -1;37715 -1;40025 -1;40221 -1;39177 -1;41037 -1;41160 -1;4130\
    4 -1;41225 -1;41383 -1;41943 -1;41997 -1;42090 -1;42164 -1;42354 -1;42419 -1;42476 -1;4253\
    3 -1;42633 -1;42753 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10503 B12480.69;28161 B12480.132;28804 B12480.86;32736 B12480.110;32985 B12480.87;29402 B12480\
    .122;30107 B12480.88;33960 B12480.111;34239 B12480.89;37093 B12480.138;37402 B12480.140;39286 \
    B12480.112;39637 B12480.91;37620 B12480.123;37715 B12480.92;40025 B12480.113;40221 B12480.93;3\
    9177 B12480.131;41037 B12480.94;41160 B12480.133;41304 B12480.95;41225 B12480.124;41383 B12480\
    .141;41943 B12480.134;41997 B12480.142;42090 B12480.137;42164 B12480.98;42354 B12480.116;4241\
    9 B12480.99;42476 B12480.125;42533 B12480.100;42633 B12480.117;42753 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2582621) 67108864, degreeTerms% "10509 1;1\
    0515 -1;18752 -1;20516 -1;20566 -1;21316 -1;27345 -1;29432 -1;29512 -1;31946 -1;28614 -1;3\
    0054 -1;32925 -1;34145 -1;37334 -1;37670 -1;39544 -1;40128 -1;28802 -1;32984 -1;30106 -1;3\
    4238 -1;37404 -1;39638 -1;37716 -1;40222 -1;41036 -1;41305 -1;41382 -1;41998 -1;42165 -1;4\
    2420 -1;42534 -1;42754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10515 B12480.69;18752 B12480.70;20516 B12480.71;20566 B12480.72;21316 B12480.73;27345 B12480.1\
    39;29432 B12480.75;29512 B12480.76;31946 B12480.77;28614 B12480.78;30054 B12480.79;32925 B1248\
    0.80;34145 B12480.81;37334 B12480.82;37670 B12480.83;39544 B12480.84;40128 B12480.85;28802 B12\
    480.86;32984 B12480.87;30106 B12480.88;34238 B12480.89;37404 B12480.140;39638 B12480.91;37716 \
    B12480.92;40222 B12480.93;41036 B12480.94;41305 B12480.95;41382 B12480.141;41998 B12480.142;42\
    165 B12480.98;42420 B12480.99;42534 B12480.100;42754 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12576


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-122505) 16777216, degreeTerms% "10509 1;10514 -\
    1;19172 -1;20516 -1;21152 -1;21316 -1;27907 -1;29432 -1;31787 -1;31946 -1;28005 -1;30054 -1;33\
    484 -1;34145 -1;35793 -1;37670 -1;39958 -1;40128 -1;32734 -1;32984 -1;33959 -1;34238 -1;39287 \
    -1;39638 -1;40026 -1;40222 -1;41161 -1;41305 -1;41944 -1;41998 -1;42355 -1;42420 -1;42634 -1;4\
    2754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10514 B12480.69;19172 B12480.102;20516 B12480.71;21152 B12480.143;21316 B12480.73;27907 B12480\
    .104;29432 B12480.75;31787 B12480.105;31946 B12480.77;28005 B12480.106;30054 B12480.79;33484 B\
    12480.107;34145 B12480.81;35793 B12480.108;37670 B12480.83;39958 B12480.109;40128 B12480.85;32\
    734 B12480.110;32984 B12480.87;33959 B12480.111;34238 B12480.89;39287 B12480.112;39638 B12480.\
    91;40026 B12480.113;40222 B12480.93;41161 B12480.133;41305 B12480.95;41944 B12480.134;41998 B1\
    2480.142;42355 B12480.116;42420 B12480.99;42634 B12480.117;42754 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-369603) 16777216, degreeTerms% "10509 1;10513 -\
    1;19649 -1;20566 -1;21152 -1;21316 -1;29021 -1;29512 -1;31787 -1;31946 -1;32667 -1;32925 -1;33\
    484 -1;34145 -1;39206 -1;39544 -1;39958 -1;40128 -1;29400 -1;30106 -1;33959 -1;34238 -1;37621 \
    -1;37716 -1;40026 -1;40222 -1;41224 -1;41382 -1;41944 -1;41998 -1;42477 -1;42534 -1;42634 -1;4\
    2754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10513 B12480.69;19649 B12480.118;20566 B12480.72;21152 B12480.143;21316 B12480.73;29021 B12480\
    .119;29512 B12480.76;31787 B12480.105;31946 B12480.77;32667 B12480.120;32925 B12480.80;33484 B\
    12480.107;34145 B12480.81;39206 B12480.121;39544 B12480.84;39958 B12480.109;40128 B12480.85;29\
    400 B12480.122;30106 B12480.88;33959 B12480.111;34238 B12480.89;37621 B12480.123;37716 B12480.\
    92;40026 B12480.113;40222 B12480.93;41224 B12480.124;41382 B12480.141;41944 B12480.134;41998 B\
    12480.142;42477 B12480.125;42534 B12480.100;42634 B12480.117;42754 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-132891) 8388608, degreeTerms% "10509 1;1051\
    2 -1;25791 -1;27345 -1;27907 -1;29432 -1;29021 -1;29512 -1;31787 -1;31946 -1;33179 -1;3733\
    4 -1;35793 -1;37670 -1;39206 -1;39544 -1;39958 -1;40128 -1;37095 -1;37404 -1;39287 -1;3963\
    8 -1;37621 -1;37716 -1;40026 -1;40222 -1;42106 -1;42165 -1;42355 -1;42420 -1;42477 -1;4253\
    4 -1;42634 -1;42754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10512 B12480.69;25791 B12480.126;27345 B12480.139;27907 B12480.104;29432 B12480.75;29021 B1248\
    0.119;29512 B12480.76;31787 B12480.105;31946 B12480.77;33179 B12480.127;37334 B12480.82;35793 \
    B12480.108;37670 B12480.83;39206 B12480.121;39544 B12480.84;39958 B12480.109;40128 B12480.85;3\
    7095 B12480.138;37404 B12480.140;39287 B12480.112;39638 B12480.91;37621 B12480.123;37716 B1248\
    0.92;40026 B12480.113;40222 B12480.93;42106 B12480.137;42165 B12480.98;42355 B12480.116;42420 \
    B12480.99;42477 B12480.125;42534 B12480.100;42634 B12480.117;42754 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3286137) 67108864, degreeTerms% "10509 1;10\
    511 -1;26643 -1;28614 -1;28005 -1;30054 -1;32667 -1;32925 -1;33484 -1;34145 -1;33179 -1;37\
    334 -1;35793 -1;37670 -1;39206 -1;39544 -1;39958 -1;40128 -1;39159 -1;41036 -1;41161 -1;41\
    305 -1;41224 -1;41382 -1;41944 -1;41998 -1;42106 -1;42165 -1;42355 -1;42420 -1;42477 -1;42\
    534 -1;42634 -1;42754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10511 B12480.69;26643 B12480.130;28614 B12480.78;28005 B12480.106;30054 B12480.79;32667 B12480\
    .120;32925 B12480.80;33484 B12480.107;34145 B12480.81;33179 B12480.127;37334 B12480.82;35793 B\
    12480.108;37670 B12480.83;39206 B12480.121;39544 B12480.84;39958 B12480.109;40128 B12480.85;39\
    159 B12480.131;41036 B12480.94;41161 B12480.133;41305 B12480.95;41224 B12480.124;41382 B12480.\
    141;41944 B12480.134;41998 B12480.142;42106 B12480.137;42165 B12480.98;42355 B12480.116;42420 \
    B12480.99;42477 B12480.125;42534 B12480.100;42634 B12480.117;42754 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3044673) 67108864, degreeTerms% "10509 1;10\
    510 -1;28159 -1;28802 -1;32734 -1;32984 -1;29400 -1;30106 -1;33959 -1;34238 -1;37095 -1;37\
    404 -1;39287 -1;39638 -1;37621 -1;37716 -1;40026 -1;40222 -1;39159 -1;41036 -1;41161 -1;41\
    305 -1;41224 -1;41382 -1;41944 -1;41998 -1;42106 -1;42165 -1;42355 -1;42420 -1;42477 -1;42\
    534 -1;42634 -1;42754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10510 B12480.69;28159 B12480.132;28802 B12480.86;32734 B12480.110;32984 B12480.87;29400 B12480\
    .122;30106 B12480.88;33959 B12480.111;34238 B12480.89;37095 B12480.138;37404 B12480.140;39287 \
    B12480.112;39638 B12480.91;37621 B12480.123;37716 B12480.92;40026 B12480.113;40222 B12480.93;3\
    9159 B12480.131;41036 B12480.94;41161 B12480.133;41305 B12480.95;41224 B12480.124;41382 B12480\
    .141;41944 B12480.134;41998 B12480.142;42106 B12480.137;42165 B12480.98;42355 B12480.116;4242\
    0 B12480.99;42477 B12480.125;42534 B12480.100;42634 B12480.117;42754 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1056193) 33554432, degreeTerms% "10516 1;10\
    522 -1;18753 -1;20517 -1;20563 -1;21317 -1;27342 -1;29433 -1;29508 -1;31947 -1;28617 -1;30\
    056 -1;32927 -1;34148 -1;37335 -1;37673 -1;39546 -1;40132 -1;28800 -1;32982 -1;30104 -1;34\
    235 -1;37399 -1;39634 -1;37713 -1;40218 -1;41039 -1;41309 -1;41378 -1;41999 -1;42166 -1;42\
    421 -1;42531 -1;42755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10522 B12480.69;18753 B12480.70;20517 B12480.71;20563 B12480.72;21317 B12480.73;27342 B12480.1\
    39;29433 B12480.75;29508 B12480.76;31947 B12480.77;28617 B12480.78;30056 B12480.79;32927 B1248\
    0.80;34148 B12480.81;37335 B12480.82;37673 B12480.83;39546 B12480.84;40132 B12480.85;28800 B12\
    480.86;32982 B12480.87;30104 B12480.88;34235 B12480.89;37399 B12480.140;39634 B12480.91;37713 \
    B12480.92;40218 B12480.93;41039 B12480.94;41309 B12480.95;41378 B12480.141;41999 B12480.142;42\
    166 B12480.98;42421 B12480.99;42531 B12480.100;42755 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-266315) 4194304, degreeTerms% "10516 1;1052\
    1 -1;19186 -1;20517 -1;21158 -1;21317 -1;27916 -1;29433 -1;31788 -1;31947 -1;28020 -1;3005\
    6 -1;33501 -1;34148 -1;35808 -1;37673 -1;39960 -1;40132 -1;32732 -1;32982 -1;33956 -1;3423\
    5 -1;39283 -1;39634 -1;40022 -1;40218 -1;41165 -1;41309 -1;41949 -1;41999 -1;42356 -1;4242\
    1 -1;42635 -1;42755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10521 B12480.69;19186 B12480.102;20517 B12480.71;21158 B12480.103;21317 B12480.73;27916 B12480\
    .104;29433 B12480.75;31788 B12480.105;31947 B12480.77;28020 B12480.106;30056 B12480.79;33501 B\
    12480.107;34148 B12480.81;35808 B12480.108;37673 B12480.83;39960 B12480.109;40132 B12480.85;32\
    732 B12480.110;32982 B12480.87;33956 B12480.111;34235 B12480.89;39283 B12480.112;39634 B12480.\
    91;40022 B12480.113;40218 B12480.93;41165 B12480.133;41309 B12480.95;41949 B12480.134;41999 B1\
    2480.142;42356 B12480.116;42421 B12480.99;42635 B12480.117;42755 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-104205) 4194304, degreeTerms% "10516 1;1052\
    0 -1;19619 -1;20563 -1;21158 -1;21317 -1;29007 -1;29508 -1;31788 -1;31947 -1;32670 -1;3292\
    7 -1;33501 -1;34148 -1;39208 -1;39546 -1;39960 -1;40132 -1;29363 -1;30104 -1;33956 -1;3423\
    5 -1;37606 -1;37713 -1;40022 -1;40218 -1;41223 -1;41378 -1;41949 -1;41999 -1;42474 -1;4253\
    1 -1;42635 -1;42755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10520 B12480.69;19619 B12480.118;20563 B12480.72;21158 B12480.103;21317 B12480.73;29007 B12480\
    .145;29508 B12480.76;31788 B12480.105;31947 B12480.77;32670 B12480.120;32927 B12480.80;33501 B\
    12480.107;34148 B12480.81;39208 B12480.121;39546 B12480.84;39960 B12480.109;40132 B12480.85;29\
    363 B12480.122;30104 B12480.88;33956 B12480.111;34235 B12480.89;37606 B12480.146;37713 B12480.\
    92;40022 B12480.113;40218 B12480.93;41223 B12480.124;41378 B12480.141;41949 B12480.134;41999 B\
    12480.142;42474 B12480.125;42531 B12480.100;42635 B12480.117;42755 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-221771) 33554432, degreeTerms% "10516 1;10519 -\
    1;25785 -1;27342 -1;27916 -1;29433 -1;29007 -1;29508 -1;31788 -1;31947 -1;33173 -1;37335 -1;35\
    808 -1;37673 -1;39208 -1;39546 -1;39960 -1;40132 -1;37092 -1;37399 -1;39283 -1;39634 -1;37606 \
    -1;37713 -1;40022 -1;40218 -1;42103 -1;42166 -1;42356 -1;42421 -1;42474 -1;42531 -1;42635 -1;4\
    2755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10519 B12480.69;25785 B12480.126;27342 B12480.139;27916 B12480.104;29433 B12480.75;29007 B1248\
    0.145;29508 B12480.76;31788 B12480.105;31947 B12480.77;33173 B12480.127;37335 B12480.82;35808 \
    B12480.108;37673 B12480.83;39208 B12480.121;39546 B12480.84;39960 B12480.109;40132 B12480.85;3\
    7092 B12480.138;37399 B12480.140;39283 B12480.112;39634 B12480.91;37606 B12480.146;37713 B1248\
    0.92;40022 B12480.113;40218 B12480.93;42103 B12480.137;42166 B12480.98;42356 B12480.116;42421 \
    B12480.99;42474 B12480.125;42531 B12480.100;42635 B12480.117;42755 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-420231) 33554432, degreeTerms% "10516 1;10518 -\
    1;26648 -1;28617 -1;28020 -1;30056 -1;32670 -1;32927 -1;33501 -1;34148 -1;33173 -1;37335 -1;35\
    808 -1;37673 -1;39208 -1;39546 -1;39960 -1;40132 -1;39187 -1;41039 -1;41165 -1;41309 -1;41223 \
    -1;41378 -1;41949 -1;41999 -1;42103 -1;42166 -1;42356 -1;42421 -1;42474 -1;42531 -1;42635 -1;4\
    2755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10518 B12480.69;26648 B12480.130;28617 B12480.78;28020 B12480.106;30056 B12480.79;32670 B12480\
    .120;32927 B12480.80;33501 B12480.107;34148 B12480.81;33173 B12480.127;37335 B12480.82;35808 B\
    12480.108;37673 B12480.83;39208 B12480.121;39546 B12480.84;39960 B12480.109;40132 B12480.85;39\
    187 B12480.131;41039 B12480.94;41165 B12480.133;41309 B12480.95;41223 B12480.124;41378 B12480.\
    141;41949 B12480.134;41999 B12480.142;42103 B12480.137;42166 B12480.98;42356 B12480.116;42421 \
    B12480.99;42474 B12480.125;42531 B12480.100;42635 B12480.117;42755 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-182007) 8388608, degreeTerms% "10516 1;10517 -\
    1;28157 -1;28800 -1;32732 -1;32982 -1;29363 -1;30104 -1;33956 -1;34235 -1;37092 -1;37399 -1;39\
    283 -1;39634 -1;37606 -1;37713 -1;40022 -1;40218 -1;39187 -1;41039 -1;41165 -1;41309 -1;41223 \
    -1;41378 -1;41949 -1;41999 -1;42103 -1;42166 -1;42356 -1;42421 -1;42474 -1;42531 -1;42635 -1;4\
    2755 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10517 B12480.69;28157 B12480.132;28800 B12480.86;32732 B12480.110;32982 B12480.87;29363 B12480\
    .122;30104 B12480.88;33956 B12480.111;34235 B12480.89;37092 B12480.138;37399 B12480.140;39283 \
    B12480.112;39634 B12480.91;37606 B12480.146;37713 B12480.92;40022 B12480.113;40218 B12480.93;3\
    9187 B12480.131;41039 B12480.94;41165 B12480.133;41309 B12480.95;41223 B12480.124;41378 B12480\
    .141;41949 B12480.134;41999 B12480.142;42103 B12480.137;42166 B12480.98;42356 B12480.116;4242\
    1 B12480.99;42474 B12480.125;42531 B12480.100;42635 B12480.117;42755 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-266727) 4194304, degreeTerms% "10523 1;10529 -\
    1;18754 -1;20518 -1;20564 -1;21319 -1;27346 -1;29434 -1;29510 -1;31949 -1;28615 -1;30055 -1;32\
    926 -1;34147 -1;37337 -1;37674 -1;39547 -1;40133 -1;28801 -1;32983 -1;30105 -1;34236 -1;37401 \
    -1;39635 -1;37714 -1;40219 -1;41038 -1;41308 -1;41379 -1;42000 -1;42167 -1;42422 -1;42532 -1;4\
    2756 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10529 B12480.69;18754 B12480.70;20518 B12480.71;20564 B12480.72;21319 B12480.73;27346 B12480.1\
    39;29434 B12480.75;29510 B12480.76;31949 B12480.77;28615 B12480.78;30055 B12480.79;32926 B1248\
    0.80;34147 B12480.81;37337 B12480.82;37674 B12480.83;39547 B12480.84;40133 B12480.85;28801 B12\
    480.86;32983 B12480.87;30105 B12480.88;34236 B12480.89;37401 B12480.140;39635 B12480.91;37714 \
    B12480.92;40219 B12480.93;41038 B12480.94;41308 B12480.95;41379 B12480.141;42000 B12480.142;42\
    167 B12480.98;42422 B12480.99;42532 B12480.100;42756 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4772135) 67108864, degreeTerms% "10523 1;1\
    0528 -1;19187 -1;20518 -1;21159 -1;21319 -1;27918 -1;29434 -1;31790 -1;31949 -1;28018 -1;3\
    0055 -1;33499 -1;34147 -1;35810 -1;37674 -1;39961 -1;40133 -1;32733 -1;32983 -1;33957 -1;3\
    4236 -1;39284 -1;39635 -1;40023 -1;40219 -1;41164 -1;41308 -1;41948 -1;42000 -1;42357 -1;4\
    2422 -1;42636 -1;42756 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10528 B12480.69;19187 B12480.102;20518 B12480.71;21159 B12480.103;21319 B12480.73;27918 B12480\
    .104;29434 B12480.75;31790 B12480.105;31949 B12480.77;28018 B12480.106;30055 B12480.79;33499 B\
    12480.107;34147 B12480.81;35810 B12480.108;37674 B12480.83;39961 B12480.109;40133 B12480.85;32\
    733 B12480.110;32983 B12480.87;33957 B12480.111;34236 B12480.89;39284 B12480.112;39635 B12480.\
    91;40023 B12480.113;40219 B12480.93;41164 B12480.133;41308 B12480.95;41948 B12480.134;42000 B1\
    2480.142;42357 B12480.116;42422 B12480.99;42636 B12480.117;42756 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3693061) 67108864, degreeTerms% "10523 1;1\
    0527 -1;19627 -1;20564 -1;21159 -1;21319 -1;29019 -1;29510 -1;31790 -1;31949 -1;32668 -1;3\
    2926 -1;33499 -1;34147 -1;39209 -1;39547 -1;39961 -1;40133 -1;29380 -1;30105 -1;33957 -1;3\
    4236 -1;37619 -1;37714 -1;40023 -1;40219 -1;41222 -1;41379 -1;41948 -1;42000 -1;42475 -1;4\
    2532 -1;42636 -1;42756 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10527 B12480.69;19627 B12480.118;20564 B12480.72;21159 B12480.103;21319 B12480.73;29019 B12480\
    .119;29510 B12480.76;31790 B12480.105;31949 B12480.77;32668 B12480.120;32926 B12480.80;33499 B\
    12480.107;34147 B12480.81;39209 B12480.121;39547 B12480.84;39961 B12480.109;40133 B12480.85;29\
    380 B12480.122;30105 B12480.88;33957 B12480.111;34236 B12480.89;37619 B12480.123;37714 B12480.\
    92;40023 B12480.113;40219 B12480.93;41222 B12480.124;41379 B12480.141;41948 B12480.134;42000 B\
    12480.142;42475 B12480.125;42532 B12480.100;42636 B12480.117;42756 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (280919) 67108864, degreeTerms% "10523 1;10526 -\
    1;25792 -1;27346 -1;27918 -1;29434 -1;29019 -1;29510 -1;31790 -1;31949 -1;33176 -1;37337 -1;35\
    810 -1;37674 -1;39209 -1;39547 -1;39961 -1;40133 -1;37096 -1;37401 -1;39284 -1;39635 -1;37619 \
    -1;37714 -1;40023 -1;40219 -1;42105 -1;42167 -1;42357 -1;42422 -1;42475 -1;42532 -1;42636 -1;4\
    2756 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10526 B12480.69;25792 B12480.126;27346 B12480.139;27918 B12480.104;29434 B12480.75;29019 B1248\
    0.119;29510 B12480.76;31790 B12480.105;31949 B12480.77;33176 B12480.127;37337 B12480.82;35810 \
    B12480.108;37674 B12480.83;39209 B12480.121;39547 B12480.84;39961 B12480.109;40133 B12480.85;3\
    7096 B12480.128;37401 B12480.140;39284 B12480.112;39635 B12480.91;37619 B12480.123;37714 B1248\
    0.92;40023 B12480.113;40219 B12480.93;42105 B12480.137;42167 B12480.98;42357 B12480.116;42422 \
    B12480.99;42475 B12480.125;42532 B12480.100;42636 B12480.117;42756 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1189575) 67108864, degreeTerms% "10523 1;1\
    0525 -1;26613 -1;28615 -1;28018 -1;30055 -1;32668 -1;32926 -1;33499 -1;34147 -1;33176 -1;3\
    7337 -1;35810 -1;37674 -1;39209 -1;39547 -1;39961 -1;40133 -1;39142 -1;41038 -1;41164 -1;4\
    1308 -1;41222 -1;41379 -1;41948 -1;42000 -1;42105 -1;42167 -1;42357 -1;42422 -1;42475 -1;4\
    2532 -1;42636 -1;42756 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10525 B12480.69;26613 B12480.130;28615 B12480.78;28018 B12480.106;30055 B12480.79;32668 B12480\
    .120;32926 B12480.80;33499 B12480.107;34147 B12480.81;33176 B12480.127;37337 B12480.82;35810 B\
    12480.108;37674 B12480.83;39209 B12480.121;39547 B12480.84;39961 B12480.109;40133 B12480.85;39\
    142 B12480.131;41038 B12480.94;41164 B12480.133;41308 B12480.95;41222 B12480.124;41379 B12480.\
    141;41948 B12480.134;42000 B12480.142;42105 B12480.137;42167 B12480.98;42357 B12480.116;42422 \
    B12480.99;42475 B12480.125;42532 B12480.100;42636 B12480.117;42756 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12592


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1730797) 67108864, degreeTerms% "10523 1;10\
    524 -1;28158 -1;28801 -1;32733 -1;32983 -1;29380 -1;30105 -1;33957 -1;34236 -1;37096 -1;37\
    401 -1;39284 -1;39635 -1;37619 -1;37714 -1;40023 -1;40219 -1;39142 -1;41038 -1;41164 -1;41\
    308 -1;41222 -1;41379 -1;41948 -1;42000 -1;42105 -1;42167 -1;42357 -1;42422 -1;42475 -1;42\
    532 -1;42636 -1;42756 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10524 B12480.69;28158 B12480.132;28801 B12480.86;32733 B12480.110;32983 B12480.87;29380 B12480\
    .122;30105 B12480.88;33957 B12480.111;34236 B12480.89;37096 B12480.128;37401 B12480.140;39284 \
    B12480.112;39635 B12480.91;37619 B12480.123;37714 B12480.92;40023 B12480.113;40219 B12480.93;3\
    9142 B12480.131;41038 B12480.94;41164 B12480.133;41308 B12480.95;41222 B12480.124;41379 B12480\
    .141;41948 B12480.134;42000 B12480.142;42105 B12480.137;42167 B12480.98;42357 B12480.116;4242\
    2 B12480.99;42475 B12480.125;42532 B12480.100;42636 B12480.117;42756 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1042947) 33554432, degreeTerms% "10530 1;10\
    536 -1;18755 -1;20519 -1;20574 -1;21320 -1;27347 -1;29446 -1;29533 -1;31951 -1;28599 -1;30\
    031 -1;32910 -1;34129 -1;37339 -1;37675 -1;39550 -1;40134 -1;28813 -1;32987 -1;30109 -1;34\
    241 -1;37416 -1;39651 -1;37724 -1;40231 -1;41015 -1;41289 -1;41374 -1;41989 -1;42168 -1;42\
    423 -1;42544 -1;42757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10536 B12480.69;18755 B12480.70;20519 B12480.71;20574 B12480.72;21320 B12480.73;27347 B12480.7\
    4;29446 B12480.75;29533 B12480.76;31951 B12480.77;28599 B12480.78;30031 B12480.79;32910 B12480\
    .80;34129 B12480.81;37339 B12480.82;37675 B12480.83;39550 B12480.84;40134 B12480.85;28813 B124\
    80.86;32987 B12480.87;30109 B12480.88;34241 B12480.89;37416 B12480.90;39651 B12480.91;37724 B1\
    2480.92;40231 B12480.93;41015 B12480.94;41289 B12480.95;41374 B12480.96;41989 B12480.97;42168 \
    B12480.98;42423 B12480.99;42544 B12480.100;42757 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2019063) 67108864, degreeTerms% "10530 1;10\
    535 -1;19188 -1;20519 -1;21161 -1;21320 -1;27919 -1;29446 -1;31792 -1;31951 -1;28010 -1;30\
    031 -1;33490 -1;34129 -1;35818 -1;37675 -1;39962 -1;40134 -1;32738 -1;32987 -1;33962 -1;34\
    241 -1;39300 -1;39651 -1;40040 -1;40231 -1;41150 -1;41289 -1;41932 -1;41989 -1;42358 -1;42\
    423 -1;42637 -1;42757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10535 B12480.69;19188 B12480.102;20519 B12480.71;21161 B12480.103;21320 B12480.73;27919 B12480\
    .104;29446 B12480.75;31792 B12480.105;31951 B12480.77;28010 B12480.106;30031 B12480.79;33490 B\
    12480.107;34129 B12480.81;35818 B12480.108;37675 B12480.83;39962 B12480.109;40134 B12480.85;32\
    738 B12480.110;32987 B12480.87;33962 B12480.111;34241 B12480.89;39300 B12480.112;39651 B12480.\
    91;40040 B12480.113;40231 B12480.93;41150 B12480.114;41289 B12480.95;41932 B12480.115;41989 B1\
    2480.97;42358 B12480.116;42423 B12480.99;42637 B12480.117;42757 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-174525) 16777216, degreeTerms% "10530 1;10534 -\
    1;19654 -1;20574 -1;21161 -1;21320 -1;29030 -1;29533 -1;31792 -1;31951 -1;32653 -1;32910 -1;33\
    490 -1;34129 -1;39212 -1;39550 -1;39962 -1;40134 -1;29403 -1;30109 -1;33962 -1;34241 -1;37632 \
    -1;37724 -1;40040 -1;40231 -1;41209 -1;41374 -1;41932 -1;41989 -1;42487 -1;42544 -1;42637 -1;4\
    2757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10534 B12480.69;19654 B12480.118;20574 B12480.72;21161 B12480.103;21320 B12480.73;29030 B12480\
    .119;29533 B12480.76;31792 B12480.105;31951 B12480.77;32653 B12480.120;32910 B12480.80;33490 B\
    12480.107;34129 B12480.81;39212 B12480.121;39550 B12480.84;39962 B12480.109;40134 B12480.85;29\
    403 B12480.122;30109 B12480.88;33962 B12480.111;34241 B12480.89;37632 B12480.123;37724 B12480.\
    92;40040 B12480.113;40231 B12480.93;41209 B12480.124;41374 B12480.96;41932 B12480.115;41989 B1\
    2480.97;42487 B12480.125;42544 B12480.100;42637 B12480.117;42757 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1259937) 33554432, degreeTerms% "10530 1;10\
    533 -1;25823 -1;27347 -1;27919 -1;29446 -1;29030 -1;29533 -1;31792 -1;31951 -1;33199 -1;37\
    339 -1;35818 -1;37675 -1;39212 -1;39550 -1;39962 -1;40134 -1;37115 -1;37416 -1;39300 -1;39\
    651 -1;37632 -1;37724 -1;40040 -1;40231 -1;42107 -1;42168 -1;42358 -1;42423 -1;42487 -1;42\
    544 -1;42637 -1;42757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10533 B12480.69;25823 B12480.126;27347 B12480.74;27919 B12480.104;29446 B12480.75;29030 B12480\
    .119;29533 B12480.76;31792 B12480.105;31951 B12480.77;33199 B12480.127;37339 B12480.82;35818 B\
    12480.108;37675 B12480.83;39212 B12480.121;39550 B12480.84;39962 B12480.109;40134 B12480.85;37\
    115 B12480.128;37416 B12480.90;39300 B12480.112;39651 B12480.91;37632 B12480.123;37724 B12480.\
    92;40040 B12480.113;40231 B12480.93;42107 B12480.129;42168 B12480.98;42358 B12480.116;42423 B1\
    2480.99;42487 B12480.125;42544 B12480.100;42637 B12480.117;42757 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-653625) 33554432, degreeTerms% "10530 1;10532 -\
    1;26597 -1;28599 -1;28010 -1;30031 -1;32653 -1;32910 -1;33490 -1;34129 -1;33199 -1;37339 -1;35\
    818 -1;37675 -1;39212 -1;39550 -1;39962 -1;40134 -1;39123 -1;41015 -1;41150 -1;41289 -1;41209 \
    -1;41374 -1;41932 -1;41989 -1;42107 -1;42168 -1;42358 -1;42423 -1;42487 -1;42544 -1;42637 -1;4\
    2757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10532 B12480.69;26597 B12480.130;28599 B12480.78;28010 B12480.106;30031 B12480.79;32653 B12480\
    .120;32910 B12480.80;33490 B12480.107;34129 B12480.81;33199 B12480.127;37339 B12480.82;35818 B\
    12480.108;37675 B12480.83;39212 B12480.121;39550 B12480.84;39962 B12480.109;40134 B12480.85;39\
    123 B12480.131;41015 B12480.94;41150 B12480.114;41289 B12480.95;41209 B12480.124;41374 B12480.\
    96;41932 B12480.115;41989 B12480.97;42107 B12480.129;42168 B12480.98;42358 B12480.116;42423 B1\
    2480.99;42487 B12480.125;42544 B12480.100;42637 B12480.117;42757 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-72675) 8388608, degreeTerms% "10530 1;1053\
    1 -1;28162 -1;28813 -1;32738 -1;32987 -1;29403 -1;30109 -1;33962 -1;34241 -1;37115 -1;3741\
    6 -1;39300 -1;39651 -1;37632 -1;37724 -1;40040 -1;40231 -1;39123 -1;41015 -1;41150 -1;4128\
    9 -1;41209 -1;41374 -1;41932 -1;41989 -1;42107 -1;42168 -1;42358 -1;42423 -1;42487 -1;4254\
    4 -1;42637 -1;42757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10531 B12480.69;28162 B12480.132;28813 B12480.86;32738 B12480.110;32987 B12480.87;29403 B12480\
    .122;30109 B12480.88;33962 B12480.111;34241 B12480.89;37115 B12480.128;37416 B12480.90;39300 B\
    12480.112;39651 B12480.91;37632 B12480.123;37724 B12480.92;40040 B12480.113;40231 B12480.93;39\
    123 B12480.131;41015 B12480.94;41150 B12480.114;41289 B12480.95;41209 B12480.124;41374 B12480.\
    96;41932 B12480.115;41989 B12480.97;42107 B12480.129;42168 B12480.98;42358 B12480.116;42423 B1\
    2480.99;42487 B12480.125;42544 B12480.100;42637 B12480.117;42757 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (256635) 16777216, degreeTerms% "10537 1;1054\
    3 -1;18756 -1;20520 -1;20568 -1;21321 -1;27348 -1;29447 -1;29525 -1;31952 -1;28602 -1;3003\
    4 -1;32913 -1;34131 -1;37341 -1;37676 -1;39551 -1;40135 -1;28779 -1;32971 -1;30082 -1;3422\
    2 -1;37408 -1;39642 -1;37718 -1;40224 -1;41016 -1;41291 -1;41369 -1;41991 -1;42169 -1;4242\
    4 -1;42536 -1;42758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10543 B12480.69;18756 B12480.70;20520 B12480.71;20568 B12480.72;21321 B12480.73;27348 B12480.1\
    39;29447 B12480.75;29525 B12480.76;31952 B12480.77;28602 B12480.78;30034 B12480.79;32913 B1248\
    0.80;34131 B12480.81;37341 B12480.82;37676 B12480.83;39551 B12480.84;40135 B12480.85;28779 B12\
    480.86;32971 B12480.87;30082 B12480.88;34222 B12480.89;37408 B12480.140;39642 B12480.91;37718 \
    B12480.92;40224 B12480.93;41016 B12480.94;41291 B12480.95;41369 B12480.96;41991 B12480.97;4216\
    9 B12480.98;42424 B12480.99;42536 B12480.100;42758 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-73655) 16777216, degreeTerms% "10537 1;1054\
    2 -1;19189 -1;20520 -1;21162 -1;21321 -1;27920 -1;29447 -1;31793 -1;31952 -1;28012 -1;3003\
    4 -1;33492 -1;34131 -1;35820 -1;37676 -1;39963 -1;40135 -1;32721 -1;32971 -1;33946 -1;3422\
    2 -1;39291 -1;39642 -1;40030 -1;40224 -1;41151 -1;41291 -1;41933 -1;41991 -1;42359 -1;4242\
    4 -1;42638 -1;42758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10542 B12480.69;19189 B12480.102;20520 B12480.71;21162 B12480.103;21321 B12480.73;27920 B12480\
    .104;29447 B12480.75;31793 B12480.105;31952 B12480.77;28012 B12480.106;30034 B12480.79;33492 B\
    12480.107;34131 B12480.81;35820 B12480.108;37676 B12480.83;39963 B12480.109;40135 B12480.85;32\
    721 B12480.110;32971 B12480.87;33946 B12480.111;34222 B12480.89;39291 B12480.112;39642 B12480.\
    91;40030 B12480.113;40224 B12480.93;41151 B12480.114;41291 B12480.95;41933 B12480.115;41991 B1\
    2480.97;42359 B12480.116;42424 B12480.99;42638 B12480.117;42758 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-899951) 67108864, degreeTerms% "10537 1;10541 -\
    1;19651 -1;20568 -1;21162 -1;21321 -1;29024 -1;29525 -1;31793 -1;31952 -1;32655 -1;32913 -1;33\
    492 -1;34131 -1;39213 -1;39551 -1;39963 -1;40135 -1;29388 -1;30082 -1;33946 -1;34222 -1;37625 \
    -1;37718 -1;40030 -1;40224 -1;41199 -1;41369 -1;41933 -1;41991 -1;42479 -1;42536 -1;42638 -1;4\
    2758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10541 B12480.69;19651 B12480.118;20568 B12480.72;21162 B12480.103;21321 B12480.73;29024 B12480\
    .119;29525 B12480.76;31793 B12480.105;31952 B12480.77;32655 B12480.120;32913 B12480.80;33492 B\
    12480.107;34131 B12480.81;39213 B12480.121;39551 B12480.84;39963 B12480.109;40135 B12480.85;29\
    388 B12480.122;30082 B12480.88;33946 B12480.111;34222 B12480.89;37625 B12480.123;37718 B12480.\
    92;40030 B12480.113;40224 B12480.93;41199 B12480.124;41369 B12480.96;41933 B12480.115;41991 B1\
    2480.97;42479 B12480.125;42536 B12480.100;42638 B12480.117;42758 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1187683) 67108864, degreeTerms% "10537 1;1\
    0540 -1;25824 -1;27348 -1;27920 -1;29447 -1;29024 -1;29525 -1;31793 -1;31952 -1;33205 -1;3\
    7341 -1;35820 -1;37676 -1;39213 -1;39551 -1;39963 -1;40135 -1;37099 -1;37408 -1;39291 -1;3\
    9642 -1;37625 -1;37718 -1;40030 -1;40224 -1;42108 -1;42169 -1;42359 -1;42424 -1;42479 -1;4\
    2536 -1;42638 -1;42758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10540 B12480.69;25824 B12480.126;27348 B12480.139;27920 B12480.104;29447 B12480.75;29024 B1248\
    0.119;29525 B12480.76;31793 B12480.105;31952 B12480.77;33205 B12480.127;37341 B12480.82;35820 \
    B12480.108;37676 B12480.83;39213 B12480.121;39551 B12480.84;39963 B12480.109;40135 B12480.85;3\
    7099 B12480.128;37408 B12480.140;39291 B12480.112;39642 B12480.91;37625 B12480.123;37718 B1248\
    0.92;40030 B12480.113;40224 B12480.93;42108 B12480.129;42169 B12480.98;42359 B12480.116;42424 \
    B12480.99;42479 B12480.125;42536 B12480.100;42638 B12480.117;42758 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-264673) 16777216, degreeTerms% "10537 1;10\
    539 -1;26605 -1;28602 -1;28012 -1;30034 -1;32655 -1;32913 -1;33492 -1;34131 -1;33205 -1;37\
    341 -1;35820 -1;37676 -1;39213 -1;39551 -1;39963 -1;40135 -1;39127 -1;41016 -1;41151 -1;41\
    291 -1;41199 -1;41369 -1;41933 -1;41991 -1;42108 -1;42169 -1;42359 -1;42424 -1;42479 -1;42\
    536 -1;42638 -1;42758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10539 B12480.69;26605 B12480.130;28602 B12480.78;28012 B12480.106;30034 B12480.79;32655 B12480\
    .120;32913 B12480.80;33492 B12480.107;34131 B12480.81;33205 B12480.127;37341 B12480.82;35820 B\
    12480.108;37676 B12480.83;39213 B12480.121;39551 B12480.84;39963 B12480.109;40135 B12480.85;39\
    127 B12480.131;41016 B12480.94;41151 B12480.114;41291 B12480.95;41199 B12480.124;41369 B12480.\
    96;41933 B12480.115;41991 B12480.97;42108 B12480.129;42169 B12480.98;42359 B12480.116;42424 B1\
    2480.99;42479 B12480.125;42536 B12480.100;42638 B12480.117;42758 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2864883) 67108864, degreeTerms% "10537 1;1\
    0538 -1;28138 -1;28779 -1;32721 -1;32971 -1;29388 -1;30082 -1;33946 -1;34222 -1;37099 -1;3\
    7408 -1;39291 -1;39642 -1;37625 -1;37718 -1;40030 -1;40224 -1;39127 -1;41016 -1;41151 -1;4\
    1291 -1;41199 -1;41369 -1;41933 -1;41991 -1;42108 -1;42169 -1;42359 -1;42424 -1;42479 -1;4\
    2536 -1;42638 -1;42758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10538 B12480.69;28138 B12480.132;28779 B12480.86;32721 B12480.110;32971 B12480.87;29388 B12480\
    .122;30082 B12480.88;33946 B12480.111;34222 B12480.89;37099 B12480.128;37408 B12480.140;39291 \
    B12480.112;39642 B12480.91;37625 B12480.123;37718 B12480.92;40030 B12480.113;40224 B12480.93;3\
    9127 B12480.131;41016 B12480.94;41151 B12480.114;41291 B12480.95;41199 B12480.124;41369 B12480\
    .96;41933 B12480.115;41991 B12480.97;42108 B12480.129;42169 B12480.98;42359 B12480.116;42424 B\
    12480.99;42479 B12480.125;42536 B12480.100;42638 B12480.117;42758 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (150007) 67108864, degreeTerms% "10544 1;10550 -\
    1;18758 -1;20521 -1;20576 -1;21322 -1;27350 -1;29448 -1;29534 -1;31953 -1;28603 -1;30035 -1;32\
    914 -1;34132 -1;37343 -1;37677 -1;39552 -1;40137 -1;28814 -1;32988 -1;30110 -1;34242 -1;37417 \
    -1;39652 -1;37725 -1;40232 -1;41018 -1;41293 -1;41376 -1;41993 -1;42173 -1;42427 -1;42546 -1;4\
    2759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10550 B12480.69;18758 B12480.70;20521 B12480.71;20576 B12480.72;21322 B12480.73;27350 B12480.7\
    4;29448 B12480.75;29534 B12480.76;31953 B12480.77;28603 B12480.78;30035 B12480.79;32914 B12480\
    .80;34132 B12480.81;37343 B12480.82;37677 B12480.83;39552 B12480.84;40137 B12480.85;28814 B124\
    80.86;32988 B12480.87;30110 B12480.88;34242 B12480.89;37417 B12480.90;39652 B12480.91;37725 B1\
    2480.92;40232 B12480.93;41018 B12480.94;41293 B12480.95;41376 B12480.96;41993 B12480.97;42173 \
    B12480.98;42427 B12480.99;42546 B12480.100;42759 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-902173) 33554432, degreeTerms% "10544 1;10\
    549 -1;19158 -1;20521 -1;21140 -1;21322 -1;27893 -1;29448 -1;31794 -1;31953 -1;27980 -1;30\
    035 -1;33456 -1;34132 -1;35803 -1;37677 -1;39964 -1;40137 -1;32739 -1;32988 -1;33939 -1;34\
    242 -1;39301 -1;39652 -1;40041 -1;40232 -1;41152 -1;41293 -1;41934 -1;41993 -1;42362 -1;42\
    427 -1;42639 -1;42759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10549 B12480.69;19158 B12480.102;20521 B12480.71;21140 B12480.143;21322 B12480.73;27893 B12480\
    .104;29448 B12480.75;31794 B12480.105;31953 B12480.77;27980 B12480.106;30035 B12480.79;33456 B\
    12480.107;34132 B12480.81;35803 B12480.108;37677 B12480.83;39964 B12480.109;40137 B12480.85;32\
    739 B12480.110;32988 B12480.87;33939 B12480.144;34242 B12480.89;39301 B12480.112;39652 B12480.\
    91;40041 B12480.113;40232 B12480.93;41152 B12480.114;41293 B12480.95;41934 B12480.115;41993 B1\
    2480.97;42362 B12480.116;42427 B12480.99;42639 B12480.117;42759 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (157453) 67108864, degreeTerms% "10544 1;10548 -\
    1;19612 -1;20576 -1;21140 -1;21322 -1;29019 -1;29534 -1;31794 -1;31953 -1;32656 -1;32914 -1;33\
    456 -1;34132 -1;39214 -1;39552 -1;39964 -1;40137 -1;29354 -1;30110 -1;33939 -1;34242 -1;37619 \
    -1;37725 -1;40041 -1;40232 -1;41211 -1;41376 -1;41934 -1;41993 -1;42489 -1;42546 -1;42639 -1;4\
    2759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10548 B12480.69;19612 B12480.118;20576 B12480.72;21140 B12480.143;21322 B12480.73;29019 B12480\
    .145;29534 B12480.76;31794 B12480.105;31953 B12480.77;32656 B12480.120;32914 B12480.80;33456 B\
    12480.107;34132 B12480.81;39214 B12480.121;39552 B12480.84;39964 B12480.109;40137 B12480.85;29\
    354 B12480.122;30110 B12480.88;33939 B12480.144;34242 B12480.89;37619 B12480.146;37725 B12480.\
    92;40041 B12480.113;40232 B12480.93;41211 B12480.124;41376 B12480.96;41934 B12480.115;41993 B1\
    2480.97;42489 B12480.125;42546 B12480.100;42639 B12480.117;42759 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12592
end
end

/- ENReplay.Batches.Degree.B0197 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12608


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-940819) 67108864, degreeTerms% "10544 1;10547 -\
    1;25825 -1;27350 -1;27893 -1;29448 -1;29019 -1;29534 -1;31794 -1;31953 -1;33204 -1;37343 -1;35\
    803 -1;37677 -1;39214 -1;39552 -1;39964 -1;40137 -1;37116 -1;37417 -1;39301 -1;39652 -1;37619 \
    -1;37725 -1;40041 -1;40232 -1;42112 -1;42173 -1;42362 -1;42427 -1;42489 -1;42546 -1;42639 -1;4\
    2759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10547 B12480.69;25825 B12480.126;27350 B12480.74;27893 B12480.104;29448 B12480.75;29019 B12480\
    .145;29534 B12480.76;31794 B12480.105;31953 B12480.77;33204 B12480.127;37343 B12480.82;35803 B\
    12480.108;37677 B12480.83;39214 B12480.121;39552 B12480.84;39964 B12480.109;40137 B12480.85;37\
    116 B12480.128;37417 B12480.90;39301 B12480.112;39652 B12480.91;37619 B12480.146;37725 B12480.\
    92;40041 B12480.113;40232 B12480.93;42112 B12480.129;42173 B12480.98;42362 B12480.116;42427 B1\
    2480.99;42489 B12480.125;42546 B12480.100;42639 B12480.117;42759 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1133955) 67108864, degreeTerms% "10544 1;10546 -\
    1;26602 -1;28603 -1;27980 -1;30035 -1;32656 -1;32914 -1;33456 -1;34132 -1;33204 -1;37343 -1;35\
    803 -1;37677 -1;39214 -1;39552 -1;39964 -1;40137 -1;39131 -1;41018 -1;41152 -1;41293 -1;41211 \
    -1;41376 -1;41934 -1;41993 -1;42112 -1;42173 -1;42362 -1;42427 -1;42489 -1;42546 -1;42639 -1;4\
    2759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10546 B12480.69;26602 B12480.130;28603 B12480.78;27980 B12480.106;30035 B12480.79;32656 B12480\
    .120;32914 B12480.80;33456 B12480.107;34132 B12480.81;33204 B12480.127;37343 B12480.82;35803 B\
    12480.108;37677 B12480.83;39214 B12480.121;39552 B12480.84;39964 B12480.109;40137 B12480.85;39\
    131 B12480.131;41018 B12480.94;41152 B12480.114;41293 B12480.95;41211 B12480.124;41376 B12480.\
    96;41934 B12480.115;41993 B12480.97;42112 B12480.129;42173 B12480.98;42362 B12480.116;42427 B1\
    2480.99;42489 B12480.125;42546 B12480.100;42639 B12480.117;42759 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (327197) 33554432, degreeTerms% "10544 1;1054\
    5 -1;28163 -1;28814 -1;32739 -1;32988 -1;29354 -1;30110 -1;33939 -1;34242 -1;37116 -1;3741\
    7 -1;39301 -1;39652 -1;37619 -1;37725 -1;40041 -1;40232 -1;39131 -1;41018 -1;41152 -1;4129\
    3 -1;41211 -1;41376 -1;41934 -1;41993 -1;42112 -1;42173 -1;42362 -1;42427 -1;42489 -1;4254\
    6 -1;42639 -1;42759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10545 B12480.69;28163 B12480.132;28814 B12480.86;32739 B12480.110;32988 B12480.87;29354 B12480\
    .122;30110 B12480.88;33939 B12480.144;34242 B12480.89;37116 B12480.128;37417 B12480.90;39301 B\
    12480.112;39652 B12480.91;37619 B12480.146;37725 B12480.92;40041 B12480.113;40232 B12480.93;39\
    131 B12480.131;41018 B12480.94;41152 B12480.114;41293 B12480.95;41211 B12480.124;41376 B12480.\
    96;41934 B12480.115;41993 B12480.97;42112 B12480.129;42173 B12480.98;42362 B12480.116;42427 B1\
    2480.99;42489 B12480.125;42546 B12480.100;42639 B12480.117;42759 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10551 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1359727) 67108864, degreeTerms% "10551 1;10\
    557 -1;18759 -1;20522 -1;20580 -1;21323 -1;27349 -1;29449 -1;29538 -1;31954 -1;28604 -1;30\
    037 -1;32915 -1;34134 -1;37342 -1;37658 -1;39553 -1;40138 -1;28819 -1;32992 -1;30115 -1;34\
    248 -1;37419 -1;39656 -1;37728 -1;40236 -1;41020 -1;41294 -1;41381 -1;41994 -1;42174 -1;42\
    428 -1;42549 -1;42760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10557 B12480.69;18759 B12480.70;20522 B12480.71;20580 B12480.72;21323 B12480.73;27349 B12480.7\
    4;29449 B12480.75;29538 B12480.76;31954 B12480.77;28604 B12480.78;30037 B12480.79;32915 B12480\
    .80;34134 B12480.81;37342 B12480.82;37658 B12480.136;39553 B12480.84;40138 B12480.85;28819 B12\
    480.86;32992 B12480.87;30115 B12480.88;34248 B12480.89;37419 B12480.90;39656 B12480.91;37728 B\
    12480.92;40236 B12480.93;41020 B12480.94;41294 B12480.95;41381 B12480.96;41994 B12480.97;4217\
    4 B12480.98;42428 B12480.99;42549 B12480.100;42760 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10551 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-372423) 33554432, degreeTerms% "10551 1;10556 -\
    1;19166 -1;20522 -1;21145 -1;21323 -1;27884 -1;29449 -1;31795 -1;31954 -1;27989 -1;30037 -1;33\
    475 -1;34134 -1;35780 -1;37658 -1;39965 -1;40138 -1;32744 -1;32992 -1;33966 -1;34248 -1;39305 \
    -1;39656 -1;40046 -1;40236 -1;41153 -1;41294 -1;41935 -1;41994 -1;42363 -1;42428 -1;42640 -1;4\
    2760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10556 B12480.69;19166 B12480.102;20522 B12480.71;21145 B12480.103;21323 B12480.73;27884 B12480\
    .104;29449 B12480.75;31795 B12480.105;31954 B12480.77;27989 B12480.106;30037 B12480.79;33475 B\
    12480.107;34134 B12480.81;35780 B12480.108;37658 B12480.136;39965 B12480.109;40138 B12480.85;3\
    2744 B12480.110;32992 B12480.87;33966 B12480.111;34248 B12480.89;39305 B12480.112;39656 B12480\
    .91;40046 B12480.113;40236 B12480.93;41153 B12480.133;41294 B12480.95;41935 B12480.134;41994 B\
    12480.97;42363 B12480.116;42428 B12480.99;42640 B12480.117;42760 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10551 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (22097) 67108864, degreeTerms% "10551 1;1055\
    5 -1;19655 -1;20580 -1;21145 -1;21323 -1;29032 -1;29538 -1;31795 -1;31954 -1;32657 -1;3291\
    5 -1;33475 -1;34134 -1;39215 -1;39553 -1;39965 -1;40138 -1;29406 -1;30115 -1;33966 -1;3424\
    8 -1;37634 -1;37728 -1;40046 -1;40236 -1;41216 -1;41381 -1;41935 -1;41994 -1;42492 -1;4254\
    9 -1;42640 -1;42760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10555 B12480.69;19655 B12480.118;20580 B12480.72;21145 B12480.103;21323 B12480.73;29032 B12480\
    .119;29538 B12480.76;31795 B12480.105;31954 B12480.77;32657 B12480.120;32915 B12480.80;33475 B\
    12480.107;34134 B12480.81;39215 B12480.121;39553 B12480.84;39965 B12480.109;40138 B12480.85;29\
    406 B12480.122;30115 B12480.88;33966 B12480.111;34248 B12480.89;37634 B12480.123;37728 B12480.\
    92;40046 B12480.113;40236 B12480.93;41216 B12480.124;41381 B12480.96;41935 B12480.134;41994 B1\
    2480.97;42492 B12480.125;42549 B12480.100;42640 B12480.117;42760 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10551 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-674189) 67108864, degreeTerms% "10551 1;10554 -\
    1;25797 -1;27349 -1;27884 -1;29449 -1;29032 -1;29538 -1;31795 -1;31954 -1;33165 -1;37342 -1;35\
    780 -1;37658 -1;39215 -1;39553 -1;39965 -1;40138 -1;37112 -1;37419 -1;39305 -1;39656 -1;37634 \
    -1;37728 -1;40046 -1;40236 -1;42093 -1;42174 -1;42363 -1;42428 -1;42492 -1;42549 -1;42640 -1;4\
    2760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10554 B12480.69;25797 B12480.126;27349 B12480.74;27884 B12480.104;29449 B12480.75;29032 B12480\
    .119;29538 B12480.76;31795 B12480.105;31954 B12480.77;33165 B12480.127;37342 B12480.82;35780 B\
    12480.108;37658 B12480.136;39215 B12480.121;39553 B12480.84;39965 B12480.109;40138 B12480.85;3\
    7112 B12480.138;37419 B12480.90;39305 B12480.112;39656 B12480.91;37634 B12480.123;37728 B12480\
    .92;40046 B12480.113;40236 B12480.93;42093 B12480.137;42174 B12480.98;42363 B12480.116;42428 B\
    12480.99;42492 B12480.125;42549 B12480.100;42640 B12480.117;42760 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10551 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-243311) 33554432, degreeTerms% "10551 1;10553 -\
    1;26601 -1;28604 -1;27989 -1;30037 -1;32657 -1;32915 -1;33475 -1;34134 -1;33165 -1;37342 -1;35\
    780 -1;37658 -1;39215 -1;39553 -1;39965 -1;40138 -1;39129 -1;41020 -1;41153 -1;41294 -1;41216 \
    -1;41381 -1;41935 -1;41994 -1;42093 -1;42174 -1;42363 -1;42428 -1;42492 -1;42549 -1;42640 -1;4\
    2760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10553 B12480.69;26601 B12480.130;28604 B12480.78;27989 B12480.106;30037 B12480.79;32657 B12480\
    .120;32915 B12480.80;33475 B12480.107;34134 B12480.81;33165 B12480.127;37342 B12480.82;35780 B\
    12480.108;37658 B12480.136;39215 B12480.121;39553 B12480.84;39965 B12480.109;40138 B12480.85;3\
    9129 B12480.131;41020 B12480.94;41153 B12480.133;41294 B12480.95;41216 B12480.124;41381 B12480\
    .96;41935 B12480.134;41994 B12480.97;42093 B12480.137;42174 B12480.98;42363 B12480.116;42428 B\
    12480.99;42492 B12480.125;42549 B12480.100;42640 B12480.117;42760 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10551 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-75045) 33554432, degreeTerms% "10551 1;1055\
    2 -1;28168 -1;28819 -1;32744 -1;32992 -1;29406 -1;30115 -1;33966 -1;34248 -1;37112 -1;3741\
    9 -1;39305 -1;39656 -1;37634 -1;37728 -1;40046 -1;40236 -1;39129 -1;41020 -1;41153 -1;4129\
    4 -1;41216 -1;41381 -1;41935 -1;41994 -1;42093 -1;42174 -1;42363 -1;42428 -1;42492 -1;4254\
    9 -1;42640 -1;42760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10552 B12480.69;28168 B12480.132;28819 B12480.86;32744 B12480.110;32992 B12480.87;29406 B12480\
    .122;30115 B12480.88;33966 B12480.111;34248 B12480.89;37112 B12480.138;37419 B12480.90;39305 B\
    12480.112;39656 B12480.91;37634 B12480.123;37728 B12480.92;40046 B12480.113;40236 B12480.93;39\
    129 B12480.131;41020 B12480.94;41153 B12480.133;41294 B12480.95;41216 B12480.124;41381 B12480.\
    96;41935 B12480.134;41994 B12480.97;42093 B12480.137;42174 B12480.98;42363 B12480.116;42428 B1\
    2480.99;42492 B12480.125;42549 B12480.100;42640 B12480.117;42760 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10558 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-150293) 16777216, degreeTerms% "10558 1;10564 -\
    1;18760 -1;20523 -1;20581 -1;21324 -1;27351 -1;29451 -1;29539 -1;31955 -1;28605 -1;30038 -1;32\
    916 -1;34135 -1;37344 -1;37678 -1;39554 -1;40139 -1;28817 -1;32991 -1;30114 -1;34247 -1;37420 \
    -1;39657 -1;37729 -1;40237 -1;41019 -1;41295 -1;41380 -1;41995 -1;42175 -1;42429 -1;42550 -1;4\
    2761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10564 B12480.69;18760 B12480.70;20523 B12480.71;20581 B12480.72;21324 B12480.73;27351 B12480.7\
    4;29451 B12480.75;29539 B12480.76;31955 B12480.77;28605 B12480.78;30038 B12480.79;32916 B12480\
    .80;34135 B12480.81;37344 B12480.82;37678 B12480.83;39554 B12480.84;40139 B12480.85;28817 B124\
    80.86;32991 B12480.87;30114 B12480.88;34247 B12480.89;37420 B12480.90;39657 B12480.91;37729 B1\
    2480.92;40237 B12480.93;41019 B12480.94;41295 B12480.95;41380 B12480.96;41995 B12480.97;42175 \
    B12480.98;42429 B12480.99;42550 B12480.100;42761 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10558 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1909203) 67108864, degreeTerms% "10558 1;1\
    0563 -1;19173 -1;20523 -1;21153 -1;21324 -1;27908 -1;29451 -1;31797 -1;31955 -1;28004 -1;3\
    0038 -1;33483 -1;34135 -1;35795 -1;37678 -1;39966 -1;40139 -1;32742 -1;32991 -1;33965 -1;3\
    4247 -1;39306 -1;39657 -1;40047 -1;40237 -1;41153 -1;41295 -1;41935 -1;41995 -1;42364 -1;4\
    2429 -1;42641 -1;42761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10563 B12480.69;19173 B12480.102;20523 B12480.71;21153 B12480.143;21324 B12480.73;27908 B12480\
    .104;29451 B12480.75;31797 B12480.105;31955 B12480.77;28004 B12480.106;30038 B12480.79;33483 B\
    12480.107;34135 B12480.81;35795 B12480.108;37678 B12480.83;39966 B12480.109;40139 B12480.85;32\
    742 B12480.110;32991 B12480.87;33965 B12480.111;34247 B12480.89;39306 B12480.112;39657 B12480.\
    91;40047 B12480.113;40237 B12480.93;41153 B12480.114;41295 B12480.95;41935 B12480.115;41995 B1\
    2480.97;42364 B12480.116;42429 B12480.99;42641 B12480.117;42761 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10558 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-487219) 67108864, degreeTerms% "10558 1;10\
    562 -1;19656 -1;20581 -1;21153 -1;21324 -1;29033 -1;29539 -1;31797 -1;31955 -1;32658 -1;32\
    916 -1;33483 -1;34135 -1;39216 -1;39554 -1;39966 -1;40139 -1;29404 -1;30114 -1;33965 -1;34\
    247 -1;37635 -1;37729 -1;40047 -1;40237 -1;41215 -1;41380 -1;41935 -1;41995 -1;42493 -1;42\
    550 -1;42641 -1;42761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10562 B12480.69;19656 B12480.118;20581 B12480.72;21153 B12480.143;21324 B12480.73;29033 B12480\
    .119;29539 B12480.76;31797 B12480.105;31955 B12480.77;32658 B12480.120;32916 B12480.80;33483 B\
    12480.107;34135 B12480.81;39216 B12480.121;39554 B12480.84;39966 B12480.109;40139 B12480.85;29\
    404 B12480.122;30114 B12480.88;33965 B12480.111;34247 B12480.89;37635 B12480.123;37729 B12480.\
    92;40047 B12480.113;40237 B12480.93;41215 B12480.124;41380 B12480.96;41935 B12480.115;41995 B1\
    2480.97;42493 B12480.125;42550 B12480.100;42641 B12480.117;42761 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10558 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (87173) 33554432, degreeTerms% "10558 1;1056\
    1 -1;25826 -1;27351 -1;27908 -1;29451 -1;29033 -1;29539 -1;31797 -1;31955 -1;33203 -1;3734\
    4 -1;35795 -1;37678 -1;39216 -1;39554 -1;39966 -1;40139 -1;37119 -1;37420 -1;39306 -1;3965\
    7 -1;37635 -1;37729 -1;40047 -1;40237 -1;42113 -1;42175 -1;42364 -1;42429 -1;42493 -1;4255\
    0 -1;42641 -1;42761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10561 B12480.69;25826 B12480.126;27351 B12480.74;27908 B12480.104;29451 B12480.75;29033 B12480\
    .119;29539 B12480.76;31797 B12480.105;31955 B12480.77;33203 B12480.127;37344 B12480.82;35795 B\
    12480.108;37678 B12480.83;39216 B12480.121;39554 B12480.84;39966 B12480.109;40139 B12480.85;37\
    119 B12480.128;37420 B12480.90;39306 B12480.112;39657 B12480.91;37635 B12480.123;37729 B12480.\
    92;40047 B12480.113;40237 B12480.93;42113 B12480.129;42175 B12480.98;42364 B12480.116;42429 B1\
    2480.99;42493 B12480.125;42550 B12480.100;42641 B12480.117;42761 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10558 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (142755) 33554432, degreeTerms% "10558 1;10560 -\
    1;26603 -1;28605 -1;28004 -1;30038 -1;32658 -1;32916 -1;33483 -1;34135 -1;33203 -1;37344 -1;35\
    795 -1;37678 -1;39216 -1;39554 -1;39966 -1;40139 -1;39126 -1;41019 -1;41153 -1;41295 -1;41215 \
    -1;41380 -1;41935 -1;41995 -1;42113 -1;42175 -1;42364 -1;42429 -1;42493 -1;42550 -1;42641 -1;4\
    2761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10560 B12480.69;26603 B12480.130;28605 B12480.78;28004 B12480.106;30038 B12480.79;32658 B12480\
    .120;32916 B12480.80;33483 B12480.107;34135 B12480.81;33203 B12480.127;37344 B12480.82;35795 B\
    12480.108;37678 B12480.83;39216 B12480.121;39554 B12480.84;39966 B12480.109;40139 B12480.85;39\
    126 B12480.131;41019 B12480.94;41153 B12480.114;41295 B12480.95;41215 B12480.124;41380 B12480.\
    96;41935 B12480.115;41995 B12480.97;42113 B12480.129;42175 B12480.98;42364 B12480.116;42429 B1\
    2480.99;42493 B12480.125;42550 B12480.100;42641 B12480.117;42761 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10558 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (305289) 67108864, degreeTerms% "10558 1;10559 -\
    1;28166 -1;28817 -1;32742 -1;32991 -1;29404 -1;30114 -1;33965 -1;34247 -1;37119 -1;37420 -1;39\
    306 -1;39657 -1;37635 -1;37729 -1;40047 -1;40237 -1;39126 -1;41019 -1;41153 -1;41295 -1;41215 \
    -1;41380 -1;41935 -1;41995 -1;42113 -1;42175 -1;42364 -1;42429 -1;42493 -1;42550 -1;42641 -1;4\
    2761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10559 B12480.69;28166 B12480.132;28817 B12480.86;32742 B12480.110;32991 B12480.87;29404 B12480\
    .122;30114 B12480.88;33965 B12480.111;34247 B12480.89;37119 B12480.128;37420 B12480.90;39306 B\
    12480.112;39657 B12480.91;37635 B12480.123;37729 B12480.92;40047 B12480.113;40237 B12480.93;39\
    126 B12480.131;41019 B12480.94;41153 B12480.114;41295 B12480.95;41215 B12480.124;41380 B12480.\
    96;41935 B12480.115;41995 B12480.97;42113 B12480.129;42175 B12480.98;42364 B12480.116;42429 B1\
    2480.99;42493 B12480.125;42550 B12480.100;42641 B12480.117;42761 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10565 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-137981) 4194304, degreeTerms% "10565 1;10571 -\
    1;18761 -1;20524 -1;20577 -1;21325 -1;27350 -1;29452 -1;29535 -1;31956 -1;28608 -1;30040 -1;32\
    919 -1;34138 -1;37345 -1;37681 -1;39556 -1;40143 -1;28815 -1;32989 -1;30112 -1;34244 -1;37417 \
    -1;39653 -1;37726 -1;40233 -1;41022 -1;41299 -1;41379 -1;42000 -1;42176 -1;42430 -1;42547 -1;4\
    2762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10571 B12480.69;18761 B12480.70;20524 B12480.71;20577 B12480.72;21325 B12480.73;27350 B12480.1\
    39;29452 B12480.75;29535 B12480.76;31956 B12480.77;28608 B12480.78;30040 B12480.79;32919 B1248\
    0.80;34138 B12480.81;37345 B12480.82;37681 B12480.83;39556 B12480.84;40143 B12480.85;28815 B12\
    480.86;32989 B12480.87;30112 B12480.88;34244 B12480.89;37417 B12480.140;39653 B12480.91;37726 \
    B12480.92;40233 B12480.93;41022 B12480.94;41299 B12480.95;41379 B12480.96;42000 B12480.97;4217\
    6 B12480.98;42430 B12480.99;42547 B12480.100;42762 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12624


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10565 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-695063) 16777216, degreeTerms% "10565 1;10570 -\
    1;19190 -1;20524 -1;21159 -1;21325 -1;27921 -1;29452 -1;31798 -1;31956 -1;28015 -1;30040 -1;33\
    495 -1;34138 -1;35814 -1;37681 -1;39968 -1;40143 -1;32740 -1;32989 -1;33957 -1;34244 -1;39302 \
    -1;39653 -1;40043 -1;40233 -1;41155 -1;41299 -1;41938 -1;42000 -1;42365 -1;42430 -1;42642 -1;4\
    2762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10570 B12480.69;19190 B12480.102;20524 B12480.71;21159 B12480.143;21325 B12480.73;27921 B12480\
    .104;29452 B12480.75;31798 B12480.105;31956 B12480.77;28015 B12480.106;30040 B12480.79;33495 B\
    12480.107;34138 B12480.81;35814 B12480.108;37681 B12480.83;39968 B12480.109;40143 B12480.85;32\
    740 B12480.110;32989 B12480.87;33957 B12480.144;34244 B12480.89;39302 B12480.112;39653 B12480.\
    91;40043 B12480.113;40233 B12480.93;41155 B12480.114;41299 B12480.95;41938 B12480.115;42000 B1\
    2480.97;42365 B12480.116;42430 B12480.99;42642 B12480.117;42762 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10565 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1747007) 33554432, degreeTerms% "10565 1;10\
    569 -1;19621 -1;20577 -1;21159 -1;21325 -1;29010 -1;29535 -1;31798 -1;31956 -1;32661 -1;32\
    919 -1;33495 -1;34138 -1;39218 -1;39556 -1;39968 -1;40143 -1;29364 -1;30112 -1;33957 -1;34\
    244 -1;37609 -1;37726 -1;40043 -1;40233 -1;41214 -1;41379 -1;41938 -1;42000 -1;42490 -1;42\
    547 -1;42642 -1;42762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10569 B12480.69;19621 B12480.118;20577 B12480.72;21159 B12480.143;21325 B12480.73;29010 B12480\
    .145;29535 B12480.76;31798 B12480.105;31956 B12480.77;32661 B12480.120;32919 B12480.80;33495 B\
    12480.107;34138 B12480.81;39218 B12480.121;39556 B12480.84;39968 B12480.109;40143 B12480.85;29\
    364 B12480.122;30112 B12480.88;33957 B12480.144;34244 B12480.89;37609 B12480.146;37726 B12480.\
    92;40043 B12480.113;40233 B12480.93;41214 B12480.124;41379 B12480.96;41938 B12480.115;42000 B1\
    2480.97;42490 B12480.125;42547 B12480.100;42642 B12480.117;42762 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10565 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (128745) 33554432, degreeTerms% "10565 1;1056\
    8 -1;25805 -1;27350 -1;27921 -1;29452 -1;29010 -1;29535 -1;31798 -1;31956 -1;33184 -1;3734\
    5 -1;35814 -1;37681 -1;39218 -1;39556 -1;39968 -1;40143 -1;37104 -1;37417 -1;39302 -1;3965\
    3 -1;37609 -1;37726 -1;40043 -1;40233 -1;42114 -1;42176 -1;42365 -1;42430 -1;42490 -1;4254\
    7 -1;42642 -1;42762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10568 B12480.69;25805 B12480.126;27350 B12480.139;27921 B12480.104;29452 B12480.75;29010 B1248\
    0.145;29535 B12480.76;31798 B12480.105;31956 B12480.77;33184 B12480.127;37345 B12480.82;35814 \
    B12480.108;37681 B12480.83;39218 B12480.121;39556 B12480.84;39968 B12480.109;40143 B12480.85;3\
    7104 B12480.138;37417 B12480.140;39302 B12480.112;39653 B12480.91;37609 B12480.146;37726 B1248\
    0.92;40043 B12480.113;40233 B12480.93;42114 B12480.129;42176 B12480.98;42365 B12480.116;42430 \
    B12480.99;42490 B12480.125;42547 B12480.100;42642 B12480.117;42762 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10565 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-34415) 33554432, degreeTerms% "10565 1;1056\
    7 -1;26606 -1;28608 -1;28015 -1;30040 -1;32661 -1;32919 -1;33495 -1;34138 -1;33184 -1;3734\
    5 -1;35814 -1;37681 -1;39218 -1;39556 -1;39968 -1;40143 -1;39133 -1;41022 -1;41155 -1;4129\
    9 -1;41214 -1;41379 -1;41938 -1;42000 -1;42114 -1;42176 -1;42365 -1;42430 -1;42490 -1;4254\
    7 -1;42642 -1;42762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10567 B12480.69;26606 B12480.130;28608 B12480.78;28015 B12480.106;30040 B12480.79;32661 B12480\
    .120;32919 B12480.80;33495 B12480.107;34138 B12480.81;33184 B12480.127;37345 B12480.82;35814 B\
    12480.108;37681 B12480.83;39218 B12480.121;39556 B12480.84;39968 B12480.109;40143 B12480.85;39\
    133 B12480.131;41022 B12480.94;41155 B12480.114;41299 B12480.95;41214 B12480.124;41379 B12480.\
    96;41938 B12480.115;42000 B12480.97;42114 B12480.129;42176 B12480.98;42365 B12480.116;42430 B1\
    2480.99;42490 B12480.125;42547 B12480.100;42642 B12480.117;42762 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10565 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3263629) 67108864, degreeTerms% "10565 1;10\
    566 -1;28164 -1;28815 -1;32740 -1;32989 -1;29364 -1;30112 -1;33957 -1;34244 -1;37104 -1;37\
    417 -1;39302 -1;39653 -1;37609 -1;37726 -1;40043 -1;40233 -1;39133 -1;41022 -1;41155 -1;41\
    299 -1;41214 -1;41379 -1;41938 -1;42000 -1;42114 -1;42176 -1;42365 -1;42430 -1;42490 -1;42\
    547 -1;42642 -1;42762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10566 B12480.69;28164 B12480.132;28815 B12480.86;32740 B12480.110;32989 B12480.87;29364 B12480\
    .122;30112 B12480.88;33957 B12480.144;34244 B12480.89;37104 B12480.138;37417 B12480.140;39302 \
    B12480.112;39653 B12480.91;37609 B12480.146;37726 B12480.92;40043 B12480.113;40233 B12480.93;3\
    9133 B12480.131;41022 B12480.94;41155 B12480.114;41299 B12480.95;41214 B12480.124;41379 B12480\
    .96;41938 B12480.115;42000 B12480.97;42114 B12480.129;42176 B12480.98;42365 B12480.116;42430 B\
    12480.99;42490 B12480.125;42547 B12480.100;42642 B12480.117;42762 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10572 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-825281) 16777216, degreeTerms% "10572 1;10578 -\
    1;18762 -1;20525 -1;20578 -1;21326 -1;27352 -1;29453 -1;29537 -1;31957 -1;28606 -1;30039 -1;32\
    917 -1;34137 -1;37347 -1;37682 -1;39557 -1;40144 -1;28816 -1;32990 -1;30113 -1;34245 -1;37418 \
    -1;39654 -1;37727 -1;40234 -1;41021 -1;41298 -1;41378 -1;41999 -1;42177 -1;42431 -1;42548 -1;4\
    2763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10578 B12480.69;18762 B12480.70;20525 B12480.71;20578 B12480.72;21326 B12480.73;27352 B12480.7\
    4;29453 B12480.75;29537 B12480.76;31957 B12480.77;28606 B12480.78;30039 B12480.79;32917 B12480\
    .80;34137 B12480.81;37347 B12480.82;37682 B12480.83;39557 B12480.84;40144 B12480.85;28816 B124\
    80.86;32990 B12480.87;30113 B12480.88;34245 B12480.89;37418 B12480.90;39654 B12480.91;37727 B1\
    2480.92;40234 B12480.93;41021 B12480.94;41298 B12480.95;41378 B12480.96;41999 B12480.97;42177 \
    B12480.98;42431 B12480.99;42548 B12480.100;42763 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10572 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1923173) 33554432, degreeTerms% "10572 1;10\
    577 -1;19191 -1;20525 -1;21163 -1;21326 -1;27923 -1;29453 -1;31800 -1;31957 -1;28013 -1;30\
    039 -1;33493 -1;34137 -1;35819 -1;37682 -1;39969 -1;40144 -1;32741 -1;32990 -1;33963 -1;34\
    245 -1;39303 -1;39654 -1;40044 -1;40234 -1;41154 -1;41298 -1;41937 -1;41999 -1;42366 -1;42\
    431 -1;42643 -1;42763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10577 B12480.69;19191 B12480.102;20525 B12480.71;21163 B12480.103;21326 B12480.73;27923 B12480\
    .104;29453 B12480.75;31800 B12480.105;31957 B12480.77;28013 B12480.106;30039 B12480.79;33493 B\
    12480.107;34137 B12480.81;35819 B12480.108;37682 B12480.83;39969 B12480.109;40144 B12480.85;32\
    741 B12480.110;32990 B12480.87;33963 B12480.111;34245 B12480.89;39303 B12480.112;39654 B12480.\
    91;40044 B12480.113;40234 B12480.93;41154 B12480.114;41298 B12480.95;41937 B12480.115;41999 B1\
    2480.97;42366 B12480.116;42431 B12480.99;42643 B12480.117;42763 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10572 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2019017) 67108864, degreeTerms% "10572 1;10\
    576 -1;19629 -1;20578 -1;21163 -1;21326 -1;29031 -1;29537 -1;31800 -1;31957 -1;32659 -1;32\
    917 -1;33493 -1;34137 -1;39219 -1;39557 -1;39969 -1;40144 -1;29381 -1;30113 -1;33963 -1;34\
    245 -1;37633 -1;37727 -1;40044 -1;40234 -1;41213 -1;41378 -1;41937 -1;41999 -1;42491 -1;42\
    548 -1;42643 -1;42763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10576 B12480.69;19629 B12480.118;20578 B12480.72;21163 B12480.103;21326 B12480.73;29031 B12480\
    .119;29537 B12480.76;31800 B12480.105;31957 B12480.77;32659 B12480.120;32917 B12480.80;33493 B\
    12480.107;34137 B12480.81;39219 B12480.121;39557 B12480.84;39969 B12480.109;40144 B12480.85;29\
    381 B12480.122;30113 B12480.88;33963 B12480.111;34245 B12480.89;37633 B12480.123;37727 B12480.\
    92;40044 B12480.113;40234 B12480.93;41213 B12480.124;41378 B12480.96;41937 B12480.115;41999 B1\
    2480.97;42491 B12480.125;42548 B12480.100;42643 B12480.117;42763 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10572 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (16067) 67108864, degreeTerms% "10572 1;1057\
    5 -1;25827 -1;27352 -1;27923 -1;29453 -1;29031 -1;29537 -1;31800 -1;31957 -1;33200 -1;3734\
    7 -1;35819 -1;37682 -1;39219 -1;39557 -1;39969 -1;40144 -1;37117 -1;37418 -1;39303 -1;3965\
    4 -1;37633 -1;37727 -1;40044 -1;40234 -1;42115 -1;42177 -1;42366 -1;42431 -1;42491 -1;4254\
    8 -1;42643 -1;42763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10575 B12480.69;25827 B12480.126;27352 B12480.74;27923 B12480.104;29453 B12480.75;29031 B12480\
    .119;29537 B12480.76;31800 B12480.105;31957 B12480.77;33200 B12480.127;37347 B12480.82;35819 B\
    12480.108;37682 B12480.83;39219 B12480.121;39557 B12480.84;39969 B12480.109;40144 B12480.85;37\
    117 B12480.128;37418 B12480.90;39303 B12480.112;39654 B12480.91;37633 B12480.123;37727 B12480.\
    92;40044 B12480.113;40234 B12480.93;42115 B12480.129;42177 B12480.98;42366 B12480.116;42431 B1\
    2480.99;42491 B12480.125;42548 B12480.100;42643 B12480.117;42763 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10572 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-87375) 33554432, degreeTerms% "10572 1;1057\
    4 -1;26598 -1;28606 -1;28013 -1;30039 -1;32659 -1;32917 -1;33493 -1;34137 -1;33200 -1;3734\
    7 -1;35819 -1;37682 -1;39219 -1;39557 -1;39969 -1;40144 -1;39124 -1;41021 -1;41154 -1;4129\
    8 -1;41213 -1;41378 -1;41937 -1;41999 -1;42115 -1;42177 -1;42366 -1;42431 -1;42491 -1;4254\
    8 -1;42643 -1;42763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10574 B12480.69;26598 B12480.130;28606 B12480.78;28013 B12480.106;30039 B12480.79;32659 B12480\
    .120;32917 B12480.80;33493 B12480.107;34137 B12480.81;33200 B12480.127;37347 B12480.82;35819 B\
    12480.108;37682 B12480.83;39219 B12480.121;39557 B12480.84;39969 B12480.109;40144 B12480.85;39\
    124 B12480.131;41021 B12480.94;41154 B12480.114;41298 B12480.95;41213 B12480.124;41378 B12480.\
    96;41937 B12480.115;41999 B12480.97;42115 B12480.129;42177 B12480.98;42366 B12480.116;42431 B1\
    2480.99;42491 B12480.125;42548 B12480.100;42643 B12480.117;42763 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10572 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1140875) 67108864, degreeTerms% "10572 1;1\
    0573 -1;28165 -1;28816 -1;32741 -1;32990 -1;29381 -1;30113 -1;33963 -1;34245 -1;37117 -1;3\
    7418 -1;39303 -1;39654 -1;37633 -1;37727 -1;40044 -1;40234 -1;39124 -1;41021 -1;41154 -1;4\
    1298 -1;41213 -1;41378 -1;41937 -1;41999 -1;42115 -1;42177 -1;42366 -1;42431 -1;42491 -1;4\
    2548 -1;42643 -1;42763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10573 B12480.69;28165 B12480.132;28816 B12480.86;32741 B12480.110;32990 B12480.87;29381 B12480\
    .122;30113 B12480.88;33963 B12480.111;34245 B12480.89;37117 B12480.128;37418 B12480.90;39303 B\
    12480.112;39654 B12480.91;37633 B12480.123;37727 B12480.92;40044 B12480.113;40234 B12480.93;39\
    124 B12480.131;41021 B12480.94;41154 B12480.114;41298 B12480.95;41213 B12480.124;41378 B12480.\
    96;41937 B12480.115;41999 B12480.97;42115 B12480.129;42177 B12480.98;42366 B12480.116;42431 B1\
    2480.99;42491 B12480.125;42548 B12480.100;42643 B12480.117;42763 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10579 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-646817) 33554432, degreeTerms% "10579 1;10\
    585 -1;18763 -1;20526 -1;20567 -1;21327 -1;27353 -1;29455 -1;29524 -1;31959 -1;28626 -1;30\
    058 -1;32929 -1;34150 -1;37358 -1;37683 -1;39560 -1;40145 -1;28775 -1;32968 -1;30079 -1;34\
    220 -1;37406 -1;39641 -1;37717 -1;40223 -1;41025 -1;41310 -1;41368 -1;42001 -1;42178 -1;42\
    432 -1;42535 -1;42764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10585 B12480.69;18763 B12480.70;20526 B12480.71;20567 B12480.72;21327 B12480.73;27353 B12480.1\
    39;29455 B12480.75;29524 B12480.76;31959 B12480.77;28626 B12480.78;30058 B12480.79;32929 B1248\
    0.80;34150 B12480.81;37358 B12480.82;37683 B12480.83;39560 B12480.84;40145 B12480.85;28775 B12\
    480.86;32968 B12480.87;30079 B12480.88;34220 B12480.89;37406 B12480.140;39641 B12480.91;37717 \
    B12480.92;40223 B12480.93;41025 B12480.94;41310 B12480.95;41368 B12480.96;42001 B12480.97;4217\
    8 B12480.98;42432 B12480.99;42535 B12480.100;42764 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10579 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-685913) 67108864, degreeTerms% "10579 1;10\
    584 -1;19192 -1;20526 -1;21165 -1;21327 -1;27924 -1;29455 -1;31802 -1;31959 -1;28021 -1;30\
    058 -1;33503 -1;34150 -1;35824 -1;37683 -1;39970 -1;40145 -1;32719 -1;32968 -1;33944 -1;34\
    220 -1;39290 -1;39641 -1;40029 -1;40223 -1;41156 -1;41310 -1;41939 -1;42001 -1;42367 -1;42\
    432 -1;42644 -1;42764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10584 B12480.69;19192 B12480.102;20526 B12480.71;21165 B12480.103;21327 B12480.73;27924 B12480\
    .104;29455 B12480.75;31802 B12480.105;31959 B12480.77;28021 B12480.106;30058 B12480.79;33503 B\
    12480.107;34150 B12480.81;35824 B12480.108;37683 B12480.83;39970 B12480.109;40145 B12480.85;32\
    719 B12480.110;32968 B12480.87;33944 B12480.111;34220 B12480.89;39290 B12480.112;39641 B12480.\
    91;40029 B12480.113;40223 B12480.93;41156 B12480.114;41310 B12480.95;41939 B12480.115;42001 B1\
    2480.97;42367 B12480.116;42432 B12480.99;42644 B12480.117;42764 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10579 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2277477) 67108864, degreeTerms% "10579 1;1\
    0583 -1;19650 -1;20567 -1;21165 -1;21327 -1;29023 -1;29524 -1;31802 -1;31959 -1;32672 -1;3\
    2929 -1;33503 -1;34150 -1;39222 -1;39560 -1;39970 -1;40145 -1;29385 -1;30079 -1;33944 -1;3\
    4220 -1;37624 -1;37717 -1;40029 -1;40223 -1;41198 -1;41368 -1;41939 -1;42001 -1;42478 -1;4\
    2535 -1;42644 -1;42764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10583 B12480.69;19650 B12480.118;20567 B12480.72;21165 B12480.103;21327 B12480.73;29023 B12480\
    .119;29524 B12480.76;31802 B12480.105;31959 B12480.77;32672 B12480.120;32929 B12480.80;33503 B\
    12480.107;34150 B12480.81;39222 B12480.121;39560 B12480.84;39970 B12480.109;40145 B12480.85;29\
    385 B12480.122;30079 B12480.88;33944 B12480.111;34220 B12480.89;37624 B12480.123;37717 B12480.\
    92;40029 B12480.113;40223 B12480.93;41198 B12480.124;41368 B12480.96;41939 B12480.115;42001 B1\
    2480.97;42478 B12480.125;42535 B12480.100;42644 B12480.117;42764 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10579 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-403677) 16777216, degreeTerms% "10579 1;10\
    582 -1;25828 -1;27353 -1;27924 -1;29455 -1;29023 -1;29524 -1;31802 -1;31959 -1;33226 -1;37\
    358 -1;35824 -1;37683 -1;39222 -1;39560 -1;39970 -1;40145 -1;37097 -1;37406 -1;39290 -1;39\
    641 -1;37624 -1;37717 -1;40029 -1;40223 -1;42116 -1;42178 -1;42367 -1;42432 -1;42478 -1;42\
    535 -1;42644 -1;42764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10582 B12480.69;25828 B12480.126;27353 B12480.139;27924 B12480.104;29455 B12480.75;29023 B1248\
    0.119;29524 B12480.76;31802 B12480.105;31959 B12480.77;33226 B12480.127;37358 B12480.82;35824 \
    B12480.108;37683 B12480.83;39222 B12480.121;39560 B12480.84;39970 B12480.109;40145 B12480.85;3\
    7097 B12480.128;37406 B12480.140;39290 B12480.112;39641 B12480.91;37624 B12480.123;37717 B1248\
    0.92;40029 B12480.113;40223 B12480.93;42116 B12480.129;42178 B12480.98;42367 B12480.116;42432 \
    B12480.99;42478 B12480.125;42535 B12480.100;42644 B12480.117;42764 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10579 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-85483) 8388608, degreeTerms% "10579 1;1058\
    1 -1;26649 -1;28626 -1;28021 -1;30058 -1;32672 -1;32929 -1;33503 -1;34150 -1;33226 -1;3735\
    8 -1;35824 -1;37683 -1;39222 -1;39560 -1;39970 -1;40145 -1;39161 -1;41025 -1;41156 -1;4131\
    0 -1;41198 -1;41368 -1;41939 -1;42001 -1;42116 -1;42178 -1;42367 -1;42432 -1;42478 -1;4253\
    5 -1;42644 -1;42764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10581 B12480.69;26649 B12480.130;28626 B12480.78;28021 B12480.106;30058 B12480.79;32672 B12480\
    .120;32929 B12480.80;33503 B12480.107;34150 B12480.81;33226 B12480.127;37358 B12480.82;35824 B\
    12480.108;37683 B12480.83;39222 B12480.121;39560 B12480.84;39970 B12480.109;40145 B12480.85;39\
    161 B12480.131;41025 B12480.94;41156 B12480.114;41310 B12480.95;41198 B12480.124;41368 B12480.\
    96;41939 B12480.115;42001 B12480.97;42116 B12480.129;42178 B12480.98;42367 B12480.116;42432 B1\
    2480.99;42478 B12480.125;42535 B12480.100;42644 B12480.117;42764 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12640


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10579 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1874959) 67108864, degreeTerms% "10579 1;10\
    580 -1;28135 -1;28775 -1;32719 -1;32968 -1;29385 -1;30079 -1;33944 -1;34220 -1;37097 -1;37\
    406 -1;39290 -1;39641 -1;37624 -1;37717 -1;40029 -1;40223 -1;39161 -1;41025 -1;41156 -1;41\
    310 -1;41198 -1;41368 -1;41939 -1;42001 -1;42116 -1;42178 -1;42367 -1;42432 -1;42478 -1;42\
    535 -1;42644 -1;42764 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10580 B12480.69;28135 B12480.132;28775 B12480.86;32719 B12480.110;32968 B12480.87;29385 B12480\
    .122;30079 B12480.88;33944 B12480.111;34220 B12480.89;37097 B12480.128;37406 B12480.140;39290 \
    B12480.112;39641 B12480.91;37624 B12480.123;37717 B12480.92;40029 B12480.113;40223 B12480.93;3\
    9161 B12480.131;41025 B12480.94;41156 B12480.114;41310 B12480.95;41198 B12480.124;41368 B12480\
    .96;41939 B12480.115;42001 B12480.97;42116 B12480.129;42178 B12480.98;42367 B12480.116;42432 B\
    12480.99;42478 B12480.125;42535 B12480.100;42644 B12480.117;42764 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10586 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-797787) 67108864, degreeTerms% "10586 1;10592 -\
    1;18765 -1;20528 -1;20569 -1;21328 -1;27358 -1;29456 -1;29526 -1;31960 -1;28627 -1;30038 -1;32\
    930 -1;34151 -1;37360 -1;37678 -1;39561 -1;40147 -1;28780 -1;32972 -1;30083 -1;34223 -1;37410 \
    -1;39643 -1;37719 -1;40225 -1;41027 -1;41312 -1;41370 -1;42003 -1;42182 -1;42434 -1;42539 -1;4\
    2765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10592 B12480.69;18765 B12480.70;20528 B12480.71;20569 B12480.72;21328 B12480.73;27358 B12480.1\
    39;29456 B12480.75;29526 B12480.76;31960 B12480.77;28627 B12480.78;30038 B12480.135;32930 B124\
    80.80;34151 B12480.81;37360 B12480.82;37678 B12480.136;39561 B12480.84;40147 B12480.85;28780 B\
    12480.86;32972 B12480.87;30083 B12480.88;34223 B12480.89;37410 B12480.140;39643 B12480.91;3771\
    9 B12480.92;40225 B12480.93;41027 B12480.94;41312 B12480.95;41370 B12480.96;42003 B12480.97;42\
    182 B12480.98;42434 B12480.99;42539 B12480.100;42765 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10586 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (53815) 67108864, degreeTerms% "10586 1;1059\
    1 -1;19159 -1;20528 -1;21141 -1;21328 -1;27894 -1;29456 -1;31803 -1;31960 -1;27982 -1;3003\
    8 -1;33458 -1;34151 -1;35806 -1;37678 -1;39971 -1;40147 -1;32722 -1;32972 -1;33937 -1;3422\
    3 -1;39292 -1;39643 -1;40031 -1;40225 -1;41158 -1;41312 -1;41941 -1;42003 -1;42369 -1;4243\
    4 -1;42645 -1;42765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10591 B12480.69;19159 B12480.102;20528 B12480.71;21141 B12480.143;21328 B12480.73;27894 B12480\
    .104;29456 B12480.75;31803 B12480.105;31960 B12480.77;27982 B12480.106;30038 B12480.135;33458 \
    B12480.107;34151 B12480.81;35806 B12480.108;37678 B12480.136;39971 B12480.109;40147 B12480.85;\
    32722 B12480.110;32972 B12480.87;33937 B12480.144;34223 B12480.89;39292 B12480.112;39643 B1248\
    0.91;40031 B12480.113;40225 B12480.93;41158 B12480.114;41312 B12480.95;41941 B12480.115;42003 \
    B12480.97;42369 B12480.116;42434 B12480.99;42645 B12480.117;42765 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10586 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1400661) 67108864, degreeTerms% "10586 1;10590 -\
    1;19611 -1;20569 -1;21141 -1;21328 -1;29018 -1;29526 -1;31803 -1;31960 -1;32673 -1;32930 -1;33\
    458 -1;34151 -1;39223 -1;39561 -1;39971 -1;40147 -1;29351 -1;30083 -1;33937 -1;34223 -1;37618 \
    -1;37719 -1;40031 -1;40225 -1;41201 -1;41370 -1;41941 -1;42003 -1;42482 -1;42539 -1;42645 -1;4\
    2765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10590 B12480.69;19611 B12480.118;20569 B12480.72;21141 B12480.143;21328 B12480.73;29018 B12480\
    .145;29526 B12480.76;31803 B12480.105;31960 B12480.77;32673 B12480.120;32930 B12480.80;33458 B\
    12480.107;34151 B12480.81;39223 B12480.121;39561 B12480.84;39971 B12480.109;40147 B12480.85;29\
    351 B12480.122;30083 B12480.88;33937 B12480.144;34223 B12480.89;37618 B12480.146;37719 B12480.\
    92;40031 B12480.113;40225 B12480.93;41201 B12480.124;41370 B12480.96;41941 B12480.115;42003 B1\
    2480.97;42482 B12480.125;42539 B12480.100;42645 B12480.117;42765 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10586 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-73659) 8388608, degreeTerms% "10586 1;1058\
    9 -1;25829 -1;27358 -1;27894 -1;29456 -1;29018 -1;29526 -1;31803 -1;31960 -1;33225 -1;3736\
    0 -1;35806 -1;37678 -1;39223 -1;39561 -1;39971 -1;40147 -1;37101 -1;37410 -1;39292 -1;3964\
    3 -1;37618 -1;37719 -1;40031 -1;40225 -1;42119 -1;42182 -1;42369 -1;42434 -1;42482 -1;4253\
    9 -1;42645 -1;42765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10589 B12480.69;25829 B12480.126;27358 B12480.139;27894 B12480.104;29456 B12480.75;29018 B1248\
    0.145;29526 B12480.76;31803 B12480.105;31960 B12480.77;33225 B12480.127;37360 B12480.82;35806 \
    B12480.108;37678 B12480.136;39223 B12480.121;39561 B12480.84;39971 B12480.109;40147 B12480.85;\
    37101 B12480.128;37410 B12480.140;39292 B12480.112;39643 B12480.91;37618 B12480.146;37719 B124\
    80.92;40031 B12480.113;40225 B12480.93;42119 B12480.129;42182 B12480.98;42369 B12480.116;4243\
    4 B12480.99;42482 B12480.125;42539 B12480.100;42645 B12480.117;42765 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10586 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (721585) 67108864, degreeTerms% "10586 1;1058\
    8 -1;26640 -1;28627 -1;27982 -1;30038 -1;32673 -1;32930 -1;33458 -1;34151 -1;33225 -1;3736\
    0 -1;35806 -1;37678 -1;39223 -1;39561 -1;39971 -1;40147 -1;39165 -1;41027 -1;41158 -1;4131\
    2 -1;41201 -1;41370 -1;41941 -1;42003 -1;42119 -1;42182 -1;42369 -1;42434 -1;42482 -1;4253\
    9 -1;42645 -1;42765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10588 B12480.69;26640 B12480.130;28627 B12480.78;27982 B12480.106;30038 B12480.135;32673 B1248\
    0.120;32930 B12480.80;33458 B12480.107;34151 B12480.81;33225 B12480.127;37360 B12480.82;35806 \
    B12480.108;37678 B12480.136;39223 B12480.121;39561 B12480.84;39971 B12480.109;40147 B12480.85;\
    39165 B12480.131;41027 B12480.94;41158 B12480.114;41312 B12480.95;41201 B12480.124;41370 B1248\
    0.96;41941 B12480.115;42003 B12480.97;42119 B12480.129;42182 B12480.98;42369 B12480.116;42434 \
    B12480.99;42482 B12480.125;42539 B12480.100;42645 B12480.117;42765 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10586 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (402333) 67108864, degreeTerms% "10586 1;1058\
    7 -1;28139 -1;28780 -1;32722 -1;32972 -1;29351 -1;30083 -1;33937 -1;34223 -1;37101 -1;3741\
    0 -1;39292 -1;39643 -1;37618 -1;37719 -1;40031 -1;40225 -1;39165 -1;41027 -1;41158 -1;4131\
    2 -1;41201 -1;41370 -1;41941 -1;42003 -1;42119 -1;42182 -1;42369 -1;42434 -1;42482 -1;4253\
    9 -1;42645 -1;42765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10587 B12480.69;28139 B12480.132;28780 B12480.86;32722 B12480.110;32972 B12480.87;29351 B12480\
    .122;30083 B12480.88;33937 B12480.144;34223 B12480.89;37101 B12480.128;37410 B12480.140;39292 \
    B12480.112;39643 B12480.91;37618 B12480.146;37719 B12480.92;40031 B12480.113;40225 B12480.93;3\
    9165 B12480.131;41027 B12480.94;41158 B12480.114;41312 B12480.95;41201 B12480.124;41370 B12480\
    .96;41941 B12480.115;42003 B12480.97;42119 B12480.129;42182 B12480.98;42369 B12480.116;42434 B\
    12480.99;42482 B12480.125;42539 B12480.100;42645 B12480.117;42765 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10593 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (38875) 4194304, degreeTerms% "10593 1;10599 \
    -1;18766 -1;20529 -1;20572 -1;21329 -1;27355 -1;29457 -1;29530 -1;31961 -1;28628 -1;30047 \
    -1;32931 -1;34153 -1;37359 -1;37660 -1;39562 -1;40148 -1;28785 -1;32977 -1;30088 -1;34229 \
    -1;37412 -1;39647 -1;37722 -1;40229 -1;41029 -1;41313 -1;41373 -1;42004 -1;42183 -1;42435 \
    -1;42542 -1;42766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10599 B12480.69;18766 B12480.70;20529 B12480.71;20572 B12480.72;21329 B12480.73;27355 B12480.1\
    39;29457 B12480.75;29530 B12480.76;31961 B12480.77;28628 B12480.78;30047 B12480.135;32931 B124\
    80.80;34153 B12480.81;37359 B12480.82;37660 B12480.136;39562 B12480.84;40148 B12480.85;28785 B\
    12480.86;32977 B12480.87;30088 B12480.88;34229 B12480.89;37412 B12480.140;39647 B12480.91;3772\
    2 B12480.92;40229 B12480.93;41029 B12480.94;41313 B12480.95;41373 B12480.96;42004 B12480.97;42\
    183 B12480.98;42435 B12480.99;42542 B12480.100;42766 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10593 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-926149) 67108864, degreeTerms% "10593 1;10598 -\
    1;19167 -1;20529 -1;21146 -1;21329 -1;27885 -1;29457 -1;31804 -1;31961 -1;27991 -1;30047 -1;33\
    477 -1;34153 -1;35782 -1;37660 -1;39972 -1;40148 -1;32727 -1;32977 -1;33952 -1;34229 -1;39296 \
    -1;39647 -1;40036 -1;40229 -1;41161 -1;41313 -1;41944 -1;42004 -1;42370 -1;42435 -1;42646 -1;4\
    2766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10598 B12480.69;19167 B12480.102;20529 B12480.71;21146 B12480.103;21329 B12480.73;27885 B12480\
    .104;29457 B12480.75;31804 B12480.105;31961 B12480.77;27991 B12480.106;30047 B12480.135;33477 \
    B12480.107;34153 B12480.81;35782 B12480.108;37660 B12480.136;39972 B12480.109;40148 B12480.85;\
    32727 B12480.110;32977 B12480.87;33952 B12480.111;34229 B12480.89;39296 B12480.112;39647 B1248\
    0.91;40036 B12480.113;40229 B12480.93;41161 B12480.114;41313 B12480.95;41944 B12480.115;42004 \
    B12480.97;42370 B12480.116;42435 B12480.99;42646 B12480.117;42766 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10593 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (329791) 16777216, degreeTerms% "10593 1;1059\
    7 -1;19652 -1;20572 -1;21146 -1;21329 -1;29027 -1;29530 -1;31804 -1;31961 -1;32674 -1;3293\
    1 -1;33477 -1;34153 -1;39224 -1;39562 -1;39972 -1;40148 -1;29391 -1;30088 -1;33952 -1;3422\
    9 -1;37628 -1;37722 -1;40036 -1;40229 -1;41206 -1;41373 -1;41944 -1;42004 -1;42485 -1;4254\
    2 -1;42646 -1;42766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10597 B12480.69;19652 B12480.118;20572 B12480.72;21146 B12480.103;21329 B12480.73;29027 B12480\
    .119;29530 B12480.76;31804 B12480.105;31961 B12480.77;32674 B12480.120;32931 B12480.80;33477 B\
    12480.107;34153 B12480.81;39224 B12480.121;39562 B12480.84;39972 B12480.109;40148 B12480.85;29\
    391 B12480.122;30088 B12480.88;33952 B12480.111;34229 B12480.89;37628 B12480.123;37722 B12480.\
    92;40036 B12480.113;40229 B12480.93;41206 B12480.124;41373 B12480.96;41944 B12480.115;42004 B1\
    2480.97;42485 B12480.125;42542 B12480.100;42646 B12480.117;42766 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10593 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (158491) 16777216, degreeTerms% "10593 1;10596 -\
    1;25798 -1;27355 -1;27885 -1;29457 -1;29027 -1;29530 -1;31804 -1;31961 -1;33171 -1;37359 -1;35\
    782 -1;37660 -1;39224 -1;39562 -1;39972 -1;40148 -1;37103 -1;37412 -1;39296 -1;39647 -1;37628 \
    -1;37722 -1;40036 -1;40229 -1;42099 -1;42183 -1;42370 -1;42435 -1;42485 -1;42542 -1;42646 -1;4\
    2766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10596 B12480.69;25798 B12480.126;27355 B12480.139;27885 B12480.104;29457 B12480.75;29027 B1248\
    0.119;29530 B12480.76;31804 B12480.105;31961 B12480.77;33171 B12480.127;37359 B12480.82;35782 \
    B12480.108;37660 B12480.136;39224 B12480.121;39562 B12480.84;39972 B12480.109;40148 B12480.85;\
    37103 B12480.128;37412 B12480.140;39296 B12480.112;39647 B12480.91;37628 B12480.123;37722 B124\
    80.92;40036 B12480.113;40229 B12480.93;42099 B12480.137;42183 B12480.98;42370 B12480.116;4243\
    5 B12480.99;42485 B12480.125;42542 B12480.100;42646 B12480.117;42766 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10593 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (100945) 16777216, degreeTerms% "10593 1;10595 -\
    1;26635 -1;28628 -1;27991 -1;30047 -1;32674 -1;32931 -1;33477 -1;34153 -1;33171 -1;37359 -1;35\
    782 -1;37660 -1;39224 -1;39562 -1;39972 -1;40148 -1;39163 -1;41029 -1;41161 -1;41313 -1;41206 \
    -1;41373 -1;41944 -1;42004 -1;42099 -1;42183 -1;42370 -1;42435 -1;42485 -1;42542 -1;42646 -1;4\
    2766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10595 B12480.69;26635 B12480.130;28628 B12480.78;27991 B12480.106;30047 B12480.135;32674 B1248\
    0.120;32931 B12480.80;33477 B12480.107;34153 B12480.81;33171 B12480.127;37359 B12480.82;35782 \
    B12480.108;37660 B12480.136;39224 B12480.121;39562 B12480.84;39972 B12480.109;40148 B12480.85;\
    39163 B12480.131;41029 B12480.94;41161 B12480.114;41313 B12480.95;41206 B12480.124;41373 B1248\
    0.96;41944 B12480.115;42004 B12480.97;42099 B12480.137;42183 B12480.98;42370 B12480.116;42435 \
    B12480.99;42485 B12480.125;42542 B12480.100;42646 B12480.117;42766 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10593 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-834301) 67108864, degreeTerms% "10593 1;10\
    594 -1;28144 -1;28785 -1;32727 -1;32977 -1;29391 -1;30088 -1;33952 -1;34229 -1;37103 -1;37\
    412 -1;39296 -1;39647 -1;37628 -1;37722 -1;40036 -1;40229 -1;39163 -1;41029 -1;41161 -1;41\
    313 -1;41206 -1;41373 -1;41944 -1;42004 -1;42099 -1;42183 -1;42370 -1;42435 -1;42485 -1;42\
    542 -1;42646 -1;42766 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10594 B12480.69;28144 B12480.132;28785 B12480.86;32727 B12480.110;32977 B12480.87;29391 B12480\
    .122;30088 B12480.88;33952 B12480.111;34229 B12480.89;37103 B12480.128;37412 B12480.140;39296 \
    B12480.112;39647 B12480.91;37628 B12480.123;37722 B12480.92;40036 B12480.113;40229 B12480.93;3\
    9163 B12480.131;41029 B12480.94;41161 B12480.114;41313 B12480.95;41206 B12480.124;41373 B12480\
    .96;41944 B12480.115;42004 B12480.97;42099 B12480.137;42183 B12480.98;42370 B12480.116;42435 B\
    12480.99;42485 B12480.125;42542 B12480.100;42646 B12480.117;42766 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10600 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-377147) 67108864, degreeTerms% "10600 1;10\
    606 -1;18767 -1;20530 -1;20573 -1;21330 -1;27359 -1;29459 -1;29531 -1;31962 -1;28629 -1;30\
    059 -1;32932 -1;34154 -1;37361 -1;37684 -1;39563 -1;40149 -1;28783 -1;32975 -1;30087 -1;34\
    228 -1;37414 -1;39648 -1;37723 -1;40230 -1;41028 -1;41314 -1;41372 -1;42005 -1;42184 -1;42\
    436 -1;42543 -1;42767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10606 B12480.69;18767 B12480.70;20530 B12480.71;20573 B12480.72;21330 B12480.73;27359 B12480.1\
    39;29459 B12480.75;29531 B12480.76;31962 B12480.77;28629 B12480.78;30059 B12480.79;32932 B1248\
    0.80;34154 B12480.81;37361 B12480.82;37684 B12480.83;39563 B12480.84;40149 B12480.85;28783 B12\
    480.86;32975 B12480.87;30087 B12480.88;34228 B12480.89;37414 B12480.140;39648 B12480.91;37723 \
    B12480.92;40230 B12480.93;41028 B12480.94;41314 B12480.95;41372 B12480.96;42005 B12480.97;4218\
    4 B12480.98;42436 B12480.99;42543 B12480.100;42767 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10600 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (579065) 33554432, degreeTerms% "10600 1;10605 -\
    1;19174 -1;20530 -1;21154 -1;21330 -1;27909 -1;29459 -1;31806 -1;31962 -1;28006 -1;30059 -1;33\
    485 -1;34154 -1;35797 -1;37684 -1;39973 -1;40149 -1;32725 -1;32975 -1;33951 -1;34228 -1;39297 \
    -1;39648 -1;40037 -1;40230 -1;41160 -1;41314 -1;41943 -1;42005 -1;42371 -1;42436 -1;42647 -1;4\
    2767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10605 B12480.69;19174 B12480.102;20530 B12480.71;21154 B12480.143;21330 B12480.73;27909 B12480\
    .104;29459 B12480.75;31806 B12480.105;31962 B12480.77;28006 B12480.106;30059 B12480.79;33485 B\
    12480.107;34154 B12480.81;35797 B12480.108;37684 B12480.83;39973 B12480.109;40149 B12480.85;32\
    725 B12480.110;32975 B12480.87;33951 B12480.111;34228 B12480.89;39297 B12480.112;39648 B12480.\
    91;40037 B12480.113;40230 B12480.93;41160 B12480.114;41314 B12480.95;41943 B12480.115;42005 B1\
    2480.97;42371 B12480.116;42436 B12480.99;42647 B12480.117;42767 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10600 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-246941) 67108864, degreeTerms% "10600 1;10\
    604 -1;19653 -1;20573 -1;21154 -1;21330 -1;29028 -1;29531 -1;31806 -1;31962 -1;32675 -1;32\
    932 -1;33485 -1;34154 -1;39225 -1;39563 -1;39973 -1;40149 -1;29389 -1;30087 -1;33951 -1;34\
    228 -1;37629 -1;37723 -1;40037 -1;40230 -1;41205 -1;41372 -1;41943 -1;42005 -1;42486 -1;42\
    543 -1;42647 -1;42767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10604 B12480.69;19653 B12480.118;20573 B12480.72;21154 B12480.143;21330 B12480.73;29028 B12480\
    .119;29531 B12480.76;31806 B12480.105;31962 B12480.77;32675 B12480.120;32932 B12480.80;33485 B\
    12480.107;34154 B12480.81;39225 B12480.121;39563 B12480.84;39973 B12480.109;40149 B12480.85;29\
    389 B12480.122;30087 B12480.88;33951 B12480.111;34228 B12480.89;37629 B12480.123;37723 B12480.\
    92;40037 B12480.113;40230 B12480.93;41205 B12480.124;41372 B12480.96;41943 B12480.115;42005 B1\
    2480.97;42486 B12480.125;42543 B12480.100;42647 B12480.117;42767 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12656


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10600 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1697647) 67108864, degreeTerms% "10600 1;10\
    603 -1;25830 -1;27359 -1;27909 -1;29459 -1;29028 -1;29531 -1;31806 -1;31962 -1;33223 -1;37\
    361 -1;35797 -1;37684 -1;39225 -1;39563 -1;39973 -1;40149 -1;37105 -1;37414 -1;39297 -1;39\
    648 -1;37629 -1;37723 -1;40037 -1;40230 -1;42120 -1;42184 -1;42371 -1;42436 -1;42486 -1;42\
    543 -1;42647 -1;42767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10603 B12480.69;25830 B12480.126;27359 B12480.139;27909 B12480.104;29459 B12480.75;29028 B1248\
    0.119;29531 B12480.76;31806 B12480.105;31962 B12480.77;33223 B12480.127;37361 B12480.82;35797 \
    B12480.108;37684 B12480.83;39225 B12480.121;39563 B12480.84;39973 B12480.109;40149 B12480.85;3\
    7105 B12480.128;37414 B12480.140;39297 B12480.112;39648 B12480.91;37629 B12480.123;37723 B1248\
    0.92;40037 B12480.113;40230 B12480.93;42120 B12480.129;42184 B12480.98;42371 B12480.116;42436 \
    B12480.99;42486 B12480.125;42543 B12480.100;42647 B12480.117;42767 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10600 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1570151) 67108864, degreeTerms% "10600 1;10\
    602 -1;26644 -1;28629 -1;28006 -1;30059 -1;32675 -1;32932 -1;33485 -1;34154 -1;33223 -1;37\
    361 -1;35797 -1;37684 -1;39225 -1;39563 -1;39973 -1;40149 -1;39154 -1;41028 -1;41160 -1;41\
    314 -1;41205 -1;41372 -1;41943 -1;42005 -1;42120 -1;42184 -1;42371 -1;42436 -1;42486 -1;42\
    543 -1;42647 -1;42767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10602 B12480.69;26644 B12480.130;28629 B12480.78;28006 B12480.106;30059 B12480.79;32675 B12480\
    .120;32932 B12480.80;33485 B12480.107;34154 B12480.81;33223 B12480.127;37361 B12480.82;35797 B\
    12480.108;37684 B12480.83;39225 B12480.121;39563 B12480.84;39973 B12480.109;40149 B12480.85;39\
    154 B12480.131;41028 B12480.94;41160 B12480.114;41314 B12480.95;41205 B12480.124;41372 B12480.\
    96;41943 B12480.115;42005 B12480.97;42120 B12480.129;42184 B12480.98;42371 B12480.116;42436 B1\
    2480.99;42486 B12480.125;42543 B12480.100;42647 B12480.117;42767 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10600 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1523717) 67108864, degreeTerms% "10600 1;10\
    601 -1;28142 -1;28783 -1;32725 -1;32975 -1;29389 -1;30087 -1;33951 -1;34228 -1;37105 -1;37\
    414 -1;39297 -1;39648 -1;37629 -1;37723 -1;40037 -1;40230 -1;39154 -1;41028 -1;41160 -1;41\
    314 -1;41205 -1;41372 -1;41943 -1;42005 -1;42120 -1;42184 -1;42371 -1;42436 -1;42486 -1;42\
    543 -1;42647 -1;42767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10601 B12480.69;28142 B12480.132;28783 B12480.86;32725 B12480.110;32975 B12480.87;29389 B12480\
    .122;30087 B12480.88;33951 B12480.111;34228 B12480.89;37105 B12480.128;37414 B12480.140;39297 \
    B12480.112;39648 B12480.91;37629 B12480.123;37723 B12480.92;40037 B12480.113;40230 B12480.93;3\
    9154 B12480.131;41028 B12480.94;41160 B12480.114;41314 B12480.95;41205 B12480.124;41372 B12480\
    .96;41943 B12480.115;42005 B12480.97;42120 B12480.129;42184 B12480.98;42371 B12480.116;42436 B\
    12480.99;42486 B12480.125;42543 B12480.100;42647 B12480.117;42767 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10607 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2094025) 67108864, degreeTerms% "10607 1;10\
    613 -1;18768 -1;20532 -1;20570 -1;21331 -1;27356 -1;29460 -1;29527 -1;31963 -1;28632 -1;30\
    061 -1;32934 -1;34157 -1;37362 -1;37687 -1;39565 -1;40153 -1;28781 -1;32973 -1;30085 -1;34\
    225 -1;37409 -1;39644 -1;37720 -1;40226 -1;41031 -1;41318 -1;41371 -1;42006 -1;42185 -1;42\
    437 -1;42540 -1;42768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10613 B12480.69;18768 B12480.70;20532 B12480.71;20570 B12480.72;21331 B12480.73;27356 B12480.1\
    39;29460 B12480.75;29527 B12480.76;31963 B12480.77;28632 B12480.78;30061 B12480.79;32934 B1248\
    0.80;34157 B12480.81;37362 B12480.82;37687 B12480.83;39565 B12480.84;40153 B12480.85;28781 B12\
    480.86;32973 B12480.87;30085 B12480.88;34225 B12480.89;37409 B12480.140;39644 B12480.91;37720 \
    B12480.92;40226 B12480.93;41031 B12480.94;41318 B12480.95;41371 B12480.141;42006 B12480.142;42\
    185 B12480.98;42437 B12480.99;42540 B12480.100;42768 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10607 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1560293) 33554432, degreeTerms% "10607 1;10\
    612 -1;19193 -1;20532 -1;21160 -1;21331 -1;27925 -1;29460 -1;31807 -1;31963 -1;28024 -1;30\
    061 -1;33506 -1;34157 -1;35817 -1;37687 -1;39975 -1;40153 -1;32723 -1;32973 -1;33948 -1;34\
    225 -1;39293 -1;39644 -1;40033 -1;40226 -1;41163 -1;41318 -1;41947 -1;42006 -1;42372 -1;42\
    437 -1;42648 -1;42768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10612 B12480.69;19193 B12480.102;20532 B12480.71;21160 B12480.143;21331 B12480.73;27925 B12480\
    .104;29460 B12480.75;31807 B12480.105;31963 B12480.77;28024 B12480.106;30061 B12480.79;33506 B\
    12480.107;34157 B12480.81;35817 B12480.108;37687 B12480.83;39975 B12480.109;40153 B12480.85;32\
    723 B12480.110;32973 B12480.87;33948 B12480.111;34225 B12480.89;39293 B12480.112;39644 B12480.\
    91;40033 B12480.113;40226 B12480.93;41163 B12480.114;41318 B12480.95;41947 B12480.115;42006 B1\
    2480.142;42372 B12480.116;42437 B12480.99;42648 B12480.117;42768 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10607 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2994399) 67108864, degreeTerms% "10607 1;10\
    611 -1;19620 -1;20570 -1;21160 -1;21331 -1;29009 -1;29527 -1;31807 -1;31963 -1;32678 -1;32\
    934 -1;33506 -1;34157 -1;39227 -1;39565 -1;39975 -1;40153 -1;29361 -1;30085 -1;33948 -1;34\
    225 -1;37607 -1;37720 -1;40033 -1;40226 -1;41204 -1;41371 -1;41947 -1;42006 -1;42483 -1;42\
    540 -1;42648 -1;42768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10611 B12480.69;19620 B12480.118;20570 B12480.72;21160 B12480.143;21331 B12480.73;29009 B12480\
    .145;29527 B12480.76;31807 B12480.105;31963 B12480.77;32678 B12480.120;32934 B12480.80;33506 B\
    12480.107;34157 B12480.81;39227 B12480.121;39565 B12480.84;39975 B12480.109;40153 B12480.85;29\
    361 B12480.122;30085 B12480.88;33948 B12480.111;34225 B12480.89;37607 B12480.146;37720 B12480.\
    92;40033 B12480.113;40226 B12480.93;41204 B12480.124;41371 B12480.141;41947 B12480.115;42006 B\
    12480.142;42483 B12480.125;42540 B12480.100;42648 B12480.117;42768 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10607 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-519445) 33554432, degreeTerms% "10607 1;10610 -\
    1;25806 -1;27356 -1;27925 -1;29460 -1;29009 -1;29527 -1;31807 -1;31963 -1;33190 -1;37362 -1;35\
    817 -1;37687 -1;39227 -1;39565 -1;39975 -1;40153 -1;37100 -1;37409 -1;39293 -1;39644 -1;37607 \
    -1;37720 -1;40033 -1;40226 -1;42121 -1;42185 -1;42372 -1;42437 -1;42483 -1;42540 -1;42648 -1;4\
    2768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10610 B12480.69;25806 B12480.126;27356 B12480.139;27925 B12480.104;29460 B12480.75;29009 B1248\
    0.145;29527 B12480.76;31807 B12480.105;31963 B12480.77;33190 B12480.127;37362 B12480.82;35817 \
    B12480.108;37687 B12480.83;39227 B12480.121;39565 B12480.84;39975 B12480.109;40153 B12480.85;3\
    7100 B12480.128;37409 B12480.140;39293 B12480.112;39644 B12480.91;37607 B12480.146;37720 B1248\
    0.92;40033 B12480.113;40226 B12480.93;42121 B12480.137;42185 B12480.98;42372 B12480.116;42437 \
    B12480.99;42483 B12480.125;42540 B12480.100;42648 B12480.117;42768 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10607 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3598311) 67108864, degreeTerms% "10607 1;10\
    609 -1;26650 -1;28632 -1;28024 -1;30061 -1;32678 -1;32934 -1;33506 -1;34157 -1;33190 -1;37\
    362 -1;35817 -1;37687 -1;39227 -1;39565 -1;39975 -1;40153 -1;39167 -1;41031 -1;41163 -1;41\
    318 -1;41204 -1;41371 -1;41947 -1;42006 -1;42121 -1;42185 -1;42372 -1;42437 -1;42483 -1;42\
    540 -1;42648 -1;42768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10609 B12480.69;26650 B12480.130;28632 B12480.78;28024 B12480.106;30061 B12480.79;32678 B12480\
    .120;32934 B12480.80;33506 B12480.107;34157 B12480.81;33190 B12480.127;37362 B12480.82;35817 B\
    12480.108;37687 B12480.83;39227 B12480.121;39565 B12480.84;39975 B12480.109;40153 B12480.85;39\
    167 B12480.131;41031 B12480.94;41163 B12480.114;41318 B12480.95;41204 B12480.124;41371 B12480.\
    141;41947 B12480.115;42006 B12480.142;42121 B12480.137;42185 B12480.98;42372 B12480.116;42437 \
    B12480.99;42483 B12480.125;42540 B12480.100;42648 B12480.117;42768 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10607 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1237073) 67108864, degreeTerms% "10607 1;10\
    608 -1;28140 -1;28781 -1;32723 -1;32973 -1;29361 -1;30085 -1;33948 -1;34225 -1;37100 -1;37\
    409 -1;39293 -1;39644 -1;37607 -1;37720 -1;40033 -1;40226 -1;39167 -1;41031 -1;41163 -1;41\
    318 -1;41204 -1;41371 -1;41947 -1;42006 -1;42121 -1;42185 -1;42372 -1;42437 -1;42483 -1;42\
    540 -1;42648 -1;42768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10608 B12480.69;28140 B12480.132;28781 B12480.86;32723 B12480.110;32973 B12480.87;29361 B12480\
    .122;30085 B12480.88;33948 B12480.111;34225 B12480.89;37100 B12480.128;37409 B12480.140;39293 \
    B12480.112;39644 B12480.91;37607 B12480.146;37720 B12480.92;40033 B12480.113;40226 B12480.93;3\
    9167 B12480.131;41031 B12480.94;41163 B12480.114;41318 B12480.95;41204 B12480.124;41371 B12480\
    .141;41947 B12480.115;42006 B12480.142;42121 B12480.137;42185 B12480.98;42372 B12480.116;4243\
    7 B12480.99;42483 B12480.125;42540 B12480.100;42648 B12480.117;42768 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10614 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-630049) 67108864, degreeTerms% "10614 1;10620 -\
    1;18769 -1;20533 -1;20571 -1;21332 -1;27360 -1;29461 -1;29529 -1;31964 -1;28630 -1;30060 -1;32\
    933 -1;34156 -1;37364 -1;37688 -1;39566 -1;40154 -1;28782 -1;32974 -1;30086 -1;34226 -1;37411 \
    -1;39645 -1;37721 -1;40227 -1;41030 -1;41317 -1;41371 -1;42006 -1;42186 -1;42438 -1;42541 -1;4\
    2769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10620 B12480.69;18769 B12480.70;20533 B12480.71;20571 B12480.72;21332 B12480.73;27360 B12480.1\
    39;29461 B12480.75;29529 B12480.76;31964 B12480.77;28630 B12480.78;30060 B12480.79;32933 B1248\
    0.80;34156 B12480.81;37364 B12480.82;37688 B12480.83;39566 B12480.84;40154 B12480.85;28782 B12\
    480.86;32974 B12480.87;30086 B12480.88;34226 B12480.89;37411 B12480.140;39645 B12480.91;37721 \
    B12480.92;40227 B12480.93;41030 B12480.94;41317 B12480.95;41371 B12480.96;42006 B12480.97;4218\
    6 B12480.98;42438 B12480.99;42541 B12480.100;42769 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10614 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-293691) 33554432, degreeTerms% "10614 1;10\
    619 -1;19194 -1;20533 -1;21164 -1;21332 -1;27927 -1;29461 -1;31809 -1;31964 -1;28022 -1;30\
    060 -1;33504 -1;34156 -1;35823 -1;37688 -1;39976 -1;40154 -1;32724 -1;32974 -1;33949 -1;34\
    226 -1;39294 -1;39645 -1;40034 -1;40227 -1;41162 -1;41317 -1;41946 -1;42006 -1;42373 -1;42\
    438 -1;42649 -1;42769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10619 B12480.69;19194 B12480.102;20533 B12480.71;21164 B12480.143;21332 B12480.73;27927 B12480\
    .104;29461 B12480.75;31809 B12480.105;31964 B12480.77;28022 B12480.106;30060 B12480.79;33504 B\
    12480.107;34156 B12480.81;35823 B12480.108;37688 B12480.83;39976 B12480.109;40154 B12480.85;32\
    724 B12480.110;32974 B12480.87;33949 B12480.111;34226 B12480.89;39294 B12480.112;39645 B12480.\
    91;40034 B12480.113;40227 B12480.93;41162 B12480.114;41317 B12480.95;41946 B12480.115;42006 B1\
    2480.97;42373 B12480.116;42438 B12480.99;42649 B12480.117;42769 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10614 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-24251) 2097152, degreeTerms% "10614 1;1061\
    8 -1;19628 -1;20571 -1;21164 -1;21332 -1;29026 -1;29529 -1;31809 -1;31964 -1;32676 -1;3293\
    3 -1;33504 -1;34156 -1;39228 -1;39566 -1;39976 -1;40154 -1;29378 -1;30086 -1;33949 -1;3422\
    6 -1;37627 -1;37721 -1;40034 -1;40227 -1;41203 -1;41371 -1;41946 -1;42006 -1;42484 -1;4254\
    1 -1;42649 -1;42769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10618 B12480.69;19628 B12480.118;20571 B12480.72;21164 B12480.143;21332 B12480.73;29026 B12480\
    .119;29529 B12480.76;31809 B12480.105;31964 B12480.77;32676 B12480.120;32933 B12480.80;33504 B\
    12480.107;34156 B12480.81;39228 B12480.121;39566 B12480.84;39976 B12480.109;40154 B12480.85;29\
    378 B12480.122;30086 B12480.88;33949 B12480.111;34226 B12480.89;37627 B12480.123;37721 B12480.\
    92;40034 B12480.113;40227 B12480.93;41203 B12480.124;41371 B12480.96;41946 B12480.115;42006 B1\
    2480.97;42484 B12480.125;42541 B12480.100;42649 B12480.117;42769 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10614 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-950599) 33554432, degreeTerms% "10614 1;10\
    617 -1;25831 -1;27360 -1;27927 -1;29461 -1;29026 -1;29529 -1;31809 -1;31964 -1;33211 -1;37\
    364 -1;35823 -1;37688 -1;39228 -1;39566 -1;39976 -1;40154 -1;37102 -1;37411 -1;39294 -1;39\
    645 -1;37627 -1;37721 -1;40034 -1;40227 -1;42122 -1;42186 -1;42373 -1;42438 -1;42484 -1;42\
    541 -1;42649 -1;42769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10617 B12480.69;25831 B12480.126;27360 B12480.139;27927 B12480.104;29461 B12480.75;29026 B1248\
    0.119;29529 B12480.76;31809 B12480.105;31964 B12480.77;33211 B12480.127;37364 B12480.82;35823 \
    B12480.108;37688 B12480.83;39228 B12480.121;39566 B12480.84;39976 B12480.109;40154 B12480.85;3\
    7102 B12480.128;37411 B12480.140;39294 B12480.112;39645 B12480.91;37627 B12480.123;37721 B1248\
    0.92;40034 B12480.113;40227 B12480.93;42122 B12480.129;42186 B12480.98;42373 B12480.116;42438 \
    B12480.99;42484 B12480.125;42541 B12480.100;42649 B12480.117;42769 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10614 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-130907) 67108864, degreeTerms% "10614 1;10\
    616 -1;26614 -1;28630 -1;28022 -1;30060 -1;32676 -1;32933 -1;33504 -1;34156 -1;33211 -1;37\
    364 -1;35823 -1;37688 -1;39228 -1;39566 -1;39976 -1;40154 -1;39137 -1;41030 -1;41162 -1;41\
    317 -1;41203 -1;41371 -1;41946 -1;42006 -1;42122 -1;42186 -1;42373 -1;42438 -1;42484 -1;42\
    541 -1;42649 -1;42769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10616 B12480.69;26614 B12480.130;28630 B12480.78;28022 B12480.106;30060 B12480.79;32676 B12480\
    .120;32933 B12480.80;33504 B12480.107;34156 B12480.81;33211 B12480.127;37364 B12480.82;35823 B\
    12480.108;37688 B12480.83;39228 B12480.121;39566 B12480.84;39976 B12480.109;40154 B12480.85;39\
    137 B12480.131;41030 B12480.94;41162 B12480.114;41317 B12480.95;41203 B12480.124;41371 B12480.\
    96;41946 B12480.115;42006 B12480.97;42122 B12480.129;42186 B12480.98;42373 B12480.116;42438 B1\
    2480.99;42484 B12480.125;42541 B12480.100;42649 B12480.117;42769 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10614 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-102653) 4194304, degreeTerms% "10614 1;10615 -\
    1;28141 -1;28782 -1;32724 -1;32974 -1;29378 -1;30086 -1;33949 -1;34226 -1;37102 -1;37411 -1;39\
    294 -1;39645 -1;37627 -1;37721 -1;40034 -1;40227 -1;39137 -1;41030 -1;41162 -1;41317 -1;41203 \
    -1;41371 -1;41946 -1;42006 -1;42122 -1;42186 -1;42373 -1;42438 -1;42484 -1;42541 -1;42649 -1;4\
    2769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10615 B12480.69;28141 B12480.132;28782 B12480.86;32724 B12480.110;32974 B12480.87;29378 B12480\
    .122;30086 B12480.88;33949 B12480.111;34226 B12480.89;37102 B12480.128;37411 B12480.140;39294 \
    B12480.112;39645 B12480.91;37627 B12480.123;37721 B12480.92;40034 B12480.113;40227 B12480.93;3\
    9137 B12480.131;41030 B12480.94;41162 B12480.114;41317 B12480.95;41203 B12480.124;41371 B12480\
    .96;41946 B12480.115;42006 B12480.97;42122 B12480.129;42186 B12480.98;42373 B12480.116;42438 B\
    12480.99;42484 B12480.125;42541 B12480.100;42649 B12480.117;42769 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10621 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1531521) 67108864, degreeTerms% "10621 1;1\
    0627 -1;18776 -1;20534 -1;20582 -1;21333 -1;27365 -1;29463 -1;29541 -1;31966 -1;28633 -1;3\
    0031 -1;32936 -1;34159 -1;37373 -1;37675 -1;39569 -1;40164 -1;28820 -1;32994 -1;30117 -1;3\
    4250 -1;37422 -1;39660 -1;37730 -1;40238 -1;41042 -1;41327 -1;41384 -1;42012 -1;42208 -1;4\
    2439 -1;42551 -1;42770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10627 B12480.69;18776 B12480.70;20534 B12480.71;20582 B12480.72;21333 B12480.73;27365 B12480.7\
    4;29463 B12480.75;29541 B12480.76;31966 B12480.77;28633 B12480.78;30031 B12480.135;32936 B1248\
    0.80;34159 B12480.81;37373 B12480.82;37675 B12480.136;39569 B12480.84;40164 B12480.85;28820 B1\
    2480.86;32994 B12480.87;30117 B12480.88;34250 B12480.89;37422 B12480.90;39660 B12480.91;37730 \
    B12480.92;40238 B12480.93;41042 B12480.94;41327 B12480.95;41384 B12480.96;42012 B12480.97;4220\
    8 B12480.98;42439 B12480.99;42551 B12480.100;42770 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12656
end
end
end

/- ENReplay.Batches.Degree.B0198 -/
section
/- ENReplay.Batches.Degree.B0198 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12672


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10621 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-184653) 8388608, degreeTerms% "10621 1;1062\
    6 -1;19153 -1;20534 -1;21131 -1;21333 -1;27889 -1;29463 -1;31811 -1;31966 -1;27976 -1;3003\
    1 -1;33452 -1;34159 -1;35798 -1;37675 -1;39977 -1;40164 -1;32746 -1;32994 -1;33932 -1;3425\
    0 -1;39309 -1;39660 -1;40050 -1;40238 -1;41166 -1;41327 -1;41950 -1;42012 -1;42374 -1;4243\
    9 -1;42650 -1;42770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10626 B12672.0;19153 B12672.1;20534 B12672.2;21131 B12672.3;21333 B12672.4;27889 B12672.5;2946\
    3 B12672.6;31811 B12672.7;31966 B12672.8;27976 B12672.9;30031 B12672.10;33452 B12672.11;34159 \
    B12672.12;35798 B12672.13;37675 B12672.14;39977 B12672.15;40164 B12672.16;32746 B12672.17;3299\
    4 B12672.18;33932 B12672.19;34250 B12672.20;39309 B12672.21;39660 B12672.22;40050 B12672.23;40\
    238 B12672.24;41166 B12672.25;41327 B12672.26;41950 B12672.27;42012 B12672.28;42374 B12672.29;\
    42439 B12672.30;42650 B12672.31;42770 B12672.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10621 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-612255) 33554432, degreeTerms% "10621 1;10625 -\
    1;19605 -1;20582 -1;21131 -1;21333 -1;29014 -1;29541 -1;31811 -1;31966 -1;32680 -1;32936 -1;33\
    452 -1;34159 -1;39231 -1;39569 -1;39977 -1;40164 -1;29347 -1;30117 -1;33932 -1;34250 -1;37614 \
    -1;37730 -1;40050 -1;40238 -1;41228 -1;41384 -1;41950 -1;42012 -1;42494 -1;42551 -1;42650 -1;4\
    2770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10625 B12672.0;19605 B12672.33;20582 B12672.34;21131 B12672.3;21333 B12672.4;29014 B12672\
      .35;29541 B12672.36;31811 B12672.7;31966 B12672.8;32680 B12672.37;32936 B12672.38;33452 \
      B12672.11;34159 B12672.12;39231 B12672.39;39569 B12672.40;39977 B12672.15;40164 B12672.1\
      6;29347 B12672.41;30117 B12672.42;33932 B12672.19;34250 B12672.20;37614 B12672.43;37730 \
      B12672.44;40050 B12672.23;40238 B12672.24;41228 B12672.45;41384 B12672.46;41950 B12672.2\
      7;42012 B12672.28;42494 B12672.47;42551 B12672.48;42650 B12672.31;42770 B12672.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10621 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-641963) 67108864, degreeTerms% "10621 1;10624 -\
    1;25832 -1;27365 -1;27889 -1;29463 -1;29014 -1;29541 -1;31811 -1;31966 -1;33224 -1;37373 -1;35\
    798 -1;37675 -1;39231 -1;39569 -1;39977 -1;40164 -1;37121 -1;37422 -1;39309 -1;39660 -1;37614 \
    -1;37730 -1;40050 -1;40238 -1;42130 -1;42208 -1;42374 -1;42439 -1;42494 -1;42551 -1;42650 -1;4\
    2770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10624 B12672.0;25832 B12672.49;27365 B12672.50;27889 B12672.5;29463 B12672.6;29014 B12672\
      .35;29541 B12672.36;31811 B12672.7;31966 B12672.8;33224 B12672.51;37373 B12672.52;35798 \
      B12672.13;37675 B12672.14;39231 B12672.39;39569 B12672.40;39977 B12672.15;40164 B12672.1\
      6;37121 B12672.53;37422 B12672.54;39309 B12672.21;39660 B12672.22;37614 B12672.43;37730 \
      B12672.44;40050 B12672.23;40238 B12672.24;42130 B12672.55;42208 B12672.56;42374 B12672.2\
      9;42439 B12672.30;42494 B12672.47;42551 B12672.48;42650 B12672.31;42770 B12672.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10621 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-572443) 16777216, degreeTerms% "10621 1;10623 -\
    1;26637 -1;28633 -1;27976 -1;30031 -1;32680 -1;32936 -1;33452 -1;34159 -1;33224 -1;37373 -1;35\
    798 -1;37675 -1;39231 -1;39569 -1;39977 -1;40164 -1;39183 -1;41042 -1;41166 -1;41327 -1;41228 \
    -1;41384 -1;41950 -1;42012 -1;42130 -1;42208 -1;42374 -1;42439 -1;42494 -1;42551 -1;42650 -1;4\
    2770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10623 B12672.0;26637 B12672.57;28633 B12672.58;27976 B12672.9;30031 B12672.10;32680 B12672.37;\
    32936 B12672.38;33452 B12672.11;34159 B12672.12;33224 B12672.51;37373 B12672.52;35798 B12672.1\
    3;37675 B12672.14;39231 B12672.39;39569 B12672.40;39977 B12672.15;40164 B12672.16;39183 B12672\
    .59;41042 B12672.60;41166 B12672.25;41327 B12672.26;41228 B12672.45;41384 B12672.46;41950 B126\
    72.27;42012 B12672.28;42130 B12672.55;42208 B12672.56;42374 B12672.29;42439 B12672.30;42494 B1\
    2672.47;42551 B12672.48;42650 B12672.31;42770 B12672.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10621 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-371283) 67108864, degreeTerms% "10621 1;10622 -\
    1;28169 -1;28820 -1;32746 -1;32994 -1;29347 -1;30117 -1;33932 -1;34250 -1;37121 -1;37422 -1;39\
    309 -1;39660 -1;37614 -1;37730 -1;40050 -1;40238 -1;39183 -1;41042 -1;41166 -1;41327 -1;41228 \
    -1;41384 -1;41950 -1;42012 -1;42130 -1;42208 -1;42374 -1;42439 -1;42494 -1;42551 -1;42650 -1;4\
    2770 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10622 B12672.0;28169 B12672.61;28820 B12672.62;32746 B12672.17;32994 B12672.18;29347 B126\
      72.41;30117 B12672.42;33932 B12672.19;34250 B12672.20;37121 B12672.53;37422 B12672.54;39\
      309 B12672.21;39660 B12672.22;37614 B12672.43;37730 B12672.44;40050 B12672.23;40238 B126\
      72.24;39183 B12672.59;41042 B12672.60;41166 B12672.25;41327 B12672.26;41228 B12672.45;41\
      384 B12672.46;41950 B12672.27;42012 B12672.28;42130 B12672.55;42208 B12672.56;42374 B126\
      72.29;42439 B12672.30;42494 B12672.47;42551 B12672.48;42650 B12672.31;42770 B12672.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10628 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (53707) 33554432, degreeTerms% "10628 1;1063\
    4 -1;18777 -1;20535 -1;20585 -1;21334 -1;27362 -1;29464 -1;29545 -1;31967 -1;28634 -1;3003\
    2 -1;32937 -1;34161 -1;37367 -1;37655 -1;39570 -1;40165 -1;28825 -1;32998 -1;30122 -1;3425\
    6 -1;37425 -1;39664 -1;37734 -1;40243 -1;41044 -1;41328 -1;41389 -1;42013 -1;42209 -1;4244\
    0 -1;42552 -1;42771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10634 B12672.0;18777 B12672.63;20535 B12672.2;20585 B12672.34;21334 B12672.4;27362 B12672\
      .50;29464 B12672.6;29545 B12672.36;31967 B12672.8;28634 B12672.58;30032 B12672.10;32937 \
      B12672.38;34161 B12672.12;37367 B12672.52;37655 B12672.14;39570 B12672.40;40165 B12672.1\
      6;28825 B12672.62;32998 B12672.18;30122 B12672.42;34256 B12672.20;37425 B12672.54;39664 \
      B12672.22;37734 B12672.44;40243 B12672.24;41044 B12672.60;41328 B12672.26;41389 B12672.4\
      6;42013 B12672.28;42209 B12672.56;42440 B12672.30;42552 B12672.64;42771 B12672.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10628 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-717751) 33554432, degreeTerms% "10628 1;10633 -\
    1;19154 -1;20535 -1;21133 -1;21334 -1;27880 -1;29464 -1;31812 -1;31967 -1;27977 -1;30032 -1;33\
    454 -1;34161 -1;35777 -1;37655 -1;39979 -1;40165 -1;32751 -1;32998 -1;33942 -1;34256 -1;39313 \
    -1;39664 -1;40055 -1;40243 -1;41169 -1;41328 -1;41953 -1;42013 -1;42375 -1;42440 -1;42651 -1;4\
    2771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10633 B12672.0;19154 B12672.1;20535 B12672.2;21133 B12672.3;21334 B12672.4;27880 B12672.5;2946\
    4 B12672.6;31812 B12672.7;31967 B12672.8;27977 B12672.9;30032 B12672.10;33454 B12672.11;34161 \
    B12672.12;35777 B12672.13;37655 B12672.14;39979 B12672.15;40165 B12672.16;32751 B12672.17;3299\
    8 B12672.18;33942 B12672.19;34256 B12672.20;39313 B12672.21;39664 B12672.22;40055 B12672.23;40\
    243 B12672.24;41169 B12672.25;41328 B12672.26;41953 B12672.27;42013 B12672.28;42375 B12672.29;\
    42440 B12672.30;42651 B12672.31;42771 B12672.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10628 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-489425) 67108864, degreeTerms% "10628 1;10632 -\
    1;19613 -1;20585 -1;21133 -1;21334 -1;29020 -1;29545 -1;31812 -1;31967 -1;32681 -1;32937 -1;33\
    454 -1;34161 -1;39232 -1;39570 -1;39979 -1;40165 -1;29357 -1;30122 -1;33942 -1;34256 -1;37620 \
    -1;37734 -1;40055 -1;40243 -1;41233 -1;41389 -1;41953 -1;42013 -1;42495 -1;42552 -1;42651 -1;4\
    2771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10632 B12672.0;19613 B12672.33;20585 B12672.34;21133 B12672.3;21334 B12672.4;29020 B12672\
      .35;29545 B12672.36;31812 B12672.7;31967 B12672.8;32681 B12672.37;32937 B12672.38;33454 \
      B12672.11;34161 B12672.12;39232 B12672.39;39570 B12672.40;39979 B12672.15;40165 B12672.1\
      6;29357 B12672.41;30122 B12672.42;33942 B12672.19;34256 B12672.20;37620 B12672.43;37734 \
      B12672.44;40055 B12672.23;40243 B12672.24;41233 B12672.45;41389 B12672.46;41953 B12672.2\
      7;42013 B12672.28;42495 B12672.65;42552 B12672.64;42651 B12672.31;42771 B12672.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10628 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-201703) 67108864, degreeTerms% "10628 1;10631 -\
    1;25799 -1;27362 -1;27880 -1;29464 -1;29020 -1;29545 -1;31812 -1;31967 -1;33170 -1;37367 -1;35\
    777 -1;37655 -1;39232 -1;39570 -1;39979 -1;40165 -1;37113 -1;37425 -1;39313 -1;39664 -1;37620 \
    -1;37734 -1;40055 -1;40243 -1;42098 -1;42209 -1;42375 -1;42440 -1;42495 -1;42552 -1;42651 -1;4\
    2771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10631 B12672.0;25799 B12672.49;27362 B12672.50;27880 B12672.5;29464 B12672.6;29020 B12672\
      .35;29545 B12672.36;31812 B12672.7;31967 B12672.8;33170 B12672.51;37367 B12672.52;35777 \
      B12672.13;37655 B12672.14;39232 B12672.39;39570 B12672.40;39979 B12672.15;40165 B12672.1\
      6;37113 B12672.66;37425 B12672.54;39313 B12672.21;39664 B12672.22;37620 B12672.43;37734 \
      B12672.44;40055 B12672.23;40243 B12672.24;42098 B12672.67;42209 B12672.56;42375 B12672.2\
      9;42440 B12672.30;42495 B12672.65;42552 B12672.64;42651 B12672.31;42771 B12672.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10628 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-498805) 67108864, degreeTerms% "10628 1;10630 -\
    1;26632 -1;28634 -1;27977 -1;30032 -1;32681 -1;32937 -1;33454 -1;34161 -1;33170 -1;37367 -1;35\
    777 -1;37655 -1;39232 -1;39570 -1;39979 -1;40165 -1;39176 -1;41044 -1;41169 -1;41328 -1;41233 \
    -1;41389 -1;41953 -1;42013 -1;42098 -1;42209 -1;42375 -1;42440 -1;42495 -1;42552 -1;42651 -1;4\
    2771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10630 B12672.0;26632 B12672.57;28634 B12672.58;27977 B12672.9;30032 B12672.10;32681 B12672.37;\
    32937 B12672.38;33454 B12672.11;34161 B12672.12;33170 B12672.51;37367 B12672.52;35777 B12672.1\
    3;37655 B12672.14;39232 B12672.39;39570 B12672.40;39979 B12672.15;40165 B12672.16;39176 B12672\
    .59;41044 B12672.60;41169 B12672.25;41328 B12672.26;41233 B12672.45;41389 B12672.46;41953 B126\
    72.27;42013 B12672.28;42098 B12672.67;42209 B12672.56;42375 B12672.29;42440 B12672.30;42495 B1\
    2672.65;42552 B12672.64;42651 B12672.31;42771 B12672.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10628 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-163539) 16777216, degreeTerms% "10628 1;10\
    629 -1;28174 -1;28825 -1;32751 -1;32998 -1;29357 -1;30122 -1;33942 -1;34256 -1;37113 -1;37\
    425 -1;39313 -1;39664 -1;37620 -1;37734 -1;40055 -1;40243 -1;39176 -1;41044 -1;41169 -1;41\
    328 -1;41233 -1;41389 -1;41953 -1;42013 -1;42098 -1;42209 -1;42375 -1;42440 -1;42495 -1;42\
    552 -1;42651 -1;42771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10629 B12672.0;28174 B12672.61;28825 B12672.62;32751 B12672.17;32998 B12672.18;29357 B126\
      72.41;30122 B12672.42;33942 B12672.19;34256 B12672.20;37113 B12672.66;37425 B12672.54;39\
      313 B12672.21;39664 B12672.22;37620 B12672.43;37734 B12672.44;40055 B12672.23;40243 B126\
      72.24;39176 B12672.59;41044 B12672.60;41169 B12672.25;41328 B12672.26;41233 B12672.45;41\
      389 B12672.46;41953 B12672.27;42013 B12672.28;42098 B12672.67;42209 B12672.56;42375 B126\
      72.29;42440 B12672.30;42495 B12672.65;42552 B12672.64;42651 B12672.31;42771 B12672.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10635 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-844161) 67108864, degreeTerms% "10635 1;10\
    641 -1;18778 -1;20536 -1;20586 -1;21335 -1;27366 -1;29466 -1;29546 -1;31968 -1;28635 -1;30\
    034 -1;32938 -1;34162 -1;37374 -1;37676 -1;39571 -1;40166 -1;28823 -1;32997 -1;30121 -1;34\
    255 -1;37426 -1;39665 -1;37735 -1;40244 -1;41043 -1;41329 -1;41388 -1;42014 -1;42210 -1;42\
    441 -1;42553 -1;42772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10641 B12672.0;18778 B12672.63;20536 B12672.2;20586 B12672.34;21335 B12672.4;27366 B12672\
      .50;29466 B12672.6;29546 B12672.36;31968 B12672.8;28635 B12672.58;30034 B12672.10;32938 \
      B12672.38;34162 B12672.12;37374 B12672.52;37676 B12672.14;39571 B12672.40;40166 B12672.1\
      6;28823 B12672.62;32997 B12672.18;30121 B12672.42;34255 B12672.20;37426 B12672.54;39665 \
      B12672.22;37735 B12672.44;40244 B12672.24;41043 B12672.60;41329 B12672.26;41388 B12672.4\
      6;42014 B12672.28;42210 B12672.56;42441 B12672.30;42553 B12672.64;42772 B12672.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10635 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-79665) 33554432, degreeTerms% "10635 1;10640 -\
    1;19155 -1;20536 -1;21134 -1;21335 -1;27891 -1;29466 -1;31814 -1;31968 -1;27979 -1;30034 -1;33\
    455 -1;34162 -1;35792 -1;37676 -1;39980 -1;40166 -1;32749 -1;32997 -1;33940 -1;34255 -1;39314 \
    -1;39665 -1;40056 -1;40244 -1;41168 -1;41329 -1;41952 -1;42014 -1;42376 -1;42441 -1;42652 -1;4\
    2772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10640 B12672.0;19155 B12672.1;20536 B12672.2;21134 B12672.3;21335 B12672.4;27891 B12672.5;2946\
    6 B12672.6;31814 B12672.7;31968 B12672.8;27979 B12672.9;30034 B12672.10;33455 B12672.11;34162 \
    B12672.12;35792 B12672.13;37676 B12672.14;39980 B12672.15;40166 B12672.16;32749 B12672.17;3299\
    7 B12672.18;33940 B12672.19;34255 B12672.20;39314 B12672.21;39665 B12672.22;40056 B12672.23;40\
    244 B12672.24;41168 B12672.25;41329 B12672.26;41952 B12672.27;42014 B12672.28;42376 B12672.29;\
    42441 B12672.30;42652 B12672.31;42772 B12672.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10635 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-116769) 16777216, degreeTerms% "10635 1;10\
    639 -1;19614 -1;20586 -1;21134 -1;21335 -1;29022 -1;29546 -1;31814 -1;31968 -1;32682 -1;32\
    938 -1;33455 -1;34162 -1;39233 -1;39571 -1;39980 -1;40166 -1;29355 -1;30121 -1;33940 -1;34\
    255 -1;37622 -1;37735 -1;40056 -1;40244 -1;41232 -1;41388 -1;41952 -1;42014 -1;42496 -1;42\
    553 -1;42652 -1;42772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10639 B12672.0;19614 B12672.33;20586 B12672.34;21134 B12672.3;21335 B12672.4;29022 B12672\
      .35;29546 B12672.36;31814 B12672.7;31968 B12672.8;32682 B12672.37;32938 B12672.38;33455 \
      B12672.11;34162 B12672.12;39233 B12672.39;39571 B12672.40;39980 B12672.15;40166 B12672.1\
      6;29355 B12672.41;30121 B12672.42;33940 B12672.19;34255 B12672.20;37622 B12672.43;37735 \
      B12672.44;40056 B12672.23;40244 B12672.24;41232 B12672.45;41388 B12672.46;41952 B12672.2\
      7;42014 B12672.28;42496 B12672.65;42553 B12672.64;42652 B12672.31;42772 B12672.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10635 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-532761) 67108864, degreeTerms% "10635 1;10\
    638 -1;25833 -1;27366 -1;27891 -1;29466 -1;29022 -1;29546 -1;31814 -1;31968 -1;33222 -1;37\
    374 -1;35792 -1;37676 -1;39233 -1;39571 -1;39980 -1;40166 -1;37123 -1;37426 -1;39314 -1;39\
    665 -1;37622 -1;37735 -1;40056 -1;40244 -1;42131 -1;42210 -1;42376 -1;42441 -1;42496 -1;42\
    553 -1;42652 -1;42772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10638 B12672.0;25833 B12672.49;27366 B12672.50;27891 B12672.5;29466 B12672.6;29022 B12672\
      .35;29546 B12672.36;31814 B12672.7;31968 B12672.8;33222 B12672.51;37374 B12672.52;35792 \
      B12672.13;37676 B12672.14;39233 B12672.39;39571 B12672.40;39980 B12672.15;40166 B12672.1\
      6;37123 B12672.53;37426 B12672.54;39314 B12672.21;39665 B12672.22;37622 B12672.43;37735 \
      B12672.44;40056 B12672.23;40244 B12672.24;42131 B12672.67;42210 B12672.56;42376 B12672.2\
      9;42441 B12672.30;42496 B12672.65;42553 B12672.64;42652 B12672.31;42772 B12672.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10635 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-749863) 67108864, degreeTerms% "10635 1;10\
    637 -1;26638 -1;28635 -1;27979 -1;30034 -1;32682 -1;32938 -1;33455 -1;34162 -1;33222 -1;37\
    374 -1;35792 -1;37676 -1;39233 -1;39571 -1;39980 -1;40166 -1;39158 -1;41043 -1;41168 -1;41\
    329 -1;41232 -1;41388 -1;41952 -1;42014 -1;42131 -1;42210 -1;42376 -1;42441 -1;42496 -1;42\
    553 -1;42652 -1;42772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10637 B12672.0;26638 B12672.57;28635 B12672.58;27979 B12672.9;30034 B12672.10;32682 B12672.37;\
    32938 B12672.38;33455 B12672.11;34162 B12672.12;33222 B12672.51;37374 B12672.52;35792 B12672.1\
    3;37676 B12672.14;39233 B12672.39;39571 B12672.40;39980 B12672.15;40166 B12672.16;39158 B12672\
    .59;41043 B12672.60;41168 B12672.25;41329 B12672.26;41232 B12672.45;41388 B12672.46;41952 B126\
    72.27;42014 B12672.28;42131 B12672.67;42210 B12672.56;42376 B12672.29;42441 B12672.30;42496 B1\
    2672.65;42553 B12672.64;42652 B12672.31;42772 B12672.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12688


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10635 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-714385) 33554432, degreeTerms% "10635 1;10636 -\
    1;28172 -1;28823 -1;32749 -1;32997 -1;29355 -1;30121 -1;33940 -1;34255 -1;37123 -1;37426 -1;39\
    314 -1;39665 -1;37622 -1;37735 -1;40056 -1;40244 -1;39158 -1;41043 -1;41168 -1;41329 -1;41232 \
    -1;41388 -1;41952 -1;42014 -1;42131 -1;42210 -1;42376 -1;42441 -1;42496 -1;42553 -1;42652 -1;4\
    2772 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10636 B12672.0;28172 B12672.61;28823 B12672.62;32749 B12672.17;32997 B12672.18;29355 B126\
      72.41;30121 B12672.42;33940 B12672.19;34255 B12672.20;37123 B12672.53;37426 B12672.54;39\
      314 B12672.21;39665 B12672.22;37622 B12672.43;37735 B12672.44;40056 B12672.23;40244 B126\
      72.24;39158 B12672.59;41043 B12672.60;41168 B12672.25;41329 B12672.26;41232 B12672.45;41\
      388 B12672.46;41952 B12672.27;42014 B12672.28;42131 B12672.67;42210 B12672.56;42376 B126\
      72.29;42441 B12672.30;42496 B12672.65;42553 B12672.64;42652 B12672.31;42772 B12672.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10642 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1393953) 67108864, degreeTerms% "10642 1;10\
    648 -1;18779 -1;20537 -1;20583 -1;21336 -1;27367 -1;29467 -1;29542 -1;31969 -1;28638 -1;30\
    041 -1;32940 -1;34165 -1;37375 -1;37680 -1;39573 -1;40170 -1;28821 -1;32995 -1;30119 -1;34\
    252 -1;37423 -1;39661 -1;37732 -1;40240 -1;41046 -1;41333 -1;41387 -1;42019 -1;42211 -1;42\
    442 -1;42552 -1;42773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10648 B12672.0;18779 B12672.63;20537 B12672.2;20583 B12672.34;21336 B12672.4;27367 B12672\
      .50;29467 B12672.6;29542 B12672.36;31969 B12672.8;28638 B12672.58;30041 B12672.10;32940 \
      B12672.38;34165 B12672.12;37375 B12672.52;37680 B12672.14;39573 B12672.40;40170 B12672.1\
      6;28821 B12672.62;32995 B12672.18;30119 B12672.42;34252 B12672.20;37423 B12672.54;39661 \
      B12672.22;37732 B12672.44;40240 B12672.24;41046 B12672.60;41333 B12672.26;41387 B12672.4\
      6;42019 B12672.28;42211 B12672.56;42442 B12672.30;42552 B12672.48;42773 B12672.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10642 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1848073) 67108864, degreeTerms% "10642 1;10\
    647 -1;19160 -1;20537 -1;21136 -1;21336 -1;27895 -1;29467 -1;31815 -1;31969 -1;27985 -1;30\
    041 -1;33461 -1;34165 -1;35801 -1;37680 -1;39982 -1;40170 -1;32747 -1;32995 -1;33934 -1;34\
    252 -1;39310 -1;39661 -1;40052 -1;40240 -1;41171 -1;41333 -1;41956 -1;42019 -1;42377 -1;42\
    442 -1;42653 -1;42773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10647 B12672.0;19160 B12672.1;20537 B12672.2;21136 B12672.3;21336 B12672.4;27895 B12672.5;2946\
    7 B12672.6;31815 B12672.7;31969 B12672.8;27985 B12672.9;30041 B12672.10;33461 B12672.11;34165 \
    B12672.12;35801 B12672.13;37680 B12672.14;39982 B12672.15;40170 B12672.16;32747 B12672.17;3299\
    5 B12672.18;33934 B12672.19;34252 B12672.20;39310 B12672.21;39661 B12672.22;40052 B12672.23;40\
    240 B12672.24;41171 B12672.25;41333 B12672.26;41956 B12672.27;42019 B12672.28;42377 B12672.29;\
    42442 B12672.30;42653 B12672.31;42773 B12672.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10642 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-771453) 33554432, degreeTerms% "10642 1;10646 -\
    1;19606 -1;20583 -1;21136 -1;21336 -1;29004 -1;29542 -1;31815 -1;31969 -1;32685 -1;32940 -1;33\
    461 -1;34165 -1;39235 -1;39573 -1;39982 -1;40170 -1;29348 -1;30119 -1;33934 -1;34252 -1;37603 \
    -1;37732 -1;40052 -1;40240 -1;41231 -1;41387 -1;41956 -1;42019 -1;42495 -1;42552 -1;42653 -1;4\
    2773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10646 B12672.0;19606 B12672.33;20583 B12672.34;21136 B12672.3;21336 B12672.4;29004 B12672\
      .35;29542 B12672.36;31815 B12672.7;31969 B12672.8;32685 B12672.37;32940 B12672.38;33461 \
      B12672.11;34165 B12672.12;39235 B12672.39;39573 B12672.40;39982 B12672.15;40170 B12672.1\
      6;29348 B12672.41;30119 B12672.42;33934 B12672.19;34252 B12672.20;37603 B12672.43;37732 \
      B12672.44;40052 B12672.23;40240 B12672.24;41231 B12672.45;41387 B12672.46;41956 B12672.2\
      7;42019 B12672.28;42495 B12672.47;42552 B12672.48;42653 B12672.31;42773 B12672.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10642 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2080183) 67108864, degreeTerms% "10642 1;10\
    645 -1;25807 -1;27367 -1;27895 -1;29467 -1;29004 -1;29542 -1;31815 -1;31969 -1;33189 -1;37\
    375 -1;35801 -1;37680 -1;39235 -1;39573 -1;39982 -1;40170 -1;37105 -1;37423 -1;39310 -1;39\
    661 -1;37603 -1;37732 -1;40052 -1;40240 -1;42120 -1;42211 -1;42377 -1;42442 -1;42495 -1;42\
    552 -1;42653 -1;42773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10645 B12672.0;25807 B12672.49;27367 B12672.50;27895 B12672.5;29467 B12672.6;29004 B12672\
      .35;29542 B12672.36;31815 B12672.7;31969 B12672.8;33189 B12672.51;37375 B12672.52;35801 \
      B12672.13;37680 B12672.14;39235 B12672.39;39573 B12672.40;39982 B12672.15;40170 B12672.1\
      6;37105 B12672.66;37423 B12672.54;39310 B12672.21;39661 B12672.22;37603 B12672.43;37732 \
      B12672.44;40052 B12672.23;40240 B12672.24;42120 B12672.67;42211 B12672.56;42377 B12672.2\
      9;42442 B12672.30;42495 B12672.47;42552 B12672.48;42653 B12672.31;42773 B12672.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10642 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1549103) 33554432, degreeTerms% "10642 1;10\
    644 -1;26641 -1;28638 -1;27985 -1;30041 -1;32685 -1;32940 -1;33461 -1;34165 -1;33189 -1;37\
    375 -1;35801 -1;37680 -1;39235 -1;39573 -1;39982 -1;40170 -1;39185 -1;41046 -1;41171 -1;41\
    333 -1;41231 -1;41387 -1;41956 -1;42019 -1;42120 -1;42211 -1;42377 -1;42442 -1;42495 -1;42\
    552 -1;42653 -1;42773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10644 B12672.0;26641 B12672.57;28638 B12672.58;27985 B12672.9;30041 B12672.10;32685 B12672.37;\
    32940 B12672.38;33461 B12672.11;34165 B12672.12;33189 B12672.51;37375 B12672.52;35801 B12672.1\
    3;37680 B12672.14;39235 B12672.39;39573 B12672.40;39982 B12672.15;40170 B12672.16;39185 B12672\
    .59;41046 B12672.60;41171 B12672.25;41333 B12672.26;41231 B12672.45;41387 B12672.46;41956 B126\
    72.27;42019 B12672.28;42120 B12672.67;42211 B12672.56;42377 B12672.29;42442 B12672.30;42495 B1\
    2672.47;42552 B12672.48;42653 B12672.31;42773 B12672.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10642 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-828967) 33554432, degreeTerms% "10642 1;10643 -\
    1;28170 -1;28821 -1;32747 -1;32995 -1;29348 -1;30119 -1;33934 -1;34252 -1;37105 -1;37423 -1;39\
    310 -1;39661 -1;37603 -1;37732 -1;40052 -1;40240 -1;39185 -1;41046 -1;41171 -1;41333 -1;41231 \
    -1;41387 -1;41956 -1;42019 -1;42120 -1;42211 -1;42377 -1;42442 -1;42495 -1;42552 -1;42653 -1;4\
    2773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10643 B12672.0;28170 B12672.61;28821 B12672.62;32747 B12672.17;32995 B12672.18;29348 B126\
      72.41;30119 B12672.42;33934 B12672.19;34252 B12672.20;37105 B12672.66;37423 B12672.54;39\
      310 B12672.21;39661 B12672.22;37603 B12672.43;37732 B12672.44;40052 B12672.23;40240 B126\
      72.24;39185 B12672.59;41046 B12672.60;41171 B12672.25;41333 B12672.26;41231 B12672.45;41\
      387 B12672.46;41956 B12672.27;42019 B12672.28;42120 B12672.67;42211 B12672.56;42377 B126\
      72.29;42442 B12672.30;42495 B12672.47;42552 B12672.48;42653 B12672.31;42773 B12672.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10649 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (702347) 33554432, degreeTerms% "10649 1;1065\
    5 -1;18780 -1;20538 -1;20584 -1;21337 -1;27369 -1;29468 -1;29544 -1;31970 -1;28636 -1;3003\
    9 -1;32939 -1;34164 -1;37377 -1;37682 -1;39574 -1;40171 -1;28822 -1;32996 -1;30120 -1;3425\
    3 -1;37424 -1;39662 -1;37733 -1;40241 -1;41045 -1;41332 -1;41386 -1;42018 -1;42212 -1;4244\
    3 -1;42553 -1;42774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10655 B12672.0;18780 B12672.63;20538 B12672.2;20584 B12672.34;21337 B12672.4;27369 B12672\
      .50;29468 B12672.6;29544 B12672.36;31970 B12672.8;28636 B12672.58;30039 B12672.10;32939 \
      B12672.38;34164 B12672.12;37377 B12672.52;37682 B12672.14;39574 B12672.40;40171 B12672.1\
      6;28822 B12672.62;32996 B12672.18;30120 B12672.42;34253 B12672.20;37424 B12672.54;39662 \
      B12672.22;37733 B12672.44;40241 B12672.24;41045 B12672.60;41332 B12672.26;41386 B12672.4\
      6;42018 B12672.28;42212 B12672.56;42443 B12672.30;42553 B12672.48;42774 B12672.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10649 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1425505) 67108864, degreeTerms% "10649 1;10\
    654 -1;19161 -1;20538 -1;21137 -1;21337 -1;27897 -1;29468 -1;31817 -1;31970 -1;27983 -1;30\
    039 -1;33459 -1;34164 -1;35804 -1;37682 -1;39983 -1;40171 -1;32748 -1;32996 -1;33935 -1;34\
    253 -1;39311 -1;39662 -1;40053 -1;40241 -1;41170 -1;41332 -1;41955 -1;42018 -1;42378 -1;42\
    443 -1;42654 -1;42774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10654 B12672.0;19161 B12672.1;20538 B12672.2;21137 B12672.3;21337 B12672.4;27897 B12672.5;2946\
    8 B12672.6;31817 B12672.7;31970 B12672.8;27983 B12672.9;30039 B12672.10;33459 B12672.11;34164 \
    B12672.12;35804 B12672.13;37682 B12672.14;39983 B12672.15;40171 B12672.16;32748 B12672.17;3299\
    6 B12672.18;33935 B12672.19;34253 B12672.20;39311 B12672.21;39662 B12672.22;40053 B12672.23;40\
    241 B12672.24;41170 B12672.25;41332 B12672.26;41955 B12672.27;42018 B12672.28;42378 B12672.29;\
    42443 B12672.30;42654 B12672.31;42774 B12672.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10649 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1289105) 67108864, degreeTerms% "10649 1;10653 -\
    1;19607 -1;20584 -1;21137 -1;21337 -1;29016 -1;29544 -1;31817 -1;31970 -1;32683 -1;32939 -1;33\
    459 -1;34164 -1;39236 -1;39574 -1;39983 -1;40171 -1;29350 -1;30120 -1;33935 -1;34253 -1;37616 \
    -1;37733 -1;40053 -1;40241 -1;41230 -1;41386 -1;41955 -1;42018 -1;42496 -1;42553 -1;42654 -1;4\
    2774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10653 B12672.0;19607 B12672.33;20584 B12672.34;21137 B12672.3;21337 B12672.4;29016 B12672\
      .35;29544 B12672.36;31817 B12672.7;31970 B12672.8;32683 B12672.37;32939 B12672.38;33459 \
      B12672.11;34164 B12672.12;39236 B12672.39;39574 B12672.40;39983 B12672.15;40171 B12672.1\
      6;29350 B12672.41;30120 B12672.42;33935 B12672.19;34253 B12672.20;37616 B12672.43;37733 \
      B12672.44;40053 B12672.23;40241 B12672.24;41230 B12672.45;41386 B12672.46;41955 B12672.2\
      7;42018 B12672.28;42496 B12672.47;42553 B12672.48;42654 B12672.31;42774 B12672.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10649 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-236709) 33554432, degreeTerms% "10649 1;10\
    652 -1;25834 -1;27369 -1;27897 -1;29468 -1;29016 -1;29544 -1;31817 -1;31970 -1;33210 -1;37\
    377 -1;35804 -1;37682 -1;39236 -1;39574 -1;39983 -1;40171 -1;37122 -1;37424 -1;39311 -1;39\
    662 -1;37616 -1;37733 -1;40053 -1;40241 -1;42128 -1;42212 -1;42378 -1;42443 -1;42496 -1;42\
    553 -1;42654 -1;42774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10652 B12672.0;25834 B12672.49;27369 B12672.50;27897 B12672.5;29468 B12672.6;29016 B12672\
      .35;29544 B12672.36;31817 B12672.7;31970 B12672.8;33210 B12672.51;37377 B12672.52;35804 \
      B12672.13;37682 B12672.14;39236 B12672.39;39574 B12672.40;39983 B12672.15;40171 B12672.1\
      6;37122 B12672.53;37424 B12672.54;39311 B12672.21;39662 B12672.22;37616 B12672.43;37733 \
      B12672.44;40053 B12672.23;40241 B12672.24;42128 B12672.67;42212 B12672.56;42378 B12672.2\
      9;42443 B12672.30;42496 B12672.47;42553 B12672.48;42654 B12672.31;42774 B12672.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10649 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-713581) 33554432, degreeTerms% "10649 1;10\
    651 -1;26611 -1;28636 -1;27983 -1;30039 -1;32683 -1;32939 -1;33459 -1;34164 -1;33210 -1;37\
    377 -1;35804 -1;37682 -1;39236 -1;39574 -1;39983 -1;40171 -1;39141 -1;41045 -1;41170 -1;41\
    332 -1;41230 -1;41386 -1;41955 -1;42018 -1;42128 -1;42212 -1;42378 -1;42443 -1;42496 -1;42\
    553 -1;42654 -1;42774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10651 B12672.0;26611 B12672.57;28636 B12672.58;27983 B12672.9;30039 B12672.10;32683 B12672.37;\
    32939 B12672.38;33459 B12672.11;34164 B12672.12;33210 B12672.51;37377 B12672.52;35804 B12672.1\
    3;37682 B12672.14;39236 B12672.39;39574 B12672.40;39983 B12672.15;40171 B12672.16;39141 B12672\
    .59;41045 B12672.60;41170 B12672.25;41332 B12672.26;41230 B12672.45;41386 B12672.46;41955 B126\
    72.27;42018 B12672.28;42128 B12672.67;42212 B12672.56;42378 B12672.29;42443 B12672.30;42496 B1\
    2672.47;42553 B12672.48;42654 B12672.31;42774 B12672.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10649 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-485725) 33554432, degreeTerms% "10649 1;10\
    650 -1;28171 -1;28822 -1;32748 -1;32996 -1;29350 -1;30120 -1;33935 -1;34253 -1;37122 -1;37\
    424 -1;39311 -1;39662 -1;37616 -1;37733 -1;40053 -1;40241 -1;39141 -1;41045 -1;41170 -1;41\
    332 -1;41230 -1;41386 -1;41955 -1;42018 -1;42128 -1;42212 -1;42378 -1;42443 -1;42496 -1;42\
    553 -1;42654 -1;42774 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10650 B12672.0;28171 B12672.61;28822 B12672.62;32748 B12672.17;32996 B12672.18;29350 B126\
      72.41;30120 B12672.42;33935 B12672.19;34253 B12672.20;37122 B12672.53;37424 B12672.54;39\
      311 B12672.21;39662 B12672.22;37616 B12672.43;37733 B12672.44;40053 B12672.23;40241 B126\
      72.24;39141 B12672.59;41045 B12672.60;41170 B12672.25;41332 B12672.26;41230 B12672.45;41\
      386 B12672.46;41955 B12672.27;42018 B12672.28;42128 B12672.67;42212 B12672.56;42378 B126\
      72.29;42443 B12672.30;42496 B12672.47;42553 B12672.48;42654 B12672.31;42774 B12672.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10656 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-165681) 16777216, degreeTerms% "10656 1;10\
    662 -1;18781 -1;20539 -1;20595 -1;21338 -1;27361 -1;29470 -1;29563 -1;31972 -1;28639 -1;30\
    042 -1;32942 -1;34174 -1;37366 -1;37653 -1;39577 -1;40172 -1;28840 -1;33013 -1;30142 -1;34\
    283 -1;37433 -1;39686 -1;37745 -1;40259 -1;41055 -1;41334 -1;41402 -1;42020 -1;42213 -1;42\
    444 -1;42554 -1;42775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10662 B12672.0;18781 B12672.63;20539 B12672.2;20595 B12672.34;21338 B12672.4;27361 B12672\
      .50;29470 B12672.6;29563 B12672.36;31972 B12672.8;28639 B12672.58;30042 B12672.10;32942 \
      B12672.38;34174 B12672.12;37366 B12672.52;37653 B12672.14;39577 B12672.40;40172 B12672.1\
      6;28840 B12672.62;33013 B12672.18;30142 B12672.42;34283 B12672.20;37433 B12672.54;39686 \
      B12672.22;37745 B12672.44;40259 B12672.24;41055 B12672.60;41334 B12672.26;41402 B12672.4\
      6;42020 B12672.28;42213 B12672.56;42444 B12672.30;42554 B12672.64;42775 B12672.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10656 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1498409) 67108864, degreeTerms% "10656 1;1\
    0661 -1;19162 -1;20539 -1;21142 -1;21338 -1;27879 -1;29470 -1;31819 -1;31972 -1;27986 -1;3\
    0042 -1;33473 -1;34174 -1;35774 -1;37653 -1;39986 -1;40172 -1;32771 -1;33013 -1;33972 -1;3\
    4283 -1;39335 -1;39686 -1;40085 -1;40259 -1;41174 -1;41334 -1;41959 -1;42020 -1;42379 -1;4\
    2444 -1;42655 -1;42775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10661 B12672.0;19162 B12672.1;20539 B12672.2;21142 B12672.68;21338 B12672.4;27879 B12672.5;294\
    70 B12672.6;31819 B12672.7;31972 B12672.8;27986 B12672.9;30042 B12672.10;33473 B12672.11;3417\
    4 B12672.12;35774 B12672.13;37653 B12672.14;39986 B12672.15;40172 B12672.16;32771 B12672.17;33\
    013 B12672.18;33972 B12672.69;34283 B12672.20;39335 B12672.21;39686 B12672.22;40085 B12672.23;\
    40259 B12672.24;41174 B12672.70;41334 B12672.26;41959 B12672.71;42020 B12672.28;42379 B12672.2\
    9;42444 B12672.30;42655 B12672.31;42775 B12672.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10656 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-357167) 16777216, degreeTerms% "10656 1;10\
    660 -1;19657 -1;20595 -1;21142 -1;21338 -1;29035 -1;29563 -1;31819 -1;31972 -1;32687 -1;32\
    942 -1;33473 -1;34174 -1;39239 -1;39577 -1;39986 -1;40172 -1;29412 -1;30142 -1;33972 -1;34\
    283 -1;37638 -1;37745 -1;40085 -1;40259 -1;41258 -1;41402 -1;41959 -1;42020 -1;42497 -1;42\
    554 -1;42655 -1;42775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10660 B12672.0;19657 B12672.33;20595 B12672.34;21142 B12672.68;21338 B12672.4;29035 B12672.72;\
    29563 B12672.36;31819 B12672.7;31972 B12672.8;32687 B12672.37;32942 B12672.38;33473 B12672.11;\
    34174 B12672.12;39239 B12672.39;39577 B12672.40;39986 B12672.15;40172 B12672.16;29412 B12672.4\
    1;30142 B12672.42;33972 B12672.69;34283 B12672.20;37638 B12672.73;37745 B12672.44;40085 B12672\
    .23;40259 B12672.24;41258 B12672.45;41402 B12672.46;41959 B12672.71;42020 B12672.28;42497 B126\
    72.65;42554 B12672.64;42655 B12672.31;42775 B12672.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12704


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10656 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3151) 131072, degreeTerms% "10656 1;10659 -1;25\
    793 -1;27361 -1;27879 -1;29470 -1;29035 -1;29563 -1;31819 -1;31972 -1;33161 -1;37366 -1;35774 \
    -1;37653 -1;39239 -1;39577 -1;39986 -1;40172 -1;37107 -1;37433 -1;39335 -1;39686 -1;37638 -1;3\
    7745 -1;40085 -1;40259 -1;42089 -1;42213 -1;42379 -1;42444 -1;42497 -1;42554 -1;42655 -1;4277\
    5 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10659 B12672.0;25793 B12672.49;27361 B12672.50;27879 B12672.5;29470 B12672.6;29035 B12672\
      .72;29563 B12672.36;31819 B12672.7;31972 B12672.8;33161 B12672.51;37366 B12672.52;35774 \
      B12672.13;37653 B12672.14;39239 B12672.39;39577 B12672.40;39986 B12672.15;40172 B12672.1\
      6;37107 B12672.66;37433 B12672.54;39335 B12672.21;39686 B12672.22;37638 B12672.73;37745 \
      B12672.44;40085 B12672.23;40259 B12672.24;42089 B12672.67;42213 B12672.56;42379 B12672.2\
      9;42444 B12672.30;42497 B12672.65;42554 B12672.64;42655 B12672.31;42775 B12672.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10656 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-997109) 67108864, degreeTerms% "10656 1;10658 -\
    1;26631 -1;28639 -1;27986 -1;30042 -1;32687 -1;32942 -1;33473 -1;34174 -1;33161 -1;37366 -1;35\
    774 -1;37653 -1;39239 -1;39577 -1;39986 -1;40172 -1;39174 -1;41055 -1;41174 -1;41334 -1;41258 \
    -1;41402 -1;41959 -1;42020 -1;42089 -1;42213 -1;42379 -1;42444 -1;42497 -1;42554 -1;42655 -1;4\
    2775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10658 B12672.0;26631 B12672.57;28639 B12672.58;27986 B12672.9;30042 B12672.10;32687 B12672.37;\
    32942 B12672.38;33473 B12672.11;34174 B12672.12;33161 B12672.51;37366 B12672.52;35774 B12672.1\
    3;37653 B12672.14;39239 B12672.39;39577 B12672.40;39986 B12672.15;40172 B12672.16;39174 B12672\
    .59;41055 B12672.60;41174 B12672.70;41334 B12672.26;41258 B12672.45;41402 B12672.46;41959 B126\
    72.71;42020 B12672.28;42089 B12672.67;42213 B12672.56;42379 B12672.29;42444 B12672.30;42497 B1\
    2672.65;42554 B12672.64;42655 B12672.31;42775 B12672.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10656 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-846269) 67108864, degreeTerms% "10656 1;10657 -\
    1;28189 -1;28840 -1;32771 -1;33013 -1;29412 -1;30142 -1;33972 -1;34283 -1;37107 -1;37433 -1;39\
    335 -1;39686 -1;37638 -1;37745 -1;40085 -1;40259 -1;39174 -1;41055 -1;41174 -1;41334 -1;41258 \
    -1;41402 -1;41959 -1;42020 -1;42089 -1;42213 -1;42379 -1;42444 -1;42497 -1;42554 -1;42655 -1;4\
    2775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10657 B12672.0;28189 B12672.61;28840 B12672.62;32771 B12672.17;33013 B12672.18;29412 B126\
      72.41;30142 B12672.42;33972 B12672.69;34283 B12672.20;37107 B12672.66;37433 B12672.54;39\
      335 B12672.21;39686 B12672.22;37638 B12672.73;37745 B12672.44;40085 B12672.23;40259 B126\
      72.24;39174 B12672.59;41055 B12672.60;41174 B12672.70;41334 B12672.26;41258 B12672.45;41\
      402 B12672.46;41959 B12672.71;42020 B12672.28;42089 B12672.67;42213 B12672.56;42379 B126\
      72.29;42444 B12672.30;42497 B12672.65;42554 B12672.64;42655 B12672.31;42775 B12672.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10663 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-177421) 16777216, degreeTerms% "10663 1;10669 -\
    1;18782 -1;20540 -1;20596 -1;21340 -1;27363 -1;29472 -1;29564 -1;31974 -1;28640 -1;30044 -1;32\
    943 -1;34175 -1;37368 -1;37656 -1;39578 -1;40173 -1;28837 -1;33011 -1;30140 -1;34281 -1;37434 \
    -1;39687 -1;37746 -1;40260 -1;41050 -1;41335 -1;41399 -1;42021 -1;42214 -1;42445 -1;42555 -1;4\
    2776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10669 B12672.0;18782 B12672.63;20540 B12672.2;20596 B12672.34;21340 B12672.4;27363 B12672\
      .50;29472 B12672.6;29564 B12672.36;31974 B12672.8;28640 B12672.58;30044 B12672.10;32943 \
      B12672.38;34175 B12672.12;37368 B12672.52;37656 B12672.14;39578 B12672.40;40173 B12672.1\
      6;28837 B12672.62;33011 B12672.18;30140 B12672.42;34281 B12672.20;37434 B12672.54;39687 \
      B12672.22;37746 B12672.44;40260 B12672.24;41050 B12672.60;41335 B12672.26;41399 B12672.4\
      6;42021 B12672.28;42214 B12672.56;42445 B12672.30;42555 B12672.64;42776 B12672.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10663 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-750493) 33554432, degreeTerms% "10663 1;10668 -\
    1;19163 -1;20540 -1;21143 -1;21340 -1;27882 -1;29472 -1;31821 -1;31974 -1;27988 -1;30044 -1;33\
    474 -1;34175 -1;35776 -1;37656 -1;39987 -1;40173 -1;32766 -1;33011 -1;33970 -1;34281 -1;39336 \
    -1;39687 -1;40086 -1;40260 -1;41175 -1;41335 -1;41960 -1;42021 -1;42380 -1;42445 -1;42656 -1;4\
    2776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10668 B12672.0;19163 B12672.1;20540 B12672.2;21143 B12672.3;21340 B12672.4;27882 B12672.5;2947\
    2 B12672.6;31821 B12672.7;31974 B12672.8;27988 B12672.9;30044 B12672.10;33474 B12672.11;34175 \
    B12672.12;35776 B12672.13;37656 B12672.14;39987 B12672.15;40173 B12672.16;32766 B12672.17;3301\
    1 B12672.18;33970 B12672.19;34281 B12672.20;39336 B12672.21;39687 B12672.22;40086 B12672.23;40\
    260 B12672.24;41175 B12672.25;41335 B12672.26;41960 B12672.27;42021 B12672.28;42380 B12672.29;\
    42445 B12672.30;42656 B12672.31;42776 B12672.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10663 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-722527) 33554432, degreeTerms% "10663 1;10667 -\
    1;19658 -1;20596 -1;21143 -1;21340 -1;29036 -1;29564 -1;31821 -1;31974 -1;32688 -1;32943 -1;33\
    474 -1;34175 -1;39240 -1;39578 -1;39987 -1;40173 -1;29409 -1;30140 -1;33970 -1;34281 -1;37639 \
    -1;37746 -1;40086 -1;40260 -1;41255 -1;41399 -1;41960 -1;42021 -1;42498 -1;42555 -1;42656 -1;4\
    2776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10667 B12672.0;19658 B12672.33;20596 B12672.34;21143 B12672.3;21340 B12672.4;29036 B12672\
      .72;29564 B12672.36;31821 B12672.7;31974 B12672.8;32688 B12672.37;32943 B12672.38;33474 \
      B12672.11;34175 B12672.12;39240 B12672.39;39578 B12672.40;39987 B12672.15;40173 B12672.1\
      6;29409 B12672.41;30140 B12672.42;33970 B12672.19;34281 B12672.20;37639 B12672.73;37746 \
      B12672.44;40086 B12672.23;40260 B12672.24;41255 B12672.45;41399 B12672.46;41960 B12672.2\
      7;42021 B12672.28;42498 B12672.65;42555 B12672.64;42656 B12672.31;42776 B12672.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10663 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-531199) 67108864, degreeTerms% "10663 1;10666 -\
    1;25800 -1;27363 -1;27882 -1;29472 -1;29036 -1;29564 -1;31821 -1;31974 -1;33169 -1;37368 -1;35\
    776 -1;37656 -1;39240 -1;39578 -1;39987 -1;40173 -1;37109 -1;37434 -1;39336 -1;39687 -1;37639 \
    -1;37746 -1;40086 -1;40260 -1;42096 -1;42214 -1;42380 -1;42445 -1;42498 -1;42555 -1;42656 -1;4\
    2776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10666 B12672.0;25800 B12672.49;27363 B12672.50;27882 B12672.5;29472 B12672.6;29036 B12672\
      .72;29564 B12672.36;31821 B12672.7;31974 B12672.8;33169 B12672.51;37368 B12672.52;35776 \
      B12672.13;37656 B12672.14;39240 B12672.39;39578 B12672.40;39987 B12672.15;40173 B12672.1\
      6;37109 B12672.66;37434 B12672.54;39336 B12672.21;39687 B12672.22;37639 B12672.73;37746 \
      B12672.44;40086 B12672.23;40260 B12672.24;42096 B12672.67;42214 B12672.56;42380 B12672.2\
      9;42445 B12672.30;42498 B12672.65;42555 B12672.64;42656 B12672.31;42776 B12672.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10663 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2332491) 67108864, degreeTerms% "10663 1;10\
    665 -1;26633 -1;28640 -1;27988 -1;30044 -1;32688 -1;32943 -1;33474 -1;34175 -1;33169 -1;37\
    368 -1;35776 -1;37656 -1;39240 -1;39578 -1;39987 -1;40173 -1;39156 -1;41050 -1;41175 -1;41\
    335 -1;41255 -1;41399 -1;41960 -1;42021 -1;42096 -1;42214 -1;42380 -1;42445 -1;42498 -1;42\
    555 -1;42656 -1;42776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10665 B12672.0;26633 B12672.57;28640 B12672.58;27988 B12672.9;30044 B12672.10;32688 B12672.37;\
    32943 B12672.38;33474 B12672.11;34175 B12672.12;33169 B12672.51;37368 B12672.52;35776 B12672.1\
    3;37656 B12672.14;39240 B12672.39;39578 B12672.40;39987 B12672.15;40173 B12672.16;39156 B12672\
    .59;41050 B12672.60;41175 B12672.25;41335 B12672.26;41255 B12672.45;41399 B12672.46;41960 B126\
    72.27;42021 B12672.28;42096 B12672.67;42214 B12672.56;42380 B12672.29;42445 B12672.30;42498 B1\
    2672.65;42555 B12672.64;42656 B12672.31;42776 B12672.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10663 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-977765) 67108864, degreeTerms% "10663 1;10664 -\
    1;28186 -1;28837 -1;32766 -1;33011 -1;29409 -1;30140 -1;33970 -1;34281 -1;37109 -1;37434 -1;39\
    336 -1;39687 -1;37639 -1;37746 -1;40086 -1;40260 -1;39156 -1;41050 -1;41175 -1;41335 -1;41255 \
    -1;41399 -1;41960 -1;42021 -1;42096 -1;42214 -1;42380 -1;42445 -1;42498 -1;42555 -1;42656 -1;4\
    2776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10664 B12672.0;28186 B12672.61;28837 B12672.62;32766 B12672.17;33011 B12672.18;29409 B126\
      72.41;30140 B12672.42;33970 B12672.19;34281 B12672.20;37109 B12672.66;37434 B12672.54;39\
      336 B12672.21;39687 B12672.22;37639 B12672.73;37746 B12672.44;40086 B12672.23;40260 B126\
      72.24;39156 B12672.59;41050 B12672.60;41175 B12672.25;41335 B12672.26;41255 B12672.45;41\
      399 B12672.46;41960 B12672.27;42021 B12672.28;42096 B12672.67;42214 B12672.56;42380 B126\
      72.29;42445 B12672.30;42498 B12672.65;42555 B12672.64;42656 B12672.31;42776 B12672.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10670 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-798571) 33554432, degreeTerms% "10670 1;10676 -\
    1;18783 -1;20541 -1;20589 -1;21341 -1;27362 -1;29473 -1;29551 -1;31975 -1;28643 -1;30050 -1;32\
    945 -1;34178 -1;37369 -1;37662 -1;39580 -1;40177 -1;28830 -1;33003 -1;30133 -1;34269 -1;37425 \
    -1;39671 -1;37740 -1;40250 -1;41057 -1;41339 -1;41397 -1;42025 -1;42215 -1;42446 -1;42556 -1;4\
    2777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10676 B12672.0;18783 B12672.63;20541 B12672.2;20589 B12672.34;21341 B12672.4;27362 B12672\
      .74;29473 B12672.6;29551 B12672.36;31975 B12672.8;28643 B12672.58;30050 B12672.10;32945 \
      B12672.38;34178 B12672.12;37369 B12672.52;37662 B12672.14;39580 B12672.40;40177 B12672.1\
      6;28830 B12672.62;33003 B12672.18;30133 B12672.42;34269 B12672.20;37425 B12672.75;39671 \
      B12672.22;37740 B12672.44;40250 B12672.24;41057 B12672.60;41339 B12672.26;41397 B12672.7\
      6;42025 B12672.28;42215 B12672.56;42446 B12672.30;42556 B12672.48;42777 B12672.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10670 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-593269) 33554432, degreeTerms% "10670 1;10\
    675 -1;19168 -1;20541 -1;21144 -1;21341 -1;27886 -1;29473 -1;31822 -1;31975 -1;27994 -1;30\
    050 -1;33480 -1;34178 -1;35779 -1;37662 -1;39989 -1;40177 -1;32757 -1;33003 -1;33960 -1;34\
    269 -1;39320 -1;39671 -1;40070 -1;40250 -1;41179 -1;41339 -1;41965 -1;42025 -1;42381 -1;42\
    446 -1;42657 -1;42777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10675 B12672.0;19168 B12672.1;20541 B12672.2;21144 B12672.3;21341 B12672.4;27886 B12672.5;2947\
    3 B12672.6;31822 B12672.7;31975 B12672.8;27994 B12672.9;30050 B12672.10;33480 B12672.11;34178 \
    B12672.12;35779 B12672.13;37662 B12672.14;39989 B12672.15;40177 B12672.16;32757 B12672.17;3300\
    3 B12672.18;33960 B12672.19;34269 B12672.20;39320 B12672.21;39671 B12672.22;40070 B12672.23;40\
    250 B12672.24;41179 B12672.70;41339 B12672.26;41965 B12672.71;42025 B12672.28;42381 B12672.29;\
    42446 B12672.30;42657 B12672.31;42777 B12672.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10670 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-107241) 8388608, degreeTerms% "10670 1;10674 -\
    1;19622 -1;20589 -1;21144 -1;21341 -1;29011 -1;29551 -1;31822 -1;31975 -1;32691 -1;32945 -1;33\
    480 -1;34178 -1;39242 -1;39580 -1;39989 -1;40177 -1;29367 -1;30133 -1;33960 -1;34269 -1;37610 \
    -1;37740 -1;40070 -1;40250 -1;41251 -1;41397 -1;41965 -1;42025 -1;42499 -1;42556 -1;42657 -1;4\
    2777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10674 B12672.0;19622 B12672.33;20589 B12672.34;21144 B12672.3;21341 B12672.4;29011 B12672\
      .35;29551 B12672.36;31822 B12672.7;31975 B12672.8;32691 B12672.37;32945 B12672.38;33480 \
      B12672.11;34178 B12672.12;39242 B12672.39;39580 B12672.40;39989 B12672.15;40177 B12672.1\
      6;29367 B12672.41;30133 B12672.42;33960 B12672.19;34269 B12672.20;37610 B12672.43;37740 \
      B12672.44;40070 B12672.23;40250 B12672.24;41251 B12672.45;41397 B12672.76;41965 B12672.7\
      1;42025 B12672.28;42499 B12672.47;42556 B12672.48;42657 B12672.31;42777 B12672.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10670 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-469787) 67108864, degreeTerms% "10670 1;10\
    673 -1;25794 -1;27362 -1;27886 -1;29473 -1;29011 -1;29551 -1;31822 -1;31975 -1;33163 -1;37\
    369 -1;35779 -1;37662 -1;39242 -1;39580 -1;39989 -1;40177 -1;37098 -1;37425 -1;39320 -1;39\
    671 -1;37610 -1;37740 -1;40070 -1;40250 -1;42092 -1;42215 -1;42381 -1;42446 -1;42499 -1;42\
    556 -1;42657 -1;42777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10673 B12672.0;25794 B12672.49;27362 B12672.74;27886 B12672.5;29473 B12672.6;29011 B12672\
      .35;29551 B12672.36;31822 B12672.7;31975 B12672.8;33163 B12672.51;37369 B12672.52;35779 \
      B12672.13;37662 B12672.14;39242 B12672.39;39580 B12672.40;39989 B12672.15;40177 B12672.1\
      6;37098 B12672.66;37425 B12672.75;39320 B12672.21;39671 B12672.22;37610 B12672.43;37740 \
      B12672.44;40070 B12672.23;40250 B12672.24;42092 B12672.67;42215 B12672.56;42381 B12672.2\
      9;42446 B12672.30;42499 B12672.47;42556 B12672.48;42657 B12672.31;42777 B12672.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10670 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-215467) 8388608, degreeTerms% "10670 1;10672 -\
    1;26636 -1;28643 -1;27994 -1;30050 -1;32691 -1;32945 -1;33480 -1;34178 -1;33163 -1;37369 -1;35\
    779 -1;37662 -1;39242 -1;39580 -1;39989 -1;40177 -1;39178 -1;41057 -1;41179 -1;41339 -1;41251 \
    -1;41397 -1;41965 -1;42025 -1;42092 -1;42215 -1;42381 -1;42446 -1;42499 -1;42556 -1;42657 -1;4\
    2777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10672 B12672.0;26636 B12672.57;28643 B12672.58;27994 B12672.9;30050 B12672.10;32691 B12672.37;\
    32945 B12672.38;33480 B12672.11;34178 B12672.12;33163 B12672.51;37369 B12672.52;35779 B12672.1\
    3;37662 B12672.14;39242 B12672.39;39580 B12672.40;39989 B12672.15;40177 B12672.16;39178 B12672\
    .59;41057 B12672.60;41179 B12672.70;41339 B12672.26;41251 B12672.45;41397 B12672.76;41965 B126\
    72.71;42025 B12672.28;42092 B12672.67;42215 B12672.56;42381 B12672.29;42446 B12672.30;42499 B1\
    2672.47;42556 B12672.48;42657 B12672.31;42777 B12672.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10670 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1282941) 67108864, degreeTerms% "10670 1;1\
    0671 -1;28179 -1;28830 -1;32757 -1;33003 -1;29367 -1;30133 -1;33960 -1;34269 -1;37098 -1;3\
    7425 -1;39320 -1;39671 -1;37610 -1;37740 -1;40070 -1;40250 -1;39178 -1;41057 -1;41179 -1;4\
    1339 -1;41251 -1;41397 -1;41965 -1;42025 -1;42092 -1;42215 -1;42381 -1;42446 -1;42499 -1;4\
    2556 -1;42657 -1;42777 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10671 B12672.0;28179 B12672.61;28830 B12672.62;32757 B12672.17;33003 B12672.18;29367 B126\
      72.41;30133 B12672.42;33960 B12672.19;34269 B12672.20;37098 B12672.66;37425 B12672.75;39\
      320 B12672.21;39671 B12672.22;37610 B12672.43;37740 B12672.44;40070 B12672.23;40250 B126\
      72.24;39178 B12672.59;41057 B12672.60;41179 B12672.70;41339 B12672.26;41251 B12672.45;41\
      397 B12672.76;41965 B12672.71;42025 B12672.28;42092 B12672.67;42215 B12672.56;42381 B126\
      72.29;42446 B12672.30;42499 B12672.47;42556 B12672.48;42657 B12672.31;42777 B12672.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10677 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-816055) 67108864, degreeTerms% "10677 1;10\
    683 -1;18784 -1;20542 -1;20593 -1;21343 -1;27364 -1;29474 -1;29560 -1;31977 -1;28641 -1;30\
    048 -1;32944 -1;34177 -1;37371 -1;37664 -1;39581 -1;40178 -1;28834 -1;33007 -1;30137 -1;34\
    274 -1;37430 -1;39677 -1;37743 -1;40254 -1;41056 -1;41338 -1;41395 -1;42024 -1;42216 -1;42\
    447 -1;42557 -1;42778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10683 B12672.0;18784 B12672.63;20542 B12672.2;20593 B12672.34;21343 B12672.4;27364 B12672\
      .50;29474 B12672.6;29560 B12672.36;31977 B12672.8;28641 B12672.58;30048 B12672.10;32944 \
      B12672.38;34177 B12672.12;37371 B12672.52;37664 B12672.14;39581 B12672.40;40178 B12672.1\
      6;28834 B12672.62;33007 B12672.18;30137 B12672.42;34274 B12672.20;37430 B12672.54;39677 \
      B12672.22;37743 B12672.44;40254 B12672.24;41056 B12672.60;41338 B12672.26;41395 B12672.4\
      6;42024 B12672.28;42216 B12672.56;42447 B12672.30;42557 B12672.64;42778 B12672.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12720


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10677 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-481193) 16777216, degreeTerms% "10677 1;10682 -\
    1;19169 -1;20542 -1;21145 -1;21343 -1;27888 -1;29474 -1;31824 -1;31977 -1;27992 -1;30048 -1;33\
    478 -1;34177 -1;35781 -1;37664 -1;39990 -1;40178 -1;32762 -1;33007 -1;33966 -1;34274 -1;39326 \
    -1;39677 -1;40076 -1;40254 -1;41178 -1;41338 -1;41964 -1;42024 -1;42382 -1;42447 -1;42658 -1;4\
    2778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10682 B12672.0;19169 B12672.1;20542 B12672.2;21145 B12672.3;21343 B12672.4;27888 B12672.5;2947\
    4 B12672.6;31824 B12672.7;31977 B12672.8;27992 B12672.9;30048 B12672.10;33478 B12672.11;34177 \
    B12672.12;35781 B12672.13;37664 B12672.14;39990 B12672.15;40178 B12672.16;32762 B12672.17;3300\
    7 B12672.18;33966 B12672.19;34274 B12672.20;39326 B12672.21;39677 B12672.22;40076 B12672.23;40\
    254 B12672.24;41178 B12672.70;41338 B12672.26;41964 B12672.71;42024 B12672.28;42382 B12672.29;\
    42447 B12672.30;42658 B12672.31;42778 B12672.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10677 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (45639) 33554432, degreeTerms% "10677 1;1068\
    1 -1;19630 -1;20593 -1;21145 -1;21343 -1;29032 -1;29560 -1;31824 -1;31977 -1;32689 -1;3294\
    4 -1;33478 -1;34177 -1;39243 -1;39581 -1;39990 -1;40178 -1;29384 -1;30137 -1;33966 -1;3427\
    4 -1;37634 -1;37743 -1;40076 -1;40254 -1;41246 -1;41395 -1;41964 -1;42024 -1;42500 -1;4255\
    7 -1;42658 -1;42778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10681 B12672.0;19630 B12672.33;20593 B12672.34;21145 B12672.3;21343 B12672.4;29032 B12672\
      .35;29560 B12672.36;31824 B12672.7;31977 B12672.8;32689 B12672.37;32944 B12672.38;33478 \
      B12672.11;34177 B12672.12;39243 B12672.39;39581 B12672.40;39990 B12672.15;40178 B12672.1\
      6;29384 B12672.41;30137 B12672.42;33966 B12672.19;34274 B12672.20;37634 B12672.43;37743 \
      B12672.44;40076 B12672.23;40254 B12672.24;41246 B12672.45;41395 B12672.46;41964 B12672.7\
      1;42024 B12672.28;42500 B12672.65;42557 B12672.64;42658 B12672.31;42778 B12672.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10677 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (950189) 67108864, degreeTerms% "10677 1;1068\
    0 -1;25801 -1;27364 -1;27888 -1;29474 -1;29032 -1;29560 -1;31824 -1;31977 -1;33166 -1;3737\
    1 -1;35781 -1;37664 -1;39243 -1;39581 -1;39990 -1;40178 -1;37114 -1;37430 -1;39326 -1;3967\
    7 -1;37634 -1;37743 -1;40076 -1;40254 -1;42095 -1;42216 -1;42382 -1;42447 -1;42500 -1;4255\
    7 -1;42658 -1;42778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10680 B12672.0;25801 B12672.49;27364 B12672.50;27888 B12672.5;29474 B12672.6;29032 B12672\
      .35;29560 B12672.36;31824 B12672.7;31977 B12672.8;33166 B12672.51;37371 B12672.52;35781 \
      B12672.13;37664 B12672.14;39243 B12672.39;39581 B12672.40;39990 B12672.15;40178 B12672.1\
      6;37114 B12672.66;37430 B12672.54;39326 B12672.21;39677 B12672.22;37634 B12672.43;37743 \
      B12672.44;40076 B12672.23;40254 B12672.24;42095 B12672.67;42216 B12672.56;42382 B12672.2\
      9;42447 B12672.30;42500 B12672.65;42557 B12672.64;42658 B12672.31;42778 B12672.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10677 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-418081) 67108864, degreeTerms% "10677 1;10679 -\
    1;26610 -1;28641 -1;27992 -1;30048 -1;32689 -1;32944 -1;33478 -1;34177 -1;33166 -1;37371 -1;35\
    781 -1;37664 -1;39243 -1;39581 -1;39990 -1;40178 -1;39139 -1;41056 -1;41178 -1;41338 -1;41246 \
    -1;41395 -1;41964 -1;42024 -1;42095 -1;42216 -1;42382 -1;42447 -1;42500 -1;42557 -1;42658 -1;4\
    2778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10679 B12672.0;26610 B12672.57;28641 B12672.58;27992 B12672.9;30048 B12672.10;32689 B12672.37;\
    32944 B12672.38;33478 B12672.11;34177 B12672.12;33166 B12672.51;37371 B12672.52;35781 B12672.1\
    3;37664 B12672.14;39243 B12672.39;39581 B12672.40;39990 B12672.15;40178 B12672.16;39139 B12672\
    .59;41056 B12672.60;41178 B12672.70;41338 B12672.26;41246 B12672.45;41395 B12672.46;41964 B126\
    72.71;42024 B12672.28;42095 B12672.67;42216 B12672.56;42382 B12672.29;42447 B12672.30;42500 B1\
    2672.65;42557 B12672.64;42658 B12672.31;42778 B12672.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10677 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2183503) 67108864, degreeTerms% "10677 1;10\
    678 -1;28183 -1;28834 -1;32762 -1;33007 -1;29384 -1;30137 -1;33966 -1;34274 -1;37114 -1;37\
    430 -1;39326 -1;39677 -1;37634 -1;37743 -1;40076 -1;40254 -1;39139 -1;41056 -1;41178 -1;41\
    338 -1;41246 -1;41395 -1;41964 -1;42024 -1;42095 -1;42216 -1;42382 -1;42447 -1;42500 -1;42\
    557 -1;42658 -1;42778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10678 B12672.0;28183 B12672.61;28834 B12672.62;32762 B12672.17;33007 B12672.18;29384 B126\
      72.41;30137 B12672.42;33966 B12672.19;34274 B12672.20;37114 B12672.66;37430 B12672.54;39\
      326 B12672.21;39677 B12672.22;37634 B12672.43;37743 B12672.44;40076 B12672.23;40254 B126\
      72.24;39139 B12672.59;41056 B12672.60;41178 B12672.70;41338 B12672.26;41246 B12672.45;41\
      395 B12672.46;41964 B12672.71;42024 B12672.28;42095 B12672.67;42216 B12672.56;42382 B126\
      72.29;42447 B12672.30;42500 B12672.65;42557 B12672.64;42658 B12672.31;42778 B12672.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10684 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-205285) 33554432, degreeTerms% "10684 1;10690 -\
    1;18785 -1;20543 -1;20597 -1;21344 -1;27370 -1;29481 -1;29566 -1;31979 -1;28644 -1;30058 -1;32\
    947 -1;34180 -1;37379 -1;37683 -1;39584 -1;40179 -1;28835 -1;33009 -1;30139 -1;34280 -1;37436 \
    -1;39690 -1;37749 -1;40263 -1;41049 -1;41340 -1;41398 -1;42026 -1;42217 -1;42448 -1;42558 -1;4\
    2779 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10690 B12672.0;18785 B12672.63;20543 B12672.2;20597 B12672.34;21344 B12672.4;27370 B12672\
      .50;29481 B12672.6;29566 B12672.36;31979 B12672.8;28644 B12672.58;30058 B12672.10;32947 \
      B12672.38;34180 B12672.12;37379 B12672.52;37683 B12672.14;39584 B12672.40;40179 B12672.1\
      6;28835 B12672.62;33009 B12672.18;30139 B12672.42;34280 B12672.20;37436 B12672.54;39690 \
      B12672.22;37749 B12672.44;40263 B12672.24;41049 B12672.60;41340 B12672.26;41398 B12672.4\
      6;42026 B12672.28;42217 B12672.56;42448 B12672.30;42558 B12672.64;42779 B12672.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10684 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1893) 33554432, degreeTerms% "10684 1;1068\
    9 -1;19170 -1;20543 -1;21147 -1;21344 -1;27906 -1;29481 -1;31832 -1;31979 -1;28003 -1;3005\
    8 -1;33482 -1;34180 -1;35791 -1;37683 -1;39991 -1;40179 -1;32764 -1;33009 -1;33968 -1;3428\
    0 -1;39339 -1;39690 -1;40089 -1;40263 -1;41174 -1;41340 -1;41959 -1;42026 -1;42383 -1;4244\
    8 -1;42659 -1;42779 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10689 B12672.0;19170 B12672.1;20543 B12672.2;21147 B12672.3;21344 B12672.4;27906 B12672.5;2948\
    1 B12672.6;31832 B12672.7;31979 B12672.8;28003 B12672.9;30058 B12672.10;33482 B12672.11;34180 \
    B12672.12;35791 B12672.13;37683 B12672.14;39991 B12672.15;40179 B12672.16;32764 B12672.17;3300\
    9 B12672.18;33968 B12672.19;34280 B12672.20;39339 B12672.21;39690 B12672.22;40089 B12672.23;40\
    263 B12672.24;41174 B12672.25;41340 B12672.26;41959 B12672.27;42026 B12672.28;42383 B12672.29;\
    42448 B12672.30;42659 B12672.31;42779 B12672.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10684 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-444341) 67108864, degreeTerms% "10684 1;10688 -\
    1;19659 -1;20597 -1;21147 -1;21344 -1;29037 -1;29566 -1;31832 -1;31979 -1;32693 -1;32947 -1;33\
    482 -1;34180 -1;39246 -1;39584 -1;39991 -1;40179 -1;29407 -1;30139 -1;33968 -1;34280 -1;37641 \
    -1;37749 -1;40089 -1;40263 -1;41254 -1;41398 -1;41959 -1;42026 -1;42501 -1;42558 -1;42659 -1;4\
    2779 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10688 B12672.0;19659 B12672.33;20597 B12672.34;21147 B12672.3;21344 B12672.4;29037 B12672\
      .72;29566 B12672.36;31832 B12672.7;31979 B12672.8;32693 B12672.37;32947 B12672.38;33482 \
      B12672.11;34180 B12672.12;39246 B12672.39;39584 B12672.40;39991 B12672.15;40179 B12672.1\
      6;29407 B12672.41;30139 B12672.42;33968 B12672.19;34280 B12672.20;37641 B12672.73;37749 \
      B12672.44;40089 B12672.23;40263 B12672.24;41254 B12672.45;41398 B12672.46;41959 B12672.2\
      7;42026 B12672.28;42501 B12672.65;42558 B12672.64;42659 B12672.31;42779 B12672.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10684 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (695435) 67108864, degreeTerms% "10684 1;1068\
    7 -1;25835 -1;27370 -1;27906 -1;29481 -1;29037 -1;29566 -1;31832 -1;31979 -1;33221 -1;3737\
    9 -1;35791 -1;37683 -1;39246 -1;39584 -1;39991 -1;40179 -1;37121 -1;37436 -1;39339 -1;3969\
    0 -1;37641 -1;37749 -1;40089 -1;40263 -1;42130 -1;42217 -1;42383 -1;42448 -1;42501 -1;4255\
    8 -1;42659 -1;42779 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10687 B12672.0;25835 B12672.49;27370 B12672.50;27906 B12672.5;29481 B12672.6;29037 B12672\
      .72;29566 B12672.36;31832 B12672.7;31979 B12672.8;33221 B12672.51;37379 B12672.52;35791 \
      B12672.13;37683 B12672.14;39246 B12672.39;39584 B12672.40;39991 B12672.15;40179 B12672.1\
      6;37121 B12672.66;37436 B12672.54;39339 B12672.21;39690 B12672.22;37641 B12672.73;37749 \
      B12672.44;40089 B12672.23;40263 B12672.24;42130 B12672.67;42217 B12672.56;42383 B12672.2\
      9;42448 B12672.30;42501 B12672.65;42558 B12672.64;42659 B12672.31;42779 B12672.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10684 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (506041) 67108864, degreeTerms% "10684 1;1068\
    6 -1;26642 -1;28644 -1;28003 -1;30058 -1;32693 -1;32947 -1;33482 -1;34180 -1;33221 -1;3737\
    9 -1;35791 -1;37683 -1;39246 -1;39584 -1;39991 -1;40179 -1;39153 -1;41049 -1;41174 -1;4134\
    0 -1;41254 -1;41398 -1;41959 -1;42026 -1;42130 -1;42217 -1;42383 -1;42448 -1;42501 -1;4255\
    8 -1;42659 -1;42779 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10686 B12672.0;26642 B12672.57;28644 B12672.58;28003 B12672.9;30058 B12672.10;32693 B12672.37;\
    32947 B12672.38;33482 B12672.11;34180 B12672.12;33221 B12672.51;37379 B12672.52;35791 B12672.1\
    3;37683 B12672.14;39246 B12672.39;39584 B12672.40;39991 B12672.15;40179 B12672.16;39153 B12672\
    .59;41049 B12672.60;41174 B12672.25;41340 B12672.26;41254 B12672.45;41398 B12672.46;41959 B126\
    72.27;42026 B12672.28;42130 B12672.67;42217 B12672.56;42383 B12672.29;42448 B12672.30;42501 B1\
    2672.65;42558 B12672.64;42659 B12672.31;42779 B12672.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10684 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (42847) 16777216, degreeTerms% "10684 1;1068\
    5 -1;28184 -1;28835 -1;32764 -1;33009 -1;29407 -1;30139 -1;33968 -1;34280 -1;37121 -1;3743\
    6 -1;39339 -1;39690 -1;37641 -1;37749 -1;40089 -1;40263 -1;39153 -1;41049 -1;41174 -1;4134\
    0 -1;41254 -1;41398 -1;41959 -1;42026 -1;42130 -1;42217 -1;42383 -1;42448 -1;42501 -1;4255\
    8 -1;42659 -1;42779 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10685 B12672.0;28184 B12672.61;28835 B12672.62;32764 B12672.17;33009 B12672.18;29407 B126\
      72.41;30139 B12672.42;33968 B12672.19;34280 B12672.20;37121 B12672.66;37436 B12672.54;39\
      339 B12672.21;39690 B12672.22;37641 B12672.73;37749 B12672.44;40089 B12672.23;40263 B126\
      72.24;39153 B12672.59;41049 B12672.60;41174 B12672.25;41340 B12672.26;41254 B12672.45;41\
      398 B12672.46;41959 B12672.27;42026 B12672.28;42130 B12672.67;42217 B12672.56;42383 B126\
      72.29;42448 B12672.30;42501 B12672.65;42558 B12672.64;42659 B12672.31;42779 B12672.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10691 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-792145) 67108864, degreeTerms% "10691 1;10\
    697 -1;18786 -1;20545 -1;20590 -1;21345 -1;27368 -1;29482 -1;29552 -1;31980 -1;28647 -1;30\
    062 -1;32949 -1;34183 -1;37380 -1;37686 -1;39586 -1;40183 -1;28828 -1;33002 -1;30132 -1;34\
    268 -1;37427 -1;39672 -1;37741 -1;40251 -1;41052 -1;41344 -1;41396 -1;42029 -1;42218 -1;42\
    449 -1;42557 -1;42780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10697 B12672.0;18786 B12672.63;20545 B12672.2;20590 B12672.34;21345 B12672.4;27368 B12672\
      .74;29482 B12672.6;29552 B12672.36;31980 B12672.8;28647 B12672.58;30062 B12672.10;32949 \
      B12672.38;34183 B12672.12;37380 B12672.52;37686 B12672.14;39586 B12672.40;40183 B12672.1\
      6;28828 B12672.62;33002 B12672.18;30132 B12672.42;34268 B12672.20;37427 B12672.75;39672 \
      B12672.22;37741 B12672.44;40251 B12672.24;41052 B12672.60;41344 B12672.26;41396 B12672.7\
      6;42029 B12672.28;42218 B12672.56;42449 B12672.30;42557 B12672.48;42780 B12672.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10691 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1827439) 67108864, degreeTerms% "10691 1;1\
    0696 -1;19175 -1;20545 -1;21149 -1;21345 -1;27910 -1;29482 -1;31833 -1;31980 -1;28009 -1;3\
    0062 -1;33488 -1;34183 -1;35794 -1;37686 -1;39993 -1;40183 -1;32755 -1;33002 -1;33958 -1;3\
    4268 -1;39321 -1;39672 -1;40071 -1;40251 -1;41177 -1;41344 -1;41963 -1;42029 -1;42384 -1;4\
    2449 -1;42660 -1;42780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10696 B12672.0;19175 B12672.1;20545 B12672.2;21149 B12672.3;21345 B12672.4;27910 B12672.5;2948\
    2 B12672.6;31833 B12672.7;31980 B12672.8;28009 B12672.9;30062 B12672.10;33488 B12672.11;34183 \
    B12672.12;35794 B12672.13;37686 B12672.14;39993 B12672.15;40183 B12672.16;32755 B12672.17;3300\
    2 B12672.18;33958 B12672.19;34268 B12672.20;39321 B12672.21;39672 B12672.22;40071 B12672.23;40\
    251 B12672.24;41177 B12672.25;41344 B12672.26;41963 B12672.27;42029 B12672.28;42384 B12672.29;\
    42449 B12672.30;42660 B12672.31;42780 B12672.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10691 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-656063) 33554432, degreeTerms% "10691 1;10\
    695 -1;19623 -1;20590 -1;21149 -1;21345 -1;29013 -1;29552 -1;31833 -1;31980 -1;32696 -1;32\
    949 -1;33488 -1;34183 -1;39248 -1;39586 -1;39993 -1;40183 -1;29365 -1;30132 -1;33958 -1;34\
    268 -1;37612 -1;37741 -1;40071 -1;40251 -1;41250 -1;41396 -1;41963 -1;42029 -1;42500 -1;42\
    557 -1;42660 -1;42780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10695 B12672.0;19623 B12672.33;20590 B12672.34;21149 B12672.3;21345 B12672.4;29013 B12672\
      .35;29552 B12672.36;31833 B12672.7;31980 B12672.8;32696 B12672.37;32949 B12672.38;33488 \
      B12672.11;34183 B12672.12;39248 B12672.39;39586 B12672.40;39993 B12672.15;40183 B12672.1\
      6;29365 B12672.41;30132 B12672.42;33958 B12672.19;34268 B12672.20;37612 B12672.43;37741 \
      B12672.44;40071 B12672.23;40251 B12672.24;41250 B12672.45;41396 B12672.76;41963 B12672.2\
      7;42029 B12672.28;42500 B12672.47;42557 B12672.48;42660 B12672.31;42780 B12672.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10691 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-457955) 33554432, degreeTerms% "10691 1;10\
    694 -1;25808 -1;27368 -1;27910 -1;29482 -1;29013 -1;29552 -1;31833 -1;31980 -1;33188 -1;37\
    380 -1;35794 -1;37686 -1;39248 -1;39586 -1;39993 -1;40183 -1;37101 -1;37427 -1;39321 -1;39\
    672 -1;37612 -1;37741 -1;40071 -1;40251 -1;42119 -1;42218 -1;42384 -1;42449 -1;42500 -1;42\
    557 -1;42660 -1;42780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10694 B12672.0;25808 B12672.49;27368 B12672.74;27910 B12672.5;29482 B12672.6;29013 B12672\
      .35;29552 B12672.36;31833 B12672.7;31980 B12672.8;33188 B12672.51;37380 B12672.52;35794 \
      B12672.13;37686 B12672.14;39248 B12672.39;39586 B12672.40;39993 B12672.15;40183 B12672.1\
      6;37101 B12672.66;37427 B12672.75;39321 B12672.21;39672 B12672.22;37612 B12672.43;37741 \
      B12672.44;40071 B12672.23;40251 B12672.24;42119 B12672.67;42218 B12672.56;42384 B12672.2\
      9;42449 B12672.30;42500 B12672.47;42557 B12672.48;42660 B12672.31;42780 B12672.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10691 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2311817) 67108864, degreeTerms% "10691 1;1\
    0693 -1;26645 -1;28647 -1;28009 -1;30062 -1;32696 -1;32949 -1;33488 -1;34183 -1;33188 -1;3\
    7380 -1;35794 -1;37686 -1;39248 -1;39586 -1;39993 -1;40183 -1;39160 -1;41052 -1;41177 -1;4\
    1344 -1;41250 -1;41396 -1;41963 -1;42029 -1;42119 -1;42218 -1;42384 -1;42449 -1;42500 -1;4\
    2557 -1;42660 -1;42780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10693 B12672.0;26645 B12672.57;28647 B12672.58;28009 B12672.9;30062 B12672.10;32696 B12672.37;\
    32949 B12672.38;33488 B12672.11;34183 B12672.12;33188 B12672.51;37380 B12672.52;35794 B12672.1\
    3;37686 B12672.14;39248 B12672.39;39586 B12672.40;39993 B12672.15;40183 B12672.16;39160 B12672\
    .59;41052 B12672.60;41177 B12672.25;41344 B12672.26;41250 B12672.45;41396 B12672.76;41963 B126\
    72.27;42029 B12672.28;42119 B12672.67;42218 B12672.56;42384 B12672.29;42449 B12672.30;42500 B1\
    2672.47;42557 B12672.48;42660 B12672.31;42780 B12672.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12720
end
end

/- ENReplay.Batches.Degree.B0199 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12736


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10691 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-27647) 16777216, degreeTerms% "10691 1;1069\
    2 -1;28177 -1;28828 -1;32755 -1;33002 -1;29365 -1;30132 -1;33958 -1;34268 -1;37101 -1;3742\
    7 -1;39321 -1;39672 -1;37612 -1;37741 -1;40071 -1;40251 -1;39160 -1;41052 -1;41177 -1;4134\
    4 -1;41250 -1;41396 -1;41963 -1;42029 -1;42119 -1;42218 -1;42384 -1;42449 -1;42500 -1;4255\
    7 -1;42660 -1;42780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10692 B12672.0;28177 B12672.61;28828 B12672.62;32755 B12672.17;33002 B12672.18;29365 B126\
      72.41;30132 B12672.42;33958 B12672.19;34268 B12672.20;37101 B12672.66;37427 B12672.75;39\
      321 B12672.21;39672 B12672.22;37612 B12672.43;37741 B12672.44;40071 B12672.23;40251 B126\
      72.24;39160 B12672.59;41052 B12672.60;41177 B12672.25;41344 B12672.26;41250 B12672.45;41\
      396 B12672.76;41963 B12672.27;42029 B12672.28;42119 B12672.67;42218 B12672.56;42384 B126\
      72.29;42449 B12672.30;42500 B12672.47;42557 B12672.48;42660 B12672.31;42780 B12672.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10698 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-252313) 16777216, degreeTerms% "10698 1;10704 -\
    1;18787 -1;20546 -1;20594 -1;21346 -1;27372 -1;29483 -1;29561 -1;31981 -1;28645 -1;30060 -1;32\
    948 -1;34182 -1;37382 -1;37688 -1;39587 -1;40184 -1;28832 -1;33006 -1;30136 -1;34273 -1;37431 \
    -1;39678 -1;37744 -1;40255 -1;41051 -1;41343 -1;41394 -1;42028 -1;42219 -1;42450 -1;42559 -1;4\
    2781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10704 B12672.0;18787 B12672.63;20546 B12672.2;20594 B12672.34;21346 B12672.4;27372 B12672\
      .50;29483 B12672.6;29561 B12672.36;31981 B12672.8;28645 B12672.58;30060 B12672.10;32948 \
      B12672.38;34182 B12672.12;37382 B12672.52;37688 B12672.14;39587 B12672.40;40184 B12672.1\
      6;28832 B12672.62;33006 B12672.18;30136 B12672.42;34273 B12672.20;37431 B12672.54;39678 \
      B12672.22;37744 B12672.44;40255 B12672.24;41051 B12672.60;41343 B12672.26;41394 B12672.4\
      6;42028 B12672.28;42219 B12672.56;42450 B12672.30;42559 B12672.48;42781 B12672.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10698 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-994465) 67108864, degreeTerms% "10698 1;10703 -\
    1;19176 -1;20546 -1;21150 -1;21346 -1;27912 -1;29483 -1;31835 -1;31981 -1;28007 -1;30060 -1;33\
    486 -1;34182 -1;35796 -1;37688 -1;39994 -1;40184 -1;32760 -1;33006 -1;33964 -1;34273 -1;39327 \
    -1;39678 -1;40077 -1;40255 -1;41176 -1;41343 -1;41962 -1;42028 -1;42385 -1;42450 -1;42661 -1;4\
    2781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10703 B12672.0;19176 B12672.1;20546 B12672.2;21150 B12672.3;21346 B12672.4;27912 B12672.5;2948\
    3 B12672.6;31835 B12672.7;31981 B12672.8;28007 B12672.9;30060 B12672.10;33486 B12672.11;34182 \
    B12672.12;35796 B12672.13;37688 B12672.14;39994 B12672.15;40184 B12672.16;32760 B12672.17;3300\
    6 B12672.18;33964 B12672.19;34273 B12672.20;39327 B12672.21;39678 B12672.22;40077 B12672.23;40\
    255 B12672.24;41176 B12672.25;41343 B12672.26;41962 B12672.27;42028 B12672.28;42385 B12672.29;\
    42450 B12672.30;42661 B12672.31;42781 B12672.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10698 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-941997) 33554432, degreeTerms% "10698 1;10702 -\
    1;19631 -1;20594 -1;21150 -1;21346 -1;29034 -1;29561 -1;31835 -1;31981 -1;32694 -1;32948 -1;33\
    486 -1;34182 -1;39249 -1;39587 -1;39994 -1;40184 -1;29382 -1;30136 -1;33964 -1;34273 -1;37636 \
    -1;37744 -1;40077 -1;40255 -1;41245 -1;41394 -1;41962 -1;42028 -1;42502 -1;42559 -1;42661 -1;4\
    2781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10702 B12672.0;19631 B12672.33;20594 B12672.34;21150 B12672.3;21346 B12672.4;29034 B12672\
      .35;29561 B12672.36;31835 B12672.7;31981 B12672.8;32694 B12672.37;32948 B12672.38;33486 \
      B12672.11;34182 B12672.12;39249 B12672.39;39587 B12672.40;39994 B12672.15;40184 B12672.1\
      6;29382 B12672.41;30136 B12672.42;33964 B12672.19;34273 B12672.20;37636 B12672.43;37744 \
      B12672.44;40077 B12672.23;40255 B12672.24;41245 B12672.45;41394 B12672.46;41962 B12672.2\
      7;42028 B12672.28;42502 B12672.47;42559 B12672.48;42661 B12672.31;42781 B12672.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10698 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-813931) 67108864, degreeTerms% "10698 1;10701 -\
    1;25836 -1;27372 -1;27912 -1;29483 -1;29034 -1;29561 -1;31835 -1;31981 -1;33209 -1;37382 -1;35\
    796 -1;37688 -1;39249 -1;39587 -1;39994 -1;40184 -1;37124 -1;37431 -1;39327 -1;39678 -1;37636 \
    -1;37744 -1;40077 -1;40255 -1;42127 -1;42219 -1;42385 -1;42450 -1;42502 -1;42559 -1;42661 -1;4\
    2781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10701 B12672.0;25836 B12672.49;27372 B12672.50;27912 B12672.5;29483 B12672.6;29034 B12672\
      .35;29561 B12672.36;31835 B12672.7;31981 B12672.8;33209 B12672.51;37382 B12672.52;35796 \
      B12672.13;37688 B12672.14;39249 B12672.39;39587 B12672.40;39994 B12672.15;40184 B12672.1\
      6;37124 B12672.66;37431 B12672.54;39327 B12672.21;39678 B12672.22;37636 B12672.43;37744 \
      B12672.44;40077 B12672.23;40255 B12672.24;42127 B12672.67;42219 B12672.56;42385 B12672.2\
      9;42450 B12672.30;42502 B12672.47;42559 B12672.48;42661 B12672.31;42781 B12672.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10698 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-986345) 67108864, degreeTerms% "10698 1;10700 -\
    1;26612 -1;28645 -1;28007 -1;30060 -1;32694 -1;32948 -1;33486 -1;34182 -1;33209 -1;37382 -1;35\
    796 -1;37688 -1;39249 -1;39587 -1;39994 -1;40184 -1;39136 -1;41051 -1;41176 -1;41343 -1;41245 \
    -1;41394 -1;41962 -1;42028 -1;42127 -1;42219 -1;42385 -1;42450 -1;42502 -1;42559 -1;42661 -1;4\
    2781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10700 B12672.0;26612 B12672.57;28645 B12672.58;28007 B12672.9;30060 B12672.10;32694 B12672.37;\
    32948 B12672.38;33486 B12672.11;34182 B12672.12;33209 B12672.51;37382 B12672.52;35796 B12672.1\
    3;37688 B12672.14;39249 B12672.39;39587 B12672.40;39994 B12672.15;40184 B12672.16;39136 B12672\
    .59;41051 B12672.60;41176 B12672.25;41343 B12672.26;41245 B12672.45;41394 B12672.46;41962 B126\
    72.27;42028 B12672.28;42127 B12672.67;42219 B12672.56;42385 B12672.29;42450 B12672.30;42502 B1\
    2672.47;42559 B12672.48;42661 B12672.31;42781 B12672.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10698 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1141797) 67108864, degreeTerms% "10698 1;10\
    699 -1;28181 -1;28832 -1;32760 -1;33006 -1;29382 -1;30136 -1;33964 -1;34273 -1;37124 -1;37\
    431 -1;39327 -1;39678 -1;37636 -1;37744 -1;40077 -1;40255 -1;39136 -1;41051 -1;41176 -1;41\
    343 -1;41245 -1;41394 -1;41962 -1;42028 -1;42127 -1;42219 -1;42385 -1;42450 -1;42502 -1;42\
    559 -1;42661 -1;42781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10699 B12672.0;28181 B12672.61;28832 B12672.62;32760 B12672.17;33006 B12672.18;29382 B126\
      72.41;30136 B12672.42;33964 B12672.19;34273 B12672.20;37124 B12672.66;37431 B12672.54;39\
      327 B12672.21;39678 B12672.22;37636 B12672.43;37744 B12672.44;40077 B12672.23;40255 B126\
      72.24;39136 B12672.59;41051 B12672.60;41176 B12672.25;41343 B12672.26;41245 B12672.45;41\
      394 B12672.46;41962 B12672.27;42028 B12672.28;42127 B12672.67;42219 B12672.56;42385 B126\
      72.29;42450 B12672.30;42502 B12672.47;42559 B12672.48;42661 B12672.31;42781 B12672.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10705 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1408863) 67108864, degreeTerms% "10705 1;10\
    711 -1;18788 -1;20547 -1;20587 -1;21347 -1;27365 -1;29485 -1;29548 -1;31983 -1;28653 -1;30\
    065 -1;32955 -1;34192 -1;37384 -1;37692 -1;39595 -1;40197 -1;28826 -1;33000 -1;30130 -1;34\
    265 -1;37422 -1;39668 -1;37738 -1;40247 -1;41064 -1;41354 -1;41392 -1;42030 -1;42220 -1;42\
    451 -1;42554 -1;42782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10711 B12672.0;18788 B12672.63;20547 B12672.2;20587 B12672.34;21347 B12672.4;27365 B12672\
      .74;29485 B12672.6;29548 B12672.36;31983 B12672.8;28653 B12672.58;30065 B12672.77;32955 \
      B12672.38;34192 B12672.12;37384 B12672.52;37692 B12672.14;39595 B12672.40;40197 B12672.1\
      6;28826 B12672.62;33000 B12672.18;30130 B12672.42;34265 B12672.20;37422 B12672.75;39668 \
      B12672.22;37738 B12672.44;40247 B12672.24;41064 B12672.60;41354 B12672.26;41392 B12672.7\
      6;42030 B12672.78;42220 B12672.56;42451 B12672.30;42554 B12672.48;42782 B12672.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10705 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-758573) 67108864, degreeTerms% "10705 1;10710 -\
    1;19195 -1;20547 -1;21155 -1;21347 -1;27928 -1;29485 -1;31837 -1;31983 -1;28030 -1;30065 -1;33\
    515 -1;34192 -1;35812 -1;37692 -1;39998 -1;40197 -1;32753 -1;33000 -1;33954 -1;34265 -1;39317 \
    -1;39668 -1;40067 -1;40247 -1;41184 -1;41354 -1;41973 -1;42030 -1;42386 -1;42451 -1;42662 -1;4\
    2782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10710 B12672.0;19195 B12672.1;20547 B12672.2;21155 B12672.3;21347 B12672.4;27928 B12672.5;2948\
    5 B12672.6;31837 B12672.7;31983 B12672.8;28030 B12672.9;30065 B12672.77;33515 B12672.11;34192 \
    B12672.12;35812 B12672.13;37692 B12672.14;39998 B12672.15;40197 B12672.16;32753 B12672.17;3300\
    0 B12672.18;33954 B12672.19;34265 B12672.20;39317 B12672.21;39668 B12672.22;40067 B12672.23;40\
    247 B12672.24;41184 B12672.25;41354 B12672.26;41973 B12672.27;42030 B12672.78;42386 B12672.29;\
    42451 B12672.30;42662 B12672.31;42782 B12672.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10705 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-884811) 33554432, degreeTerms% "10705 1;10709 -\
    1;19615 -1;20587 -1;21155 -1;21347 -1;29003 -1;29548 -1;31837 -1;31983 -1;32705 -1;32955 -1;33\
    515 -1;34192 -1;39257 -1;39595 -1;39998 -1;40197 -1;29358 -1;30130 -1;33954 -1;34265 -1;37602 \
    -1;37738 -1;40067 -1;40247 -1;41249 -1;41392 -1;41973 -1;42030 -1;42497 -1;42554 -1;42662 -1;4\
    2782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10709 B12672.0;19615 B12672.33;20587 B12672.34;21155 B12672.3;21347 B12672.4;29003 B12672\
      .35;29548 B12672.36;31837 B12672.7;31983 B12672.8;32705 B12672.37;32955 B12672.38;33515 \
      B12672.11;34192 B12672.12;39257 B12672.39;39595 B12672.40;39998 B12672.15;40197 B12672.1\
      6;29358 B12672.41;30130 B12672.42;33954 B12672.19;34265 B12672.20;37602 B12672.43;37738 \
      B12672.44;40067 B12672.23;40247 B12672.24;41249 B12672.45;41392 B12672.76;41973 B12672.2\
      7;42030 B12672.78;42497 B12672.47;42554 B12672.48;42662 B12672.31;42782 B12672.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10705 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-300273) 33554432, degreeTerms% "10705 1;10\
    708 -1;25802 -1;27365 -1;27928 -1;29485 -1;29003 -1;29548 -1;31837 -1;31983 -1;33182 -1;37\
    384 -1;35812 -1;37692 -1;39257 -1;39595 -1;39998 -1;40197 -1;37097 -1;37422 -1;39317 -1;39\
    668 -1;37602 -1;37738 -1;40067 -1;40247 -1;42116 -1;42220 -1;42386 -1;42451 -1;42497 -1;42\
    554 -1;42662 -1;42782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10708 B12672.0;25802 B12672.49;27365 B12672.74;27928 B12672.5;29485 B12672.6;29003 B12672\
      .35;29548 B12672.36;31837 B12672.7;31983 B12672.8;33182 B12672.51;37384 B12672.52;35812 \
      B12672.13;37692 B12672.14;39257 B12672.39;39595 B12672.40;39998 B12672.15;40197 B12672.1\
      6;37097 B12672.66;37422 B12672.75;39317 B12672.21;39668 B12672.22;37602 B12672.43;37738 \
      B12672.44;40067 B12672.23;40247 B12672.24;42116 B12672.67;42220 B12672.56;42386 B12672.2\
      9;42451 B12672.30;42497 B12672.47;42554 B12672.48;42662 B12672.31;42782 B12672.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10705 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2941889) 67108864, degreeTerms% "10705 1;1\
    0707 -1;26651 -1;28653 -1;28030 -1;30065 -1;32705 -1;32955 -1;33515 -1;34192 -1;33182 -1;3\
    7384 -1;35812 -1;37692 -1;39257 -1;39595 -1;39998 -1;40197 -1;39188 -1;41064 -1;41184 -1;4\
    1354 -1;41249 -1;41392 -1;41973 -1;42030 -1;42116 -1;42220 -1;42386 -1;42451 -1;42497 -1;4\
    2554 -1;42662 -1;42782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10707 B12672.0;26651 B12672.57;28653 B12672.58;28030 B12672.9;30065 B12672.77;32705 B12672.37;\
    32955 B12672.38;33515 B12672.11;34192 B12672.12;33182 B12672.51;37384 B12672.52;35812 B12672.1\
    3;37692 B12672.14;39257 B12672.39;39595 B12672.40;39998 B12672.15;40197 B12672.16;39188 B12672\
    .59;41064 B12672.60;41184 B12672.25;41354 B12672.26;41249 B12672.45;41392 B12672.76;41973 B126\
    72.27;42030 B12672.78;42116 B12672.67;42220 B12672.56;42386 B12672.29;42451 B12672.30;42497 B1\
    2672.47;42554 B12672.48;42662 B12672.31;42782 B12672.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10705 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1380369) 67108864, degreeTerms% "10705 1;1\
    0706 -1;28175 -1;28826 -1;32753 -1;33000 -1;29358 -1;30130 -1;33954 -1;34265 -1;37097 -1;3\
    7422 -1;39317 -1;39668 -1;37602 -1;37738 -1;40067 -1;40247 -1;39188 -1;41064 -1;41184 -1;4\
    1354 -1;41249 -1;41392 -1;41973 -1;42030 -1;42116 -1;42220 -1;42386 -1;42451 -1;42497 -1;4\
    2554 -1;42662 -1;42782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10706 B12672.0;28175 B12672.61;28826 B12672.62;32753 B12672.17;33000 B12672.18;29358 B126\
      72.41;30130 B12672.42;33954 B12672.19;34265 B12672.20;37097 B12672.66;37422 B12672.75;39\
      317 B12672.21;39668 B12672.22;37602 B12672.43;37738 B12672.44;40067 B12672.23;40247 B126\
      72.24;39188 B12672.59;41064 B12672.60;41184 B12672.25;41354 B12672.26;41249 B12672.45;41\
      392 B12672.76;41973 B12672.27;42030 B12672.78;42116 B12672.67;42220 B12672.56;42386 B126\
      72.29;42451 B12672.30;42497 B12672.47;42554 B12672.48;42662 B12672.31;42782 B12672.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10712 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2455809) 67108864, degreeTerms% "10712 1;1\
    0718 -1;18789 -1;20548 -1;20588 -1;21349 -1;27369 -1;29486 -1;29550 -1;31985 -1;28650 -1;3\
    0064 -1;32953 -1;34190 -1;37386 -1;37694 -1;39596 -1;40198 -1;28827 -1;33001 -1;30131 -1;3\
    4266 -1;37424 -1;39669 -1;37739 -1;40248 -1;41061 -1;41353 -1;41393 -1;42031 -1;42221 -1;4\
    2452 -1;42555 -1;42783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10718 B12672.0;18789 B12672.63;20548 B12672.2;20588 B12672.34;21349 B12672.4;27369 B12672\
      .74;29486 B12672.6;29550 B12672.36;31985 B12672.8;28650 B12672.58;30064 B12672.77;32953 \
      B12672.38;34190 B12672.12;37386 B12672.52;37694 B12672.14;39596 B12672.40;40198 B12672.1\
      6;28827 B12672.62;33001 B12672.18;30131 B12672.42;34266 B12672.20;37424 B12672.75;39669 \
      B12672.22;37739 B12672.44;40248 B12672.24;41061 B12672.60;41353 B12672.26;41393 B12672.4\
      6;42031 B12672.28;42221 B12672.56;42452 B12672.30;42555 B12672.48;42783 B12672.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10712 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-669781) 16777216, degreeTerms% "10712 1;10\
    717 -1;19196 -1;20548 -1;21156 -1;21349 -1;27930 -1;29486 -1;31839 -1;31985 -1;28027 -1;30\
    064 -1;33510 -1;34190 -1;35815 -1;37694 -1;39999 -1;40198 -1;32754 -1;33001 -1;33955 -1;34\
    266 -1;39318 -1;39669 -1;40068 -1;40248 -1;41181 -1;41353 -1;41970 -1;42031 -1;42387 -1;42\
    452 -1;42663 -1;42783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10717 B12672.0;19196 B12672.1;20548 B12672.2;21156 B12672.3;21349 B12672.4;27930 B12672.5;2948\
    6 B12672.6;31839 B12672.7;31985 B12672.8;28027 B12672.9;30064 B12672.77;33510 B12672.11;34190 \
    B12672.12;35815 B12672.13;37694 B12672.14;39999 B12672.15;40198 B12672.16;32754 B12672.17;3300\
    1 B12672.18;33955 B12672.19;34266 B12672.20;39318 B12672.21;39669 B12672.22;40068 B12672.23;40\
    248 B12672.24;41181 B12672.25;41353 B12672.26;41970 B12672.27;42031 B12672.28;42387 B12672.29;\
    42452 B12672.30;42663 B12672.31;42783 B12672.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10712 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-538477) 16777216, degreeTerms% "10712 1;10\
    716 -1;19616 -1;20588 -1;21156 -1;21349 -1;29006 -1;29550 -1;31839 -1;31985 -1;32700 -1;32\
    953 -1;33510 -1;34190 -1;39258 -1;39596 -1;39999 -1;40198 -1;29360 -1;30131 -1;33955 -1;34\
    266 -1;37605 -1;37739 -1;40068 -1;40248 -1;41244 -1;41393 -1;41970 -1;42031 -1;42498 -1;42\
    555 -1;42663 -1;42783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10716 B12672.0;19616 B12672.33;20588 B12672.34;21156 B12672.3;21349 B12672.4;29006 B12672\
      .35;29550 B12672.36;31839 B12672.7;31985 B12672.8;32700 B12672.37;32953 B12672.38;33510 \
      B12672.11;34190 B12672.12;39258 B12672.39;39596 B12672.40;39999 B12672.15;40198 B12672.1\
      6;29360 B12672.41;30131 B12672.42;33955 B12672.19;34266 B12672.20;37605 B12672.43;37739 \
      B12672.44;40068 B12672.23;40248 B12672.24;41244 B12672.45;41393 B12672.46;41970 B12672.2\
      7;42031 B12672.28;42498 B12672.47;42555 B12672.48;42663 B12672.31;42783 B12672.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12752


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10712 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1111369) 33554432, degreeTerms% "10712 1;10\
    715 -1;25809 -1;27369 -1;27930 -1;29486 -1;29006 -1;29550 -1;31839 -1;31985 -1;33185 -1;37\
    386 -1;35815 -1;37694 -1;39258 -1;39596 -1;39999 -1;40198 -1;37106 -1;37424 -1;39318 -1;39\
    669 -1;37605 -1;37739 -1;40068 -1;40248 -1;42118 -1;42221 -1;42387 -1;42452 -1;42498 -1;42\
    555 -1;42663 -1;42783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10715 B12672.0;25809 B12672.49;27369 B12672.74;27930 B12672.5;29486 B12672.6;29006 B12672\
      .35;29550 B12672.36;31839 B12672.7;31985 B12672.8;33185 B12672.51;37386 B12672.52;35815 \
      B12672.13;37694 B12672.14;39258 B12672.39;39596 B12672.40;39999 B12672.15;40198 B12672.1\
      6;37106 B12672.66;37424 B12672.75;39318 B12672.21;39669 B12672.22;37605 B12672.43;37739 \
      B12672.44;40068 B12672.23;40248 B12672.24;42118 B12672.67;42221 B12672.56;42387 B12672.2\
      9;42452 B12672.30;42498 B12672.47;42555 B12672.48;42663 B12672.31;42783 B12672.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10712 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1804649) 67108864, degreeTerms% "10712 1;10\
    714 -1;26615 -1;28650 -1;28027 -1;30064 -1;32700 -1;32953 -1;33510 -1;34190 -1;33185 -1;37\
    386 -1;35815 -1;37694 -1;39258 -1;39596 -1;39999 -1;40198 -1;39143 -1;41061 -1;41181 -1;41\
    353 -1;41244 -1;41393 -1;41970 -1;42031 -1;42118 -1;42221 -1;42387 -1;42452 -1;42498 -1;42\
    555 -1;42663 -1;42783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10714 B12672.0;26615 B12672.57;28650 B12672.58;28027 B12672.9;30064 B12672.77;32700 B12672.37;\
    32953 B12672.38;33510 B12672.11;34190 B12672.12;33185 B12672.51;37386 B12672.52;35815 B12672.1\
    3;37694 B12672.14;39258 B12672.39;39596 B12672.40;39999 B12672.15;40198 B12672.16;39143 B12672\
    .59;41061 B12672.60;41181 B12672.25;41353 B12672.26;41244 B12672.45;41393 B12672.46;41970 B126\
    72.27;42031 B12672.28;42118 B12672.67;42221 B12672.56;42387 B12672.29;42452 B12672.30;42498 B1\
    2672.47;42555 B12672.48;42663 B12672.31;42783 B12672.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10712 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1214067) 33554432, degreeTerms% "10712 1;10\
    713 -1;28176 -1;28827 -1;32754 -1;33001 -1;29360 -1;30131 -1;33955 -1;34266 -1;37106 -1;37\
    424 -1;39318 -1;39669 -1;37605 -1;37739 -1;40068 -1;40248 -1;39143 -1;41061 -1;41181 -1;41\
    353 -1;41244 -1;41393 -1;41970 -1;42031 -1;42118 -1;42221 -1;42387 -1;42452 -1;42498 -1;42\
    555 -1;42663 -1;42783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10713 B12672.0;28176 B12672.61;28827 B12672.62;32754 B12672.17;33001 B12672.18;29360 B126\
      72.41;30131 B12672.42;33955 B12672.19;34266 B12672.20;37106 B12672.66;37424 B12672.75;39\
      318 B12672.21;39669 B12672.22;37605 B12672.43;37739 B12672.44;40068 B12672.23;40248 B126\
      72.24;39143 B12672.59;41061 B12672.60;41181 B12672.25;41353 B12672.26;41244 B12672.45;41\
      393 B12672.46;41970 B12672.27;42031 B12672.28;42118 B12672.67;42221 B12672.56;42387 B126\
      72.29;42452 B12672.30;42498 B12672.47;42555 B12672.48;42663 B12672.31;42783 B12672.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10719 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1326847) 67108864, degreeTerms% "10719 1;10\
    725 -1;18790 -1;20549 -1;20591 -1;21350 -1;27373 -1;29488 -1;29559 -1;31987 -1;28648 -1;30\
    063 -1;32951 -1;34189 -1;37391 -1;37695 -1;39599 -1;40199 -1;28831 -1;33005 -1;30135 -1;34\
    271 -1;37429 -1;39675 -1;37742 -1;40252 -1;41060 -1;41352 -1;41392 -1;42030 -1;42222 -1;42\
    453 -1;42558 -1;42784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10725 B12672.0;18790 B12672.63;20549 B12672.2;20591 B12672.34;21350 B12672.4;27373 B12672\
      .50;29488 B12672.6;29559 B12672.36;31987 B12672.8;28648 B12672.58;30063 B12672.77;32951 \
      B12672.38;34189 B12672.12;37391 B12672.52;37695 B12672.79;39599 B12672.40;40199 B12672.1\
      6;28831 B12672.62;33005 B12672.18;30135 B12672.42;34271 B12672.20;37429 B12672.54;39675 \
      B12672.22;37742 B12672.44;40252 B12672.24;41060 B12672.60;41352 B12672.26;41392 B12672.4\
      6;42030 B12672.28;42222 B12672.56;42453 B12672.30;42558 B12672.48;42784 B12672.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10719 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-24045) 2097152, degreeTerms% "10719 1;1072\
    4 -1;19197 -1;20549 -1;21161 -1;21350 -1;27933 -1;29488 -1;31844 -1;31987 -1;28025 -1;3006\
    3 -1;33508 -1;34189 -1;35821 -1;37695 -1;40002 -1;40199 -1;32759 -1;33005 -1;33962 -1;3427\
    1 -1;39324 -1;39675 -1;40074 -1;40252 -1;41180 -1;41352 -1;41969 -1;42030 -1;42388 -1;4245\
    3 -1;42664 -1;42784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10724 B12672.0;19197 B12672.1;20549 B12672.2;21161 B12672.3;21350 B12672.4;27933 B12672.5;2948\
    8 B12672.6;31844 B12672.7;31987 B12672.8;28025 B12672.9;30063 B12672.77;33508 B12672.11;34189 \
    B12672.12;35821 B12672.13;37695 B12672.79;40002 B12672.15;40199 B12672.16;32759 B12672.17;3300\
    5 B12672.18;33962 B12672.19;34271 B12672.20;39324 B12672.21;39675 B12672.22;40074 B12672.23;40\
    252 B12672.24;41180 B12672.25;41352 B12672.26;41969 B12672.27;42030 B12672.28;42388 B12672.29;\
    42453 B12672.30;42664 B12672.31;42784 B12672.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10719 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1315083) 67108864, degreeTerms% "10719 1;10\
    723 -1;19624 -1;20591 -1;21161 -1;21350 -1;29030 -1;29559 -1;31844 -1;31987 -1;32698 -1;32\
    951 -1;33508 -1;34189 -1;39261 -1;39599 -1;40002 -1;40199 -1;29377 -1;30135 -1;33962 -1;34\
    271 -1;37632 -1;37742 -1;40074 -1;40252 -1;41243 -1;41392 -1;41969 -1;42030 -1;42501 -1;42\
    558 -1;42664 -1;42784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10723 B12672.0;19624 B12672.33;20591 B12672.34;21161 B12672.3;21350 B12672.4;29030 B12672\
      .35;29559 B12672.36;31844 B12672.7;31987 B12672.8;32698 B12672.37;32951 B12672.38;33508 \
      B12672.11;34189 B12672.12;39261 B12672.39;39599 B12672.40;40002 B12672.15;40199 B12672.1\
      6;29377 B12672.41;30135 B12672.42;33962 B12672.19;34271 B12672.20;37632 B12672.43;37742 \
      B12672.44;40074 B12672.23;40252 B12672.24;41243 B12672.45;41392 B12672.46;41969 B12672.2\
      7;42030 B12672.28;42501 B12672.47;42558 B12672.48;42664 B12672.31;42784 B12672.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10719 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1283253) 67108864, degreeTerms% "10719 1;10\
    722 -1;25837 -1;27373 -1;27933 -1;29488 -1;29030 -1;29559 -1;31844 -1;31987 -1;33206 -1;37\
    391 -1;35821 -1;37695 -1;39261 -1;39599 -1;40002 -1;40199 -1;37125 -1;37429 -1;39324 -1;39\
    675 -1;37632 -1;37742 -1;40074 -1;40252 -1;42126 -1;42222 -1;42388 -1;42453 -1;42501 -1;42\
    558 -1;42664 -1;42784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10722 B12672.0;25837 B12672.49;27373 B12672.50;27933 B12672.5;29488 B12672.6;29030 B12672\
      .35;29559 B12672.36;31844 B12672.7;31987 B12672.8;33206 B12672.51;37391 B12672.52;35821 \
      B12672.13;37695 B12672.79;39261 B12672.39;39599 B12672.40;40002 B12672.15;40199 B12672.1\
      6;37125 B12672.53;37429 B12672.54;39324 B12672.21;39675 B12672.22;37632 B12672.43;37742 \
      B12672.44;40074 B12672.23;40252 B12672.24;42126 B12672.67;42222 B12672.56;42388 B12672.2\
      9;42453 B12672.30;42501 B12672.47;42558 B12672.48;42664 B12672.31;42784 B12672.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10719 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-442133) 67108864, degreeTerms% "10719 1;10721 -\
    1;26607 -1;28648 -1;28025 -1;30063 -1;32698 -1;32951 -1;33508 -1;34189 -1;33206 -1;37391 -1;35\
    821 -1;37695 -1;39261 -1;39599 -1;40002 -1;40199 -1;39134 -1;41060 -1;41180 -1;41352 -1;41243 \
    -1;41392 -1;41969 -1;42030 -1;42126 -1;42222 -1;42388 -1;42453 -1;42501 -1;42558 -1;42664 -1;4\
    2784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10721 B12672.0;26607 B12672.57;28648 B12672.58;28025 B12672.9;30063 B12672.77;32698 B12672.37;\
    32951 B12672.38;33508 B12672.11;34189 B12672.12;33206 B12672.51;37391 B12672.52;35821 B12672.1\
    3;37695 B12672.79;39261 B12672.39;39599 B12672.40;40002 B12672.15;40199 B12672.16;39134 B12672\
    .59;41060 B12672.60;41180 B12672.25;41352 B12672.26;41243 B12672.45;41392 B12672.46;41969 B126\
    72.27;42030 B12672.28;42126 B12672.67;42222 B12672.56;42388 B12672.29;42453 B12672.30;42501 B1\
    2672.47;42558 B12672.48;42664 B12672.31;42784 B12672.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10719 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1994265) 67108864, degreeTerms% "10719 1;10\
    720 -1;28180 -1;28831 -1;32759 -1;33005 -1;29377 -1;30135 -1;33962 -1;34271 -1;37125 -1;37\
    429 -1;39324 -1;39675 -1;37632 -1;37742 -1;40074 -1;40252 -1;39134 -1;41060 -1;41180 -1;41\
    352 -1;41243 -1;41392 -1;41969 -1;42030 -1;42126 -1;42222 -1;42388 -1;42453 -1;42501 -1;42\
    558 -1;42664 -1;42784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10720 B12672.0;28180 B12672.61;28831 B12672.62;32759 B12672.17;33005 B12672.18;29377 B126\
      72.41;30135 B12672.42;33962 B12672.19;34271 B12672.20;37125 B12672.53;37429 B12672.54;39\
      324 B12672.21;39675 B12672.22;37632 B12672.43;37742 B12672.44;40074 B12672.23;40252 B126\
      72.24;39134 B12672.59;41060 B12672.60;41180 B12672.25;41352 B12672.26;41243 B12672.45;41\
      392 B12672.46;41969 B12672.27;42030 B12672.28;42126 B12672.67;42222 B12672.56;42388 B126\
      72.29;42453 B12672.30;42501 B12672.47;42558 B12672.48;42664 B12672.31;42784 B12672.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10726 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-389249) 16777216, degreeTerms% "10726 1;10732 -\
    1;18791 -1;20598 -1;20608 -1;21351 -1;27374 -1;29569 -1;29582 -1;31990 -1;28841 -1;30145 -1;33\
    016 -1;34286 -1;37440 -1;37751 -1;39696 -1;40265 -1;28864 -1;33027 -1;30158 -1;34300 -1;37449 \
    -1;39710 -1;37761 -1;40276 -1;41070 -1;41404 -1;41412 -1;42032 -1;42283 -1;42680 -1;42694 -1;4\
    2832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10732 B12672.80;18791 B12672.81;20598 B12672.82;20608 B12672.83;21351 B12672.84;27374 B12672.8\
    5;29569 B12672.86;29582 B12672.87;31990 B12672.88;28841 B12672.89;30145 B12672.90;33016 B12672\
    .91;34286 B12672.92;37440 B12672.93;37751 B12672.94;39696 B12672.95;40265 B12672.96;28864 B126\
    72.97;33027 B12672.98;30158 B12672.99;34300 B12672.100;37449 B12672.101;39710 B12672.102;3776\
    1 B12672.103;40276 B12672.104;41070 B12672.105;41404 B12672.106;41412 B12672.107;42032 B12672.\
    108;42283 B12672.109;42680 B12672.110;42694 B12672.111;42832 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10726 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1041485) 67108864, degreeTerms% "10726 1;1\
    0731 -1;19660 -1;20598 -1;21258 -1;21351 -1;29039 -1;29569 -1;31847 -1;31990 -1;29413 -1;3\
    0145 -1;33975 -1;34286 -1;37645 -1;37751 -1;40095 -1;40265 -1;32786 -1;33027 -1;33983 -1;3\
    4300 -1;39358 -1;39710 -1;40109 -1;40276 -1;41264 -1;41404 -1;41975 -1;42032 -1;42560 -1;4\
    2680 -1;42785 -1;42832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10731 B12672.80;19660 B12672.113;20598 B12672.82;21258 B12672.114;21351 B12672.84;29039 B12672\
    .115;29569 B12672.86;31847 B12672.116;31990 B12672.88;29413 B12672.117;30145 B12672.90;33975 B\
    12672.118;34286 B12672.92;37645 B12672.119;37751 B12672.94;40095 B12672.120;40265 B12672.96;32\
    786 B12672.121;33027 B12672.98;33983 B12672.122;34300 B12672.100;39358 B12672.123;39710 B12672\
    .102;40109 B12672.124;40276 B12672.104;41264 B12672.125;41404 B12672.106;41975 B12672.126;4203\
    2 B12672.108;42560 B12672.127;42680 B12672.110;42785 B12672.128;42832 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10726 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-150037) 8388608, degreeTerms% "10726 1;10730 -\
    1;19705 -1;20608 -1;21258 -1;21351 -1;29046 -1;29582 -1;31847 -1;31990 -1;32774 -1;33016 -1;33\
    975 -1;34286 -1;39345 -1;39696 -1;40095 -1;40265 -1;29470 -1;30158 -1;33983 -1;34300 -1;37653 \
    -1;37761 -1;40109 -1;40276 -1;41277 -1;41412 -1;41975 -1;42032 -1;42574 -1;42694 -1;42785 -1;4\
    2832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10730 B12672.80;19705 B12672.129;20608 B12672.83;21258 B12672.114;21351 B12672.84;29046 B12672\
    .130;29582 B12672.87;31847 B12672.116;31990 B12672.88;32774 B12672.131;33016 B12672.91;33975 B\
    12672.118;34286 B12672.92;39345 B12672.132;39696 B12672.95;40095 B12672.120;40265 B12672.96;29\
    470 B12672.133;30158 B12672.99;33983 B12672.122;34300 B12672.100;37653 B12672.134;37761 B12672\
    .103;40109 B12672.124;40276 B12672.104;41277 B12672.135;41412 B12672.107;41975 B12672.126;4203\
    2 B12672.108;42574 B12672.136;42694 B12672.111;42785 B12672.128;42832 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10726 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-322723) 16777216, degreeTerms% "10726 1;10\
    729 -1;26481 -1;27374 -1;29039 -1;29569 -1;29046 -1;29582 -1;31847 -1;31990 -1;37127 -1;37\
    440 -1;37645 -1;37751 -1;39345 -1;39696 -1;40095 -1;40265 -1;37160 -1;37449 -1;39358 -1;39\
    710 -1;37653 -1;37761 -1;40109 -1;40276 -1;42223 -1;42283 -1;42560 -1;42680 -1;42574 -1;42\
    694 -1;42785 -1;42832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10729 B12672.80;26481 B12672.137;27374 B12672.85;29039 B12672.115;29569 B12672.86;29046 B12672\
    .130;29582 B12672.87;31847 B12672.116;31990 B12672.88;37127 B12672.138;37440 B12672.93;37645 B\
    12672.119;37751 B12672.94;39345 B12672.132;39696 B12672.95;40095 B12672.120;40265 B12672.96;37\
    160 B12672.139;37449 B12672.101;39358 B12672.123;39710 B12672.102;37653 B12672.134;37761 B1267\
    2.103;40109 B12672.124;40276 B12672.104;42223 B12672.140;42283 B12672.109;42560 B12672.127;426\
    80 B12672.110;42574 B12672.136;42694 B12672.111;42785 B12672.128;42832 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10726 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-667523) 33554432, degreeTerms% "10726 1;10\
    728 -1;28190 -1;28841 -1;29413 -1;30145 -1;32774 -1;33016 -1;33975 -1;34286 -1;37127 -1;37\
    440 -1;37645 -1;37751 -1;39345 -1;39696 -1;40095 -1;40265 -1;40911 -1;41070 -1;41264 -1;41\
    404 -1;41277 -1;41412 -1;41975 -1;42032 -1;42223 -1;42283 -1;42560 -1;42680 -1;42574 -1;42\
    694 -1;42785 -1;42832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10728 B12672.80;28190 B12672.141;28841 B12672.89;29413 B12672.117;30145 B12672.90;32774 B12672\
    .131;33016 B12672.91;33975 B12672.118;34286 B12672.92;37127 B12672.138;37440 B12672.93;37645 B\
    12672.119;37751 B12672.94;39345 B12672.132;39696 B12672.95;40095 B12672.120;40265 B12672.96;40\
    911 B12672.142;41070 B12672.105;41264 B12672.125;41404 B12672.106;41277 B12672.135;41412 B1267\
    2.107;41975 B12672.126;42032 B12672.108;42223 B12672.140;42283 B12672.109;42560 B12672.127;426\
    80 B12672.110;42574 B12672.136;42694 B12672.111;42785 B12672.128;42832 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10726 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-247087) 16777216, degreeTerms% "10726 1;10\
    727 -1;28211 -1;28864 -1;32786 -1;33027 -1;29470 -1;30158 -1;33983 -1;34300 -1;37160 -1;37\
    449 -1;39358 -1;39710 -1;37653 -1;37761 -1;40109 -1;40276 -1;40911 -1;41070 -1;41264 -1;41\
    404 -1;41277 -1;41412 -1;41975 -1;42032 -1;42223 -1;42283 -1;42560 -1;42680 -1;42574 -1;42\
    694 -1;42785 -1;42832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10727 B12672.80;28211 B12672.143;28864 B12672.97;32786 B12672.121;33027 B12672.98;29470 B12672\
    .133;30158 B12672.99;33983 B12672.122;34300 B12672.100;37160 B12672.139;37449 B12672.101;3935\
    8 B12672.123;39710 B12672.102;37653 B12672.134;37761 B12672.103;40109 B12672.124;40276 B12672.\
    104;40911 B12672.142;41070 B12672.105;41264 B12672.125;41404 B12672.106;41277 B12672.135;4141\
    2 B12672.107;41975 B12672.126;42032 B12672.108;42223 B12672.140;42283 B12672.109;42560 B12672.\
    127;42680 B12672.110;42574 B12672.136;42694 B12672.111;42785 B12672.128;42832 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10733 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-217075) 33554432, degreeTerms% "10733 1;10737 \
    -1;18792 -1;20599 -2;21352 -1;27375 -1;29570 -2;31991 -1;28843 -2;30146 -2;33017 -2;34287 -2;3\
    7441 -2;37752 -2;39697 -2;40266 -2;41071 -1;41405 -2;42033 -1;42284 -1;42681 -2;42833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10737 B12672.144;18792 B12672.81;20599 B12672.82;20599 B12672.83;21352 B12672.84;27375 B12672.\
    85;29570 B12672.86;29570 B12672.87;31991 B12672.88;28843 B12672.89;30146 B12672.90;33017 B1267\
    2.91;34287 B12672.92;37441 B12672.93;37752 B12672.94;39697 B12672.95;40266 B12672.96;28843 B12\
    672.97;33017 B12672.98;30146 B12672.99;34287 B12672.100;37441 B12672.101;39697 B12672.102;3775\
    2 B12672.103;40266 B12672.104;41071 B12672.105;41405 B12672.106;41405 B12672.107;42033 B12672.\
    108;42284 B12672.109;42681 B12672.110;42681 B12672.111;42833 B12672.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12768


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10733 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-15769) 4194304, degreeTerms% "10733 1;1073\
    6 -1;19665 -1;20599 -1;21259 -1;21352 -1;29040 -1;29570 -1;31848 -1;31991 -1;29419 -1;3014\
    6 -1;33976 -2;34287 -2;37646 -1;37752 -1;40096 -2;40266 -2;32775 -1;33017 -1;39346 -1;3969\
    7 -1;41265 -1;41405 -1;41976 -1;42033 -1;42561 -1;42681 -1;42786 -1;42833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10736 B12672.144;19665 B12672.113;20599 B12672.82;21259 B12672.114;21352 B12672.84;29040 B1267\
    2.115;29570 B12672.86;31848 B12672.116;31991 B12672.88;29419 B12672.117;30146 B12672.90;33976 \
    B12672.118;34287 B12672.92;37646 B12672.119;37752 B12672.94;40096 B12672.120;40266 B12672.96;3\
    2775 B12672.121;33017 B12672.98;33976 B12672.122;34287 B12672.100;39346 B12672.123;39697 B1267\
    2.102;40096 B12672.124;40266 B12672.104;41265 B12672.125;41405 B12672.106;41976 B12672.126;420\
    33 B12672.108;42561 B12672.127;42681 B12672.110;42786 B12672.128;42833 B12672.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10733 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-15769) 4194304, degreeTerms% "10733 1;1073\
    6 -1;19665 -1;20599 -1;21259 -1;21352 -1;29040 -1;29570 -1;31848 -1;31991 -1;32775 -1;3301\
    7 -1;33976 -2;34287 -2;39346 -1;39697 -1;40096 -2;40266 -2;29419 -1;30146 -1;37646 -1;3775\
    2 -1;41265 -1;41405 -1;41976 -1;42033 -1;42561 -1;42681 -1;42786 -1;42833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10736 B12672.144;19665 B12672.113;20599 B12672.82;21259 B12672.114;21352 B12672.84;29040 B1267\
    2.115;29570 B12672.86;31848 B12672.116;31991 B12672.88;29419 B12672.117;30146 B12672.90;33976 \
    B12672.118;34287 B12672.92;37646 B12672.119;37752 B12672.94;40096 B12672.120;40266 B12672.96;3\
    2775 B12672.121;33017 B12672.98;33976 B12672.122;34287 B12672.100;39346 B12672.123;39697 B1267\
    2.102;40096 B12672.124;40266 B12672.104;41265 B12672.125;41405 B12672.106;41976 B12672.126;420\
    33 B12672.108;42561 B12672.127;42681 B12672.110;42786 B12672.128;42833 B12672.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10733 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-201601) 33554432, degreeTerms% "10733 1;10735 -\
    1;26482 -1;27375 -1;29040 -2;29570 -2;31848 -1;31991 -1;37130 -2;37441 -2;37646 -2;37752 -2;39\
    346 -2;39697 -2;40096 -2;40266 -2;42224 -1;42284 -1;42561 -2;42681 -2;42786 -1;42833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10735 B12672.144;26482 B12672.137;27375 B12672.85;29040 B12672.115;29570 B12672.86;29040 B1267\
    2.130;29570 B12672.87;31848 B12672.116;31991 B12672.88;37130 B12672.138;37441 B12672.93;37646 \
    B12672.119;37752 B12672.94;39346 B12672.132;39697 B12672.95;40096 B12672.120;40266 B12672.96;3\
    7130 B12672.139;37441 B12672.101;39346 B12672.123;39697 B12672.102;37646 B12672.134;37752 B126\
    72.103;40096 B12672.124;40266 B12672.104;42224 B12672.140;42284 B12672.109;42561 B12672.127;42\
    681 B12672.110;42561 B12672.136;42681 B12672.111;42786 B12672.128;42833 B12672.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10733 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-467079) 67108864, degreeTerms% "10733 1;10734 -\
    1;28192 -1;28843 -1;29419 -1;30146 -1;32775 -1;33017 -1;33976 -1;34287 -1;37130 -1;37441 -1;37\
    646 -1;37752 -1;39346 -1;39697 -1;40096 -1;40266 -1;40912 -1;41071 -1;41265 -2;41405 -2;41976 \
    -1;42033 -1;42224 -1;42284 -1;42561 -2;42681 -2;42786 -1;42833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10734 B12672.144;28192 B12672.141;28843 B12672.89;29419 B12672.117;30146 B12672.90;32775 B1267\
    2.131;33017 B12672.91;33976 B12672.118;34287 B12672.92;37130 B12672.138;37441 B12672.93;37646 \
    B12672.119;37752 B12672.94;39346 B12672.132;39697 B12672.95;40096 B12672.120;40266 B12672.96;4\
    0912 B12672.142;41071 B12672.105;41265 B12672.125;41405 B12672.106;41265 B12672.135;41405 B126\
    72.107;41976 B12672.126;42033 B12672.108;42224 B12672.140;42284 B12672.109;42561 B12672.127;42\
    681 B12672.110;42561 B12672.136;42681 B12672.111;42786 B12672.128;42833 B12672.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10733 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-467079) 67108864, degreeTerms% "10733 1;10734 -\
    1;28192 -1;28843 -1;32775 -1;33017 -1;29419 -1;30146 -1;33976 -1;34287 -1;37130 -1;37441 -1;39\
    346 -1;39697 -1;37646 -1;37752 -1;40096 -1;40266 -1;40912 -1;41071 -1;41265 -2;41405 -2;41976 \
    -1;42033 -1;42224 -1;42284 -1;42561 -2;42681 -2;42786 -1;42833 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10734 B12672.144;28192 B12672.141;28843 B12672.89;29419 B12672.117;30146 B12672.90;32775 B1267\
    2.131;33017 B12672.91;33976 B12672.118;34287 B12672.92;37130 B12672.138;37441 B12672.93;37646 \
    B12672.119;37752 B12672.94;39346 B12672.132;39697 B12672.95;40096 B12672.120;40266 B12672.96;4\
    0912 B12672.142;41071 B12672.105;41265 B12672.125;41405 B12672.106;41265 B12672.135;41405 B126\
    72.107;41976 B12672.126;42033 B12672.108;42224 B12672.140;42284 B12672.109;42561 B12672.127;42\
    681 B12672.110;42561 B12672.136;42681 B12672.111;42786 B12672.128;42833 B12672.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10738 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-644711) 33554432, degreeTerms% "10738 1;10744 -\
    1;18793 -1;20600 -1;20609 -1;21353 -1;27375 -1;29571 -1;29583 -1;31992 -1;28844 -1;30149 -1;33\
    019 -1;34290 -1;37441 -1;37753 -1;39699 -1;40267 -1;28865 -1;33029 -1;30161 -1;34303 -1;37451 \
    -1;39712 -1;37763 -1;40278 -1;41075 -1;41407 -1;41416 -1;42035 -1;42285 -1;42682 -1;42695 -1;4\
    2834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10744 B12672.80;18793 B12672.81;20600 B12672.82;20609 B12672.83;21353 B12672.84;27375 B12672.1\
    45;29571 B12672.86;29583 B12672.87;31992 B12672.88;28844 B12672.89;30149 B12672.90;33019 B1267\
    2.91;34290 B12672.92;37441 B12672.146;37753 B12672.94;39699 B12672.95;40267 B12672.96;28865 B1\
    2672.97;33029 B12672.98;30161 B12672.99;34303 B12672.100;37451 B12672.101;39712 B12672.102;377\
    63 B12672.103;40278 B12672.104;41075 B12672.105;41407 B12672.147;41416 B12672.107;42035 B12672\
    .148;42285 B12672.109;42682 B12672.110;42695 B12672.111;42834 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10738 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-916081) 67108864, degreeTerms% "10738 1;10743 -\
    1;19666 -1;20600 -1;21260 -1;21353 -1;29041 -1;29571 -1;31849 -1;31992 -1;29420 -1;30149 -1;33\
    978 -1;34290 -1;37647 -1;37753 -1;40097 -1;40267 -1;32788 -1;33029 -1;33985 -1;34303 -1;39359 \
    -1;39712 -1;40110 -1;40278 -1;41268 -1;41407 -1;41979 -1;42035 -1;42562 -1;42682 -1;42787 -1;4\
    2834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10743 B12672.80;19666 B12672.113;20600 B12672.82;21260 B12672.114;21353 B12672.84;29041 B12672\
    .115;29571 B12672.86;31849 B12672.116;31992 B12672.88;29420 B12672.117;30149 B12672.90;33978 B\
    12672.118;34290 B12672.92;37647 B12672.119;37753 B12672.94;40097 B12672.120;40267 B12672.96;32\
    788 B12672.121;33029 B12672.98;33985 B12672.122;34303 B12672.100;39359 B12672.123;39712 B12672\
    .102;40110 B12672.124;40278 B12672.104;41268 B12672.125;41407 B12672.147;41979 B12672.126;4203\
    5 B12672.148;42562 B12672.127;42682 B12672.110;42787 B12672.128;42834 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10738 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-194093) 8388608, degreeTerms% "10738 1;1074\
    2 -1;19706 -1;20609 -1;21260 -1;21353 -1;29047 -1;29583 -1;31849 -1;31992 -1;32777 -1;3301\
    9 -1;33978 -1;34290 -1;39347 -1;39699 -1;40097 -1;40267 -1;29471 -1;30161 -1;33985 -1;3430\
    3 -1;37654 -1;37763 -1;40110 -1;40278 -1;41280 -1;41416 -1;41979 -1;42035 -1;42575 -1;4269\
    5 -1;42787 -1;42834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10742 B12672.80;19706 B12672.129;20609 B12672.83;21260 B12672.114;21353 B12672.84;29047 B12672\
    .130;29583 B12672.87;31849 B12672.116;31992 B12672.88;32777 B12672.131;33019 B12672.91;33978 B\
    12672.118;34290 B12672.92;39347 B12672.132;39699 B12672.95;40097 B12672.120;40267 B12672.96;29\
    471 B12672.133;30161 B12672.99;33985 B12672.122;34303 B12672.100;37654 B12672.134;37763 B12672\
    .103;40110 B12672.124;40278 B12672.104;41280 B12672.135;41416 B12672.107;41979 B12672.126;4203\
    5 B12672.148;42575 B12672.136;42695 B12672.111;42787 B12672.128;42834 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10738 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-560041) 33554432, degreeTerms% "10738 1;10741 -\
    1;26462 -1;27375 -1;29041 -1;29571 -1;29047 -1;29583 -1;31849 -1;31992 -1;37128 -1;37441 -1;37\
    647 -1;37753 -1;39347 -1;39699 -1;40097 -1;40267 -1;37141 -1;37451 -1;39359 -1;39712 -1;37654 \
    -1;37763 -1;40110 -1;40278 -1;42225 -1;42285 -1;42562 -1;42682 -1;42575 -1;42695 -1;42787 -1;4\
    2834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10741 B12672.80;26462 B12672.137;27375 B12672.145;29041 B12672.115;29571 B12672.86;29047 \
      B12672.130;29583 B12672.87;31849 B12672.116;31992 B12672.88;37128 B12672.138;37441 B1267\
      2.146;37647 B12672.119;37753 B12672.94;39347 B12672.132;39699 B12672.95;40097 B12672.120\
      \x3b40267 B12672.96;37141 B12672.139;37451 B12672.101;39359 B12672.123;39712 B12672.102;\
      37654 B12672.134;37763 B12672.103;40110 B12672.124;40278 B12672.104;42225 B12672.140;422\
      85 B12672.109;42562 B12672.127;42682 B12672.110;42575 B12672.136;42695 B12672.111;42787 \
      B12672.128;42834 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10738 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1838443) 67108864, degreeTerms% "10738 1;10\
    740 -1;28193 -1;28844 -1;29420 -1;30149 -1;32777 -1;33019 -1;33978 -1;34290 -1;37128 -1;37\
    441 -1;37647 -1;37753 -1;39347 -1;39699 -1;40097 -1;40267 -1;40915 -1;41075 -1;41268 -1;41\
    407 -1;41280 -1;41416 -1;41979 -1;42035 -1;42225 -1;42285 -1;42562 -1;42682 -1;42575 -1;42\
    695 -1;42787 -1;42834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10740 B12672.80;28193 B12672.141;28844 B12672.89;29420 B12672.117;30149 B12672.90;32777 B12672\
    .131;33019 B12672.91;33978 B12672.118;34290 B12672.92;37128 B12672.138;37441 B12672.146;37647 \
    B12672.119;37753 B12672.94;39347 B12672.132;39699 B12672.95;40097 B12672.120;40267 B12672.96;4\
    0915 B12672.142;41075 B12672.105;41268 B12672.125;41407 B12672.147;41280 B12672.135;41416 B126\
    72.107;41979 B12672.126;42035 B12672.148;42225 B12672.140;42285 B12672.109;42562 B12672.127;42\
    682 B12672.110;42575 B12672.136;42695 B12672.111;42787 B12672.128;42834 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10738 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-454513) 33554432, degreeTerms% "10738 1;10\
    739 -1;28212 -1;28865 -1;32788 -1;33029 -1;29471 -1;30161 -1;33985 -1;34303 -1;37141 -1;37\
    451 -1;39359 -1;39712 -1;37654 -1;37763 -1;40110 -1;40278 -1;40915 -1;41075 -1;41268 -1;41\
    407 -1;41280 -1;41416 -1;41979 -1;42035 -1;42225 -1;42285 -1;42562 -1;42682 -1;42575 -1;42\
    695 -1;42787 -1;42834 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10739 B12672.80;28212 B12672.143;28865 B12672.97;32788 B12672.121;33029 B12672.98;29471 B12672\
    .133;30161 B12672.99;33985 B12672.122;34303 B12672.100;37141 B12672.139;37451 B12672.101;3935\
    9 B12672.123;39712 B12672.102;37654 B12672.134;37763 B12672.103;40110 B12672.124;40278 B12672.\
    104;40915 B12672.142;41075 B12672.105;41268 B12672.125;41407 B12672.147;41280 B12672.135;4141\
    6 B12672.107;41979 B12672.126;42035 B12672.148;42225 B12672.140;42285 B12672.109;42562 B12672.\
    127;42682 B12672.110;42575 B12672.136;42695 B12672.111;42787 B12672.128;42834 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10745 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1794361) 67108864, degreeTerms% "10745 1;1\
    0751 -1;18794 -1;20601 -1;20611 -1;21354 -1;27376 -1;29573 -1;29586 -1;31993 -1;28842 -1;3\
    0147 -1;33018 -1;34289 -1;37442 -1;37754 -1;39700 -1;40268 -1;28867 -1;33030 -1;30162 -1;3\
    4304 -1;37453 -1;39714 -1;37765 -1;40280 -1;41073 -1;41406 -1;41415 -1;42034 -1;42286 -1;4\
    2683 -1;42697 -1;42835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10751 B12672.80;18794 B12672.81;20601 B12672.82;20611 B12672.83;21354 B12672.84;27376 B12672.1\
    45;29573 B12672.86;29586 B12672.87;31993 B12672.88;28842 B12672.89;30147 B12672.90;33018 B1267\
    2.91;34289 B12672.92;37442 B12672.146;37754 B12672.94;39700 B12672.95;40268 B12672.96;28867 B1\
    2672.97;33030 B12672.98;30162 B12672.99;34304 B12672.100;37453 B12672.101;39714 B12672.102;377\
    65 B12672.103;40280 B12672.104;41073 B12672.105;41406 B12672.106;41415 B12672.107;42034 B12672\
    .108;42286 B12672.109;42683 B12672.110;42697 B12672.111;42835 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10745 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1534687) 67108864, degreeTerms% "10745 1;1\
    0750 -1;19667 -1;20601 -1;21261 -1;21354 -1;29042 -1;29573 -1;31850 -1;31993 -1;29418 -1;3\
    0147 -1;33977 -1;34289 -1;37648 -1;37754 -1;40098 -1;40268 -1;32789 -1;33030 -1;33986 -1;3\
    4304 -1;39361 -1;39714 -1;40112 -1;40280 -1;41266 -1;41406 -1;41977 -1;42034 -1;42563 -1;4\
    2683 -1;42788 -1;42835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10750 B12672.80;19667 B12672.113;20601 B12672.82;21261 B12672.114;21354 B12672.84;29042 B12672\
    .115;29573 B12672.86;31850 B12672.116;31993 B12672.88;29418 B12672.117;30147 B12672.90;33977 B\
    12672.118;34289 B12672.92;37648 B12672.119;37754 B12672.94;40098 B12672.120;40268 B12672.96;32\
    789 B12672.121;33030 B12672.98;33986 B12672.122;34304 B12672.100;39361 B12672.123;39714 B12672\
    .102;40112 B12672.124;40280 B12672.104;41266 B12672.125;41406 B12672.106;41977 B12672.126;4203\
    4 B12672.108;42563 B12672.127;42683 B12672.110;42788 B12672.128;42835 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10745 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-854673) 33554432, degreeTerms% "10745 1;10\
    749 -1;19708 -1;20611 -1;21261 -1;21354 -1;29049 -1;29586 -1;31850 -1;31993 -1;32776 -1;33\
    018 -1;33977 -1;34289 -1;39348 -1;39700 -1;40098 -1;40268 -1;29472 -1;30162 -1;33986 -1;34\
    304 -1;37656 -1;37765 -1;40112 -1;40280 -1;41279 -1;41415 -1;41977 -1;42034 -1;42577 -1;42\
    697 -1;42788 -1;42835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10749 B12672.80;19708 B12672.129;20611 B12672.83;21261 B12672.114;21354 B12672.84;29049 B12672\
    .130;29586 B12672.87;31850 B12672.116;31993 B12672.88;32776 B12672.131;33018 B12672.91;33977 B\
    12672.118;34289 B12672.92;39348 B12672.132;39700 B12672.95;40098 B12672.120;40268 B12672.96;29\
    472 B12672.133;30162 B12672.99;33986 B12672.122;34304 B12672.100;37656 B12672.134;37765 B12672\
    .103;40112 B12672.124;40280 B12672.104;41279 B12672.135;41415 B12672.107;41977 B12672.126;4203\
    4 B12672.108;42577 B12672.136;42697 B12672.111;42788 B12672.128;42835 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10745 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1519611) 67108864, degreeTerms% "10745 1;1\
    0748 -1;26483 -1;27376 -1;29042 -1;29573 -1;29049 -1;29586 -1;31850 -1;31993 -1;37129 -1;3\
    7442 -1;37648 -1;37754 -1;39348 -1;39700 -1;40098 -1;40268 -1;37161 -1;37453 -1;39361 -1;3\
    9714 -1;37656 -1;37765 -1;40112 -1;40280 -1;42226 -1;42286 -1;42563 -1;42683 -1;42577 -1;4\
    2697 -1;42788 -1;42835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10748 B12672.80;26483 B12672.137;27376 B12672.145;29042 B12672.115;29573 B12672.86;29049 \
      B12672.130;29586 B12672.87;31850 B12672.116;31993 B12672.88;37129 B12672.138;37442 B1267\
      2.146;37648 B12672.119;37754 B12672.94;39348 B12672.132;39700 B12672.95;40098 B12672.120\
      \x3b40268 B12672.96;37161 B12672.139;37453 B12672.101;39361 B12672.123;39714 B12672.102;\
      37656 B12672.134;37765 B12672.103;40112 B12672.124;40280 B12672.104;42226 B12672.140;422\
      86 B12672.109;42563 B12672.127;42683 B12672.110;42577 B12672.136;42697 B12672.111;42788 \
      B12672.128;42835 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10745 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-755585) 67108864, degreeTerms% "10745 1;10\
    747 -1;28191 -1;28842 -1;29418 -1;30147 -1;32776 -1;33018 -1;33977 -1;34289 -1;37129 -1;37\
    442 -1;37648 -1;37754 -1;39348 -1;39700 -1;40098 -1;40268 -1;40913 -1;41073 -1;41266 -1;41\
    406 -1;41279 -1;41415 -1;41977 -1;42034 -1;42226 -1;42286 -1;42563 -1;42683 -1;42577 -1;42\
    697 -1;42788 -1;42835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10747 B12672.80;28191 B12672.141;28842 B12672.89;29418 B12672.117;30147 B12672.90;32776 B12672\
    .131;33018 B12672.91;33977 B12672.118;34289 B12672.92;37129 B12672.138;37442 B12672.146;37648 \
    B12672.119;37754 B12672.94;39348 B12672.132;39700 B12672.95;40098 B12672.120;40268 B12672.96;4\
    0913 B12672.142;41073 B12672.105;41266 B12672.125;41406 B12672.106;41279 B12672.135;41415 B126\
    72.107;41977 B12672.126;42034 B12672.108;42226 B12672.140;42286 B12672.109;42563 B12672.127;42\
    683 B12672.110;42577 B12672.136;42697 B12672.111;42788 B12672.128;42835 B12672.112"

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

end EN.Certificate.ReplayDegreeRows.Rows12768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12784


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10745 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1196883) 67108864, degreeTerms% "10745 1;10\
    746 -1;28213 -1;28867 -1;32789 -1;33030 -1;29472 -1;30162 -1;33986 -1;34304 -1;37161 -1;37\
    453 -1;39361 -1;39714 -1;37656 -1;37765 -1;40112 -1;40280 -1;40913 -1;41073 -1;41266 -1;41\
    406 -1;41279 -1;41415 -1;41977 -1;42034 -1;42226 -1;42286 -1;42563 -1;42683 -1;42577 -1;42\
    697 -1;42788 -1;42835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10746 B12672.80;28213 B12672.143;28867 B12672.97;32789 B12672.121;33030 B12672.98;29472 B12672\
    .133;30162 B12672.99;33986 B12672.122;34304 B12672.100;37161 B12672.139;37453 B12672.101;3936\
    1 B12672.123;39714 B12672.102;37656 B12672.134;37765 B12672.103;40112 B12672.124;40280 B12672.\
    104;40913 B12672.142;41073 B12672.105;41266 B12672.125;41406 B12672.106;41279 B12672.135;4141\
    5 B12672.107;41977 B12672.126;42034 B12672.108;42226 B12672.140;42286 B12672.109;42563 B12672.\
    127;42683 B12672.110;42577 B12672.136;42697 B12672.111;42788 B12672.128;42835 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10752 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-265671) 33554432, degreeTerms% "10752 1;10758 -\
    1;18795 -1;20602 -1;20610 -1;21355 -1;27377 -1;29574 -1;29585 -1;31994 -1;28846 -1;30150 -1;33\
    020 -1;34291 -1;37443 -1;37755 -1;39701 -1;40269 -1;28854 -1;33028 -1;30159 -1;34302 -1;37452 \
    -1;39713 -1;37764 -1;40279 -1;41074 -1;41407 -1;41414 -1;42035 -1;42287 -1;42684 -1;42696 -1;4\
    2836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10758 B12672.80;18795 B12672.81;20602 B12672.82;20610 B12672.83;21355 B12672.84;27377 B12672.8\
    5;29574 B12672.86;29585 B12672.87;31994 B12672.88;28846 B12672.89;30150 B12672.90;33020 B12672\
    .91;34291 B12672.92;37443 B12672.93;37755 B12672.94;39701 B12672.95;40269 B12672.96;28854 B126\
    72.97;33028 B12672.98;30159 B12672.99;34302 B12672.100;37452 B12672.101;39713 B12672.102;3776\
    4 B12672.103;40279 B12672.104;41074 B12672.105;41407 B12672.106;41414 B12672.107;42035 B12672.\
    108;42287 B12672.109;42684 B12672.110;42696 B12672.111;42836 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10752 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-360715) 33554432, degreeTerms% "10752 1;10757 -\
    1;19668 -1;20602 -1;21262 -1;21355 -1;29043 -1;29574 -1;31851 -1;31994 -1;29421 -1;30150 -1;33\
    979 -1;34291 -1;37649 -1;37755 -1;40099 -1;40269 -1;32787 -1;33028 -1;33984 -1;34302 -1;39360 \
    -1;39713 -1;40111 -1;40279 -1;41267 -1;41407 -1;41978 -1;42035 -1;42564 -1;42684 -1;42789 -1;4\
    2836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10757 B12672.80;19668 B12672.113;20602 B12672.82;21262 B12672.114;21355 B12672.84;29043 B12672\
    .115;29574 B12672.86;31851 B12672.116;31994 B12672.88;29421 B12672.117;30150 B12672.90;33979 B\
    12672.118;34291 B12672.92;37649 B12672.119;37755 B12672.94;40099 B12672.120;40269 B12672.96;32\
    787 B12672.121;33028 B12672.98;33984 B12672.122;34302 B12672.100;39360 B12672.123;39713 B12672\
    .102;40111 B12672.124;40279 B12672.104;41267 B12672.125;41407 B12672.106;41978 B12672.126;4203\
    5 B12672.108;42564 B12672.127;42684 B12672.110;42789 B12672.128;42836 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10752 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1315919) 67108864, degreeTerms% "10752 1;10\
    756 -1;19707 -1;20610 -1;21262 -1;21355 -1;29048 -1;29585 -1;31851 -1;31994 -1;32778 -1;33\
    020 -1;33979 -1;34291 -1;39349 -1;39701 -1;40099 -1;40269 -1;29464 -1;30159 -1;33984 -1;34\
    302 -1;37655 -1;37764 -1;40111 -1;40279 -1;41278 -1;41414 -1;41978 -1;42035 -1;42576 -1;42\
    696 -1;42789 -1;42836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10756 B12672.80;19707 B12672.129;20610 B12672.83;21262 B12672.114;21355 B12672.84;29048 B12672\
    .130;29585 B12672.87;31851 B12672.116;31994 B12672.88;32778 B12672.131;33020 B12672.91;33979 B\
    12672.118;34291 B12672.92;39349 B12672.132;39701 B12672.95;40099 B12672.120;40269 B12672.96;29\
    464 B12672.133;30159 B12672.99;33984 B12672.122;34302 B12672.100;37655 B12672.134;37764 B12672\
    .103;40111 B12672.124;40279 B12672.104;41278 B12672.135;41414 B12672.107;41978 B12672.126;4203\
    5 B12672.108;42576 B12672.136;42696 B12672.111;42789 B12672.128;42836 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10752 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-662733) 67108864, degreeTerms% "10752 1;10755 -\
    1;26484 -1;27377 -1;29043 -1;29574 -1;29048 -1;29585 -1;31851 -1;31994 -1;37131 -1;37443 -1;37\
    649 -1;37755 -1;39349 -1;39701 -1;40099 -1;40269 -1;37151 -1;37452 -1;39360 -1;39713 -1;37655 \
    -1;37764 -1;40111 -1;40279 -1;42227 -1;42287 -1;42564 -1;42684 -1;42576 -1;42696 -1;42789 -1;4\
    2836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10755 B12672.80;26484 B12672.137;27377 B12672.85;29043 B12672.115;29574 B12672.86;29048 B12672\
    .130;29585 B12672.87;31851 B12672.116;31994 B12672.88;37131 B12672.138;37443 B12672.93;37649 B\
    12672.119;37755 B12672.94;39349 B12672.132;39701 B12672.95;40099 B12672.120;40269 B12672.96;37\
    151 B12672.139;37452 B12672.101;39360 B12672.123;39713 B12672.102;37655 B12672.134;37764 B1267\
    2.103;40111 B12672.124;40279 B12672.104;42227 B12672.140;42287 B12672.109;42564 B12672.127;426\
    84 B12672.110;42576 B12672.136;42696 B12672.111;42789 B12672.128;42836 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10752 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-64131) 8388608, degreeTerms% "10752 1;1075\
    4 -1;28194 -1;28846 -1;29421 -1;30150 -1;32778 -1;33020 -1;33979 -1;34291 -1;37131 -1;3744\
    3 -1;37649 -1;37755 -1;39349 -1;39701 -1;40099 -1;40269 -1;40914 -1;41074 -1;41267 -1;4140\
    7 -1;41278 -1;41414 -1;41978 -1;42035 -1;42227 -1;42287 -1;42564 -1;42684 -1;42576 -1;4269\
    6 -1;42789 -1;42836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10754 B12672.80;28194 B12672.141;28846 B12672.89;29421 B12672.117;30150 B12672.90;32778 B12672\
    .131;33020 B12672.91;33979 B12672.118;34291 B12672.92;37131 B12672.138;37443 B12672.93;37649 B\
    12672.119;37755 B12672.94;39349 B12672.132;39701 B12672.95;40099 B12672.120;40269 B12672.96;40\
    914 B12672.142;41074 B12672.105;41267 B12672.125;41407 B12672.106;41278 B12672.135;41414 B1267\
    2.107;41978 B12672.126;42035 B12672.108;42227 B12672.140;42287 B12672.109;42564 B12672.127;426\
    84 B12672.110;42576 B12672.136;42696 B12672.111;42789 B12672.128;42836 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10752 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-79447) 8388608, degreeTerms% "10752 1;1075\
    3 -1;28202 -1;28854 -1;32787 -1;33028 -1;29464 -1;30159 -1;33984 -1;34302 -1;37151 -1;3745\
    2 -1;39360 -1;39713 -1;37655 -1;37764 -1;40111 -1;40279 -1;40914 -1;41074 -1;41267 -1;4140\
    7 -1;41278 -1;41414 -1;41978 -1;42035 -1;42227 -1;42287 -1;42564 -1;42684 -1;42576 -1;4269\
    6 -1;42789 -1;42836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10753 B12672.80;28202 B12672.143;28854 B12672.97;32787 B12672.121;33028 B12672.98;29464 B12672\
    .133;30159 B12672.99;33984 B12672.122;34302 B12672.100;37151 B12672.139;37452 B12672.101;3936\
    0 B12672.123;39713 B12672.102;37655 B12672.134;37764 B12672.103;40111 B12672.124;40279 B12672.\
    104;40914 B12672.142;41074 B12672.105;41267 B12672.125;41407 B12672.106;41278 B12672.135;4141\
    4 B12672.107;41978 B12672.126;42035 B12672.108;42227 B12672.140;42287 B12672.109;42564 B12672.\
    127;42684 B12672.110;42576 B12672.136;42696 B12672.111;42789 B12672.128;42836 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10759 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1108401) 67108864, degreeTerms% "10759 1;10\
    765 -1;18797 -1;20603 -1;20612 -1;21356 -1;27378 -1;29575 -1;29587 -1;31995 -1;28847 -1;30\
    151 -1;33021 -1;34292 -1;37444 -1;37756 -1;39702 -1;40270 -1;28868 -1;33031 -1;30163 -1;34\
    305 -1;37454 -1;39715 -1;37766 -1;40281 -1;41076 -1;41408 -1;41417 -1;42036 -1;42291 -1;42\
    689 -1;42702 -1;42842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10765 B12672.80;18797 B12672.81;20603 B12672.82;20612 B12672.83;21356 B12672.84;27378 B12672.8\
    5;29575 B12672.86;29587 B12672.87;31995 B12672.88;28847 B12672.89;30151 B12672.90;33021 B12672\
    .91;34292 B12672.92;37444 B12672.93;37756 B12672.94;39702 B12672.95;40270 B12672.96;28868 B126\
    72.97;33031 B12672.98;30163 B12672.99;34305 B12672.100;37454 B12672.101;39715 B12672.102;3776\
    6 B12672.103;40281 B12672.104;41076 B12672.105;41408 B12672.106;41417 B12672.107;42036 B12672.\
    108;42291 B12672.109;42689 B12672.110;42702 B12672.111;42842 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10759 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1241185) 33554432, degreeTerms% "10759 1;10\
    764 -1;19661 -1;20603 -1;21259 -1;21356 -1;29041 -1;29575 -1;31852 -1;31995 -1;29414 -1;30\
    151 -1;33976 -1;34292 -1;37647 -1;37756 -1;40100 -1;40270 -1;32790 -1;33031 -1;33987 -1;34\
    305 -1;39362 -1;39715 -1;40113 -1;40281 -1;41269 -1;41408 -1;41980 -1;42036 -1;42569 -1;42\
    689 -1;42795 -1;42842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10764 B12672.80;19661 B12672.113;20603 B12672.82;21259 B12672.149;21356 B12672.84;29041 B12672\
    .150;29575 B12672.86;31852 B12672.116;31995 B12672.88;29414 B12672.117;30151 B12672.90;33976 B\
    12672.151;34292 B12672.92;37647 B12672.152;37756 B12672.94;40100 B12672.120;40270 B12672.96;32\
    790 B12672.121;33031 B12672.98;33987 B12672.122;34305 B12672.100;39362 B12672.123;39715 B12672\
    .102;40113 B12672.124;40281 B12672.104;41269 B12672.125;41408 B12672.106;41980 B12672.126;4203\
    6 B12672.108;42569 B12672.127;42689 B12672.110;42795 B12672.128;42842 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10759 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-290485) 16777216, degreeTerms% "10759 1;10763 -\
    1;19675 -1;20612 -1;21259 -1;21356 -1;29050 -1;29587 -1;31852 -1;31995 -1;32779 -1;33021 -1;33\
    976 -1;34292 -1;39350 -1;39702 -1;40100 -1;40270 -1;29430 -1;30163 -1;33987 -1;34305 -1;37657 \
    -1;37766 -1;40113 -1;40281 -1;41281 -1;41417 -1;41980 -1;42036 -1;42582 -1;42702 -1;42795 -1;4\
    2842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10763 B12672.80;19675 B12672.129;20612 B12672.83;21259 B12672.149;21356 B12672.84;29050 B12672\
    .130;29587 B12672.87;31852 B12672.116;31995 B12672.88;32779 B12672.131;33021 B12672.91;33976 B\
    12672.151;34292 B12672.92;39350 B12672.132;39702 B12672.95;40100 B12672.120;40270 B12672.96;29\
    430 B12672.133;30163 B12672.99;33987 B12672.122;34305 B12672.100;37657 B12672.134;37766 B12672\
    .103;40113 B12672.124;40281 B12672.104;41281 B12672.135;41417 B12672.107;41980 B12672.126;4203\
    6 B12672.108;42582 B12672.136;42702 B12672.111;42795 B12672.128;42842 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10759 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-727051) 33554432, degreeTerms% "10759 1;10\
    762 -1;26485 -1;27378 -1;29041 -1;29575 -1;29050 -1;29587 -1;31852 -1;31995 -1;37133 -1;37\
    444 -1;37647 -1;37756 -1;39350 -1;39702 -1;40100 -1;40270 -1;37163 -1;37454 -1;39362 -1;39\
    715 -1;37657 -1;37766 -1;40113 -1;40281 -1;42231 -1;42291 -1;42569 -1;42689 -1;42582 -1;42\
    702 -1;42795 -1;42842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10762 B12672.80;26485 B12672.137;27378 B12672.85;29041 B12672.150;29575 B12672.86;29050 B12672\
    .130;29587 B12672.87;31852 B12672.116;31995 B12672.88;37133 B12672.138;37444 B12672.93;37647 B\
    12672.152;37756 B12672.94;39350 B12672.132;39702 B12672.95;40100 B12672.120;40270 B12672.96;37\
    163 B12672.139;37454 B12672.101;39362 B12672.123;39715 B12672.102;37657 B12672.134;37766 B1267\
    2.103;40113 B12672.124;40281 B12672.104;42231 B12672.140;42291 B12672.109;42569 B12672.127;426\
    89 B12672.110;42582 B12672.136;42702 B12672.111;42795 B12672.128;42842 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10759 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-419765) 16777216, degreeTerms% "10759 1;10\
    761 -1;28195 -1;28847 -1;29414 -1;30151 -1;32779 -1;33021 -1;33976 -1;34292 -1;37133 -1;37\
    444 -1;37647 -1;37756 -1;39350 -1;39702 -1;40100 -1;40270 -1;40916 -1;41076 -1;41269 -1;41\
    408 -1;41281 -1;41417 -1;41980 -1;42036 -1;42231 -1;42291 -1;42569 -1;42689 -1;42582 -1;42\
    702 -1;42795 -1;42842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10761 B12672.80;28195 B12672.141;28847 B12672.89;29414 B12672.117;30151 B12672.90;32779 B12672\
    .131;33021 B12672.91;33976 B12672.151;34292 B12672.92;37133 B12672.138;37444 B12672.93;37647 B\
    12672.152;37756 B12672.94;39350 B12672.132;39702 B12672.95;40100 B12672.120;40270 B12672.96;40\
    916 B12672.142;41076 B12672.105;41269 B12672.125;41408 B12672.106;41281 B12672.135;41417 B1267\
    2.107;41980 B12672.126;42036 B12672.108;42231 B12672.140;42291 B12672.109;42569 B12672.127;426\
    89 B12672.110;42582 B12672.136;42702 B12672.111;42795 B12672.128;42842 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10759 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1365577) 67108864, degreeTerms% "10759 1;1\
    0760 -1;28214 -1;28868 -1;32790 -1;33031 -1;29430 -1;30163 -1;33987 -1;34305 -1;37163 -1;3\
    7454 -1;39362 -1;39715 -1;37657 -1;37766 -1;40113 -1;40281 -1;40916 -1;41076 -1;41269 -1;4\
    1408 -1;41281 -1;41417 -1;41980 -1;42036 -1;42231 -1;42291 -1;42569 -1;42689 -1;42582 -1;4\
    2702 -1;42795 -1;42842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10760 B12672.80;28214 B12672.143;28868 B12672.97;32790 B12672.121;33031 B12672.98;29430 B12672\
    .133;30163 B12672.99;33987 B12672.122;34305 B12672.100;37163 B12672.139;37454 B12672.101;3936\
    2 B12672.123;39715 B12672.102;37657 B12672.134;37766 B12672.103;40113 B12672.124;40281 B12672.\
    104;40916 B12672.142;41076 B12672.105;41269 B12672.125;41408 B12672.106;41281 B12672.135;4141\
    7 B12672.107;41980 B12672.126;42036 B12672.108;42231 B12672.140;42291 B12672.109;42569 B12672.\
    127;42689 B12672.110;42582 B12672.136;42702 B12672.111;42795 B12672.128;42842 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10766 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-479037) 33554432, degreeTerms% "10766 1;10\
    772 -1;18798 -1;20604 -1;20615 -1;21357 -1;27378 -1;29576 -1;29591 -1;31996 -1;28848 -1;30\
    153 -1;33022 -1;34294 -1;37444 -1;37757 -1;39703 -1;40271 -1;28873 -1;33035 -1;30168 -1;34\
    311 -1;37457 -1;39719 -1;37770 -1;40286 -1;41078 -1;41409 -1;41422 -1;42037 -1;42292 -1;42\
    690 -1;42705 -1;42843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10772 B12672.80;18798 B12672.81;20604 B12672.82;20615 B12672.83;21357 B12672.84;27378 B12672.1\
    45;29576 B12672.86;29591 B12672.87;31996 B12672.88;28848 B12672.89;30153 B12672.90;33022 B1267\
    2.91;34294 B12672.92;37444 B12672.146;37757 B12672.94;39703 B12672.95;40271 B12672.96;28873 B1\
    2672.97;33035 B12672.98;30168 B12672.99;34311 B12672.100;37457 B12672.101;39719 B12672.102;377\
    70 B12672.103;40286 B12672.104;41078 B12672.105;41409 B12672.147;41422 B12672.107;42037 B12672\
    .148;42292 B12672.109;42690 B12672.110;42705 B12672.111;42843 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10766 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-756057) 67108864, degreeTerms% "10766 1;10\
    771 -1;19662 -1;20604 -1;21260 -1;21357 -1;29040 -1;29576 -1;31853 -1;31996 -1;29415 -1;30\
    153 -1;33978 -1;34294 -1;37646 -1;37757 -1;40102 -1;40271 -1;32795 -1;33035 -1;33993 -1;34\
    311 -1;39366 -1;39719 -1;40118 -1;40286 -1;41272 -1;41409 -1;41983 -1;42037 -1;42570 -1;42\
    690 -1;42796 -1;42843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10771 B12672.80;19662 B12672.113;20604 B12672.82;21260 B12672.149;21357 B12672.84;29040 B12672\
    .150;29576 B12672.86;31853 B12672.116;31996 B12672.88;29415 B12672.117;30153 B12672.90;33978 B\
    12672.151;34294 B12672.92;37646 B12672.152;37757 B12672.94;40102 B12672.120;40271 B12672.96;32\
    795 B12672.121;33035 B12672.98;33993 B12672.122;34311 B12672.100;39366 B12672.123;39719 B12672\
    .102;40118 B12672.124;40286 B12672.104;41272 B12672.125;41409 B12672.147;41983 B12672.126;4203\
    7 B12672.148;42570 B12672.127;42690 B12672.110;42796 B12672.128;42843 B12672.112"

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
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10766 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-111085) 8388608, degreeTerms% "10766 1;10770 -\
    1;19709 -1;20615 -1;21260 -1;21357 -1;29054 -1;29591 -1;31853 -1;31996 -1;32780 -1;33022 -1;33\
    978 -1;34294 -1;39351 -1;39703 -1;40102 -1;40271 -1;29475 -1;30168 -1;33993 -1;34311 -1;37661 \
    -1;37770 -1;40118 -1;40286 -1;41286 -1;41422 -1;41983 -1;42037 -1;42585 -1;42705 -1;42796 -1;4\
    2843 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10770 B12672.80;19709 B12672.129;20615 B12672.83;21260 B12672.149;21357 B12672.84;29054 B12672\
    .130;29591 B12672.87;31853 B12672.116;31996 B12672.88;32780 B12672.131;33022 B12672.91;33978 B\
    12672.151;34294 B12672.92;39351 B12672.132;39703 B12672.95;40102 B12672.120;40271 B12672.96;29\
    475 B12672.133;30168 B12672.99;33993 B12672.122;34311 B12672.100;37661 B12672.134;37770 B12672\
    .103;40118 B12672.124;40286 B12672.104;41286 B12672.135;41422 B12672.107;41983 B12672.126;4203\
    7 B12672.148;42585 B12672.136;42705 B12672.111;42796 B12672.128;42843 B12672.112"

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

end EN.Certificate.ReplayDegreeRows.Rows12784
end
end
end
