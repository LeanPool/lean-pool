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
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows16704
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P075

public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P055

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0260 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16640


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-474865) 33554432, degreeTerms% "14431 1;14433 -\
    1;30856 -1;32003 -1;32023 -1;34657 -1;39811 -1;40280 -1;40317 -1;40873 -1;39816 -1;40292 -1;40\
    324 -1;40883 -1;44580 -1;44728 -1;44749 -1;44783 -1;44502 -1;46053 -1;46077 -1;46173 -1;46867 \
    -1;46986 -1;47017 -1;47125 -1;46873 -1;46998 -1;47025 -1;47137 -1;47171 -1;47205 -1;47217 -1;4\
    7237 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14433 B16512.228;30856 B16512.229;32003 B16512.235;32023 B16512.225;34657 B16512.171;39811 B16\
    512.201;40280 B16512.172;40317 B16512.202;40873 B16512.173;39816 B16512.230;40292 B16512.178;4\
    0324 B16512.227;40883 B16512.179;44580 B16512.205;44728 B16512.180;44749 B16512.206;44783 B165\
    12.181;44502 B16512.218;46053 B16512.236;46077 B16512.219;46173 B16512.187;46867 B16512.209;46\
    986 B16512.188;47017 B16512.210;47125 B16512.189;46873 B16512.222;46998 B16512.194;47025 B1651\
    2.223;47137 B16512.195;47171 B16512.213;47205 B16512.196;47217 B16512.214;47237 B16512.197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14431 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-311619) 67108864, degreeTerms% "14431 1;14432 -\
    1;43662 -1;44108 -1;44137 -1;45090 -1;44476 -1;46041 -1;46072 -1;46163 -1;44502 -2;46053 -2;46\
    077 -2;46173 -2;46867 -2;46986 -2;47017 -2;47125 -2;46873 -1;46998 -1;47025 -1;47137 -1;47171 \
    -1;47205 -1;47217 -1;47237 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14432 B16512.215;43662 B16512.216;44108 B16512.182;44137 B16512.217;45090 B16512.183;44476 B16\
    512.207;46041 B16512.234;46072 B16512.208;46163 B16512.185;44502 B16512.218;46053 B16512.236;4\
    6077 B16512.219;46173 B16512.187;46867 B16512.209;46986 B16512.188;47017 B16512.210;47125 B165\
    12.189;44502 B16512.220;46053 B16512.238;46077 B16512.221;46173 B16512.191;46867 B16512.211;46\
    986 B16512.192;47017 B16512.212;47125 B16512.193;46873 B16512.222;46998 B16512.194;47025 B1651\
    2.223;47137 B16512.195;47171 B16512.213;47205 B16512.196;47217 B16512.214;47237 B16512.197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14437 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-47623) 2097152, degreeTerms% "14437 1;1444\
    1 -1;23459 -1;24120 -1;31995 -1;34647 -1;32005 -2;34658 -2;40281 -2;40874 -2;40294 -1;4088\
    4 -1;44729 -1;44784 -1;44126 -1;45099 -1;46045 -1;46164 -1;46065 -2;46174 -2;46987 -2;4712\
    6 -2;47000 -1;47138 -1;47206 -1;47238 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14441 B16512.165;23459 B16512.166;24120 B16512.167;31995 B16512.233;34647 B16512.169;32005 B16\
    512.170;34658 B16512.171;40281 B16512.172;40874 B16512.173;32005 B16512.174;34658 B16512.175;4\
    0281 B16512.176;40874 B16512.177;40294 B16512.178;40884 B16512.179;44729 B16512.180;44784 B165\
    12.181;44126 B16512.182;45099 B16512.183;46045 B16512.234;46164 B16512.185;46065 B16512.186;46\
    174 B16512.187;46987 B16512.188;47126 B16512.189;46065 B16512.190;46174 B16512.191;46987 B1651\
    2.192;47126 B16512.193;47000 B16512.194;47138 B16512.195;47206 B16512.196;47238 B16512.197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-47623) 2097152, degreeTerms% "14437 1;1444\
    1 -1;23459 -1;24120 -1;31995 -1;34647 -1;32005 -2;34658 -2;40281 -2;40874 -2;40294 -1;4088\
    4 -1;44729 -1;44784 -1;44126 -1;45099 -1;46045 -1;46164 -1;46065 -2;46174 -2;46987 -2;4712\
    6 -2;47000 -1;47138 -1;47206 -1;47238 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14437 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-960875) 33554432, degreeTerms% "14437 1;14440 -\
    1;30828 -1;31995 -2;34647 -1;39809 -2;40281 -4;40874 -2;44581 -1;44729 -2;44784 -1;44473 -1;46\
    045 -2;46164 -1;46865 -2;46987 -4;47126 -2;47172 -1;47206 -2;47238 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14440 B16512.215;30828 B16512.199;31995 B16512.233;31995 B16512.239;34647 B16512.169;39809 B16\
    512.240;40281 B16512.172;40281 B16512.202;40874 B16512.173;39809 B16512.241;40281 B16512.176;4\
    0281 B16512.204;40874 B16512.177;44581 B16512.205;44729 B16512.180;44729 B16512.206;44784 B165\
    12.181;44473 B16512.207;46045 B16512.234;46045 B16512.242;46164 B16512.185;46865 B16512.243;46\
    987 B16512.188;46987 B16512.210;47126 B16512.189;46865 B16512.244;46987 B16512.192;46987 B1651\
    2.212;47126 B16512.193;47172 B16512.213;47206 B16512.196;47206 B16512.214;47238 B16512.197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14437 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-131693) 8388608, degreeTerms% "14437 1;1443\
    9 -1;30857 -1;32005 -2;34658 -1;39809 -1;40281 -2;40874 -1;39817 -1;40294 -2;40884 -1;4458\
    1 -1;44729 -2;44784 -1;44514 -1;46065 -2;46174 -1;46865 -1;46987 -2;47126 -1;46874 -1;4700\
    0 -2;47138 -1;47172 -1;47206 -2;47238 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14439 B16512.228;30857 B16512.229;32005 B16512.170;32005 B16512.225;34658 B16512.171;39809 B16\
    512.240;40281 B16512.172;40281 B16512.202;40874 B16512.173;39817 B16512.230;40294 B16512.178;4\
    0294 B16512.227;40884 B16512.179;44581 B16512.205;44729 B16512.180;44729 B16512.206;44784 B165\
    12.181;44514 B16512.218;46065 B16512.186;46065 B16512.219;46174 B16512.187;46865 B16512.243;46\
    987 B16512.188;46987 B16512.210;47126 B16512.189;46874 B16512.222;47000 B16512.194;47000 B1651\
    2.223;47138 B16512.195;47172 B16512.213;47206 B16512.196;47206 B16512.214;47238 B16512.197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-131693) 8388608, degreeTerms% "14437 1;1443\
    9 -1;30857 -1;32005 -2;34658 -1;39809 -1;40281 -2;40874 -1;39817 -1;40294 -2;40884 -1;4458\
    1 -1;44729 -2;44784 -1;44514 -1;46065 -2;46174 -1;46865 -1;46987 -2;47126 -1;46874 -1;4700\
    0 -2;47138 -1;47172 -1;47206 -2;47238 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14437 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3024507) 67108864, degreeTerms% "14437 1;14438 \
    -1;43674 -1;44126 -2;45099 -1;44473 -1;46045 -2;46164 -1;44514 -2;46065 -4;46174 -2;46865 -2;4\
    6987 -4;47126 -2;46874 -1;47000 -2;47138 -1;47172 -1;47206 -2;47238 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14438 B16512.215;43674 B16512.216;44126 B16512.182;44126 B16512.217;45099 B16512.183;44473 B16\
    512.207;46045 B16512.234;46045 B16512.242;46164 B16512.185;44514 B16512.218;46065 B16512.186;4\
    6065 B16512.219;46174 B16512.187;46865 B16512.243;46987 B16512.188;46987 B16512.210;47126 B165\
    12.189;44514 B16512.220;46065 B16512.190;46065 B16512.221;46174 B16512.191;46865 B16512.244;46\
    987 B16512.192;46987 B16512.212;47126 B16512.193;46874 B16512.222;47000 B16512.194;47000 B1651\
    2.223;47138 B16512.195;47172 B16512.213;47206 B16512.196;47206 B16512.214;47238 B16512.197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14442 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-311521) 33554432, degreeTerms% "14442 1;14446 -\
    1;23460 -1;24121 -1;31998 -1;34648 -2;32004 -1;40282 -1;40875 -1;32006 -1;34659 -1;40283 -1;40\
    876 -2;40293 -1;44730 -1;44785 -1;44127 -1;45100 -1;46050 -1;46165 -2;46064 -1;46988 -1;47127 \
    -1;46066 -1;46175 -1;46989 -1;47128 -2;46999 -1;47207 -1;47239 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14446 B16512.245;23460 B16512.166;24121 B16512.167;31998 B16512.233;34648 B16512.169;32004 B16\
    512.170;34648 B16512.246;40282 B16512.172;40875 B16512.173;32006 B16512.174;34659 B16512.175;4\
    0283 B16512.176;40876 B16512.177;40293 B16512.178;40876 B16512.247;44730 B16512.180;44785 B165\
    12.181;44127 B16512.182;45100 B16512.183;46050 B16512.234;46165 B16512.185;46064 B16512.186;46\
    165 B16512.248;46988 B16512.188;47127 B16512.189;46066 B16512.190;46175 B16512.191;46989 B1651\
    2.192;47128 B16512.193;46999 B16512.194;47128 B16512.249;47207 B16512.196;47239 B16512.197"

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

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14442 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-311521) 33554432, degreeTerms% "14442 1;14446 -\
    1;23460 -1;24121 -1;32004 -1;34648 -2;31998 -1;40282 -1;40875 -1;32006 -1;34659 -1;40293 -1;40\
    876 -2;40283 -1;44730 -1;44785 -1;44127 -1;45100 -1;46064 -1;46165 -2;46050 -1;46988 -1;47127 \
    -1;46066 -1;46175 -1;46999 -1;47128 -2;46989 -1;47207 -1;47239 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14446 B16512.245;23460 B16512.166;24121 B16512.167;31998 B16512.233;34648 B16512.169;32004 B16\
    512.170;34648 B16512.246;40282 B16512.172;40875 B16512.173;32006 B16512.174;34659 B16512.175;4\
    0283 B16512.176;40876 B16512.177;40293 B16512.178;40876 B16512.247;44730 B16512.180;44785 B165\
    12.181;44127 B16512.182;45100 B16512.183;46050 B16512.234;46165 B16512.185;46064 B16512.186;46\
    165 B16512.248;46988 B16512.188;47127 B16512.189;46066 B16512.190;46175 B16512.191;46989 B1651\
    2.192;47128 B16512.193;46999 B16512.194;47128 B16512.249;47207 B16512.196;47239 B16512.197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14442 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-617027) 33554432, degreeTerms% "14442 1;14445 \
    -1;30834 -1;31998 -1;32004 -1;34648 -1;39812 -1;40282 -2;40875 -1;39813 -1;40283 -1;40293 -1;4\
    0876 -1;44582 -1;44730 -2;44785 -1;44481 -1;46050 -1;46064 -1;46165 -1;46868 -1;46988 -2;4712\
    7 -1;46869 -1;46989 -1;46999 -1;47128 -1;47173 -1;47207 -2;47239 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14445 B16512.245;30834 B16512.199;31998 B16512.233;32004 B16512.200;34648 B16512.169;39812 B16\
    512.201;40282 B16512.172;40282 B16512.250;40875 B16512.173;39813 B16512.203;40283 B16512.176;4\
    0293 B16512.204;40876 B16512.177;44582 B16512.205;44730 B16512.180;44730 B16512.251;44785 B165\
    12.181;44481 B16512.207;46050 B16512.234;46064 B16512.208;46165 B16512.185;46868 B16512.209;46\
    988 B16512.188;46988 B16512.252;47127 B16512.189;46869 B16512.211;46989 B16512.192;46999 B1651\
    2.212;47128 B16512.193;47173 B16512.213;47207 B16512.196;47207 B16512.253;47239 B16512.197"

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

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14442 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-617027) 33554432, degreeTerms% "14442 1;14445 \
    -1;30834 -1;32004 -1;31998 -1;34648 -1;39812 -1;40282 -2;40875 -1;39813 -1;40293 -1;40283 -1;4\
    0876 -1;44582 -1;44730 -2;44785 -1;44481 -1;46064 -1;46050 -1;46165 -1;46868 -1;46988 -2;4712\
    7 -1;46869 -1;46999 -1;46989 -1;47128 -1;47173 -1;47207 -2;47239 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14445 B16512.245;30834 B16512.199;31998 B16512.233;32004 B16512.200;34648 B16512.169;39812 B16\
    512.201;40282 B16512.172;40282 B16512.250;40875 B16512.173;39813 B16512.203;40283 B16512.176;4\
    0293 B16512.204;40876 B16512.177;44582 B16512.205;44730 B16512.180;44730 B16512.251;44785 B165\
    12.181;44481 B16512.207;46050 B16512.234;46064 B16512.208;46165 B16512.185;46868 B16512.209;46\
    988 B16512.188;46988 B16512.252;47127 B16512.189;46869 B16512.211;46989 B16512.192;46999 B1651\
    2.212;47128 B16512.193;47173 B16512.213;47207 B16512.196;47207 B16512.253;47239 B16512.197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14442 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-415381) 67108864, degreeTerms% "14442 1;14444 \
    -1;30858 -1;32006 -2;34659 -1;39813 -2;40283 -2;40293 -2;40876 -2;44582 -1;44730 -2;44785 -1;4\
    4515 -1;46066 -2;46175 -1;46869 -2;46989 -2;46999 -2;47128 -2;47173 -1;47207 -2;47239 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14444 B16512.215;30858 B16512.232;32006 B16512.174;32006 B16512.254;34659 B16512.175;39813 B16\
    512.203;40283 B16512.176;40293 B16512.204;40876 B16512.177;39813 B16512.255;40293 B16512.178;4\
    0283 B16512.227;40876 B16512.247;44582 B16512.205;44730 B16512.180;44730 B16512.251;44785 B165\
    12.181;44515 B16512.220;46066 B16512.190;46066 B16512.256;46175 B16512.191;46869 B16512.211;46\
    989 B16512.192;46999 B16512.212;47128 B16512.193;46869 B16512.257;46999 B16512.194;46989 B1651\
    2.223;47128 B16512.249;47173 B16512.213;47207 B16512.196;47207 B16512.253;47239 B16512.197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14442 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-705767) 33554432, degreeTerms% "14442 1;14443 \
    -1;43675 -1;44127 -2;45100 -1;44481 -2;46050 -2;46064 -2;46165 -2;46868 -1;46988 -2;47127 -1;4\
    4515 -1;46066 -2;46175 -1;46869 -2;46989 -2;46999 -2;47128 -2;47173 -1;47207 -2;47239 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14443 B16512.215;43675 B16512.216;44127 B16512.182;44127 B16512.258;45100 B16512.183;44481 B16\
    512.207;46050 B16512.234;46064 B16512.208;46165 B16512.185;44481 B16512.259;46064 B16512.186;4\
    6050 B16512.260;46165 B16512.248;46868 B16512.209;46988 B16512.188;46988 B16512.252;47127 B165\
    12.189;44515 B16512.220;46066 B16512.190;46066 B16512.256;46175 B16512.191;46869 B16512.211;46\
    989 B16512.192;46999 B16512.212;47128 B16512.193;46869 B16512.257;46999 B16512.194;46989 B1651\
    2.223;47128 B16512.249;47173 B16512.213;47207 B16512.196;47207 B16512.253;47239 B16512.197"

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
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14447 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-615231) 33554432, degreeTerms% "14447 1;14452 \
    -1;23461 -1;24122 -1;31999 -1;34650 -1;32007 -2;34661 -2;40284 -2;40877 -2;40295 -1;40886 -1;4\
    4731 -1;44786 -1;44124 -1;45093 -1;46048 -1;46166 -1;46067 -2;46176 -2;46990 -2;47129 -2;4700\
    1 -1;47139 -1;47208 -1;47240 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14452 B16512.215;23461 B16512.166;24122 B16512.167;31999 B16512.233;34650 B16512.169;32007 B16\
    512.170;34661 B16512.171;40284 B16512.172;40877 B16512.173;32007 B16512.174;34661 B16512.175;4\
    0284 B16512.176;40877 B16512.177;40295 B16512.178;40886 B16512.179;44731 B16512.180;44786 B165\
    12.181;44124 B16512.182;45093 B16512.261;46048 B16512.234;46166 B16512.185;46067 B16512.186;46\
    176 B16512.187;46990 B16512.188;47129 B16512.189;46067 B16512.190;46176 B16512.191;46990 B1651\
    2.192;47129 B16512.193;47001 B16512.194;47139 B16512.195;47208 B16512.196;47240 B16512.197"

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
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14447 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-931723) 67108864, degreeTerms% "14447 1;14451 \
    -1;23466 -1;24122 -1;32011 -1;34650 -1;32014 -2;34661 -2;40308 -2;40877 -2;40309 -1;40886 -1;4\
    4743 -1;44786 -1;44112 -1;45093 -1;46055 -1;46166 -1;46060 -2;46176 -2;47007 -2;47129 -2;4700\
    8 -1;47139 -1;47212 -1;47240 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14451 B16512.215;23466 B16512.224;24122 B16512.167;32011 B16512.239;34650 B16512.169;32014 B16\
    512.262;34661 B16512.171;40308 B16512.202;40877 B16512.173;32014 B16512.263;34661 B16512.175;4\
    0308 B16512.204;40877 B16512.177;40309 B16512.227;40886 B16512.179;44743 B16512.206;44786 B165\
    12.181;44112 B16512.217;45093 B16512.261;46055 B16512.242;46166 B16512.185;46060 B16512.260;46\
    176 B16512.187;47007 B16512.210;47129 B16512.189;46060 B16512.264;46176 B16512.191;47007 B1651\
    2.212;47129 B16512.193;47008 B16512.223;47139 B16512.195;47212 B16512.214;47240 B16512.197"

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

end EN.Certificate.ReplayDegreeRows.Rows16640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16656


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14447 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-337117) 67108864, degreeTerms% "14447 1;14450 -\
    1;30835 -1;31999 -1;32011 -1;34650 -1;39814 -2;40284 -2;40308 -2;40877 -2;44583 -1;44731 -1;44\
    743 -1;44786 -1;44477 -1;46048 -1;46055 -1;46166 -1;46870 -2;46990 -2;47007 -2;47129 -2;47174 \
    -1;47208 -1;47212 -1;47240 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14450 B16512.215;30835 B16512.199;31999 B16512.233;32011 B16512.239;34650 B16512.169;39814 B16\
    512.201;40284 B16512.172;40308 B16512.202;40877 B16512.173;39814 B16512.203;40284 B16512.176;4\
    0308 B16512.204;40877 B16512.177;44583 B16512.205;44731 B16512.180;44743 B16512.206;44786 B165\
    12.181;44477 B16512.207;46048 B16512.234;46055 B16512.242;46166 B16512.185;46870 B16512.209;46\
    990 B16512.188;47007 B16512.210;47129 B16512.189;46870 B16512.211;46990 B16512.192;47007 B1651\
    2.212;47129 B16512.193;47174 B16512.213;47208 B16512.196;47212 B16512.214;47240 B16512.197"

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
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14447 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1086679) 67108864, degreeTerms% "14447 1;14\
    449 -1;30859 -1;32007 -1;32014 -1;34661 -1;39814 -1;40284 -1;40308 -1;40877 -1;39818 -1;40\
    295 -1;40309 -1;40886 -1;44583 -1;44731 -1;44743 -1;44786 -1;44503 -1;46067 -1;46060 -1;46\
    176 -1;46870 -1;46990 -1;47007 -1;47129 -1;46875 -1;47001 -1;47008 -1;47139 -1;47174 -1;47\
    208 -1;47212 -1;47240 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14449 B16512.228;30859 B16512.229;32007 B16512.170;32014 B16512.262;34661 B16512.171;39814 B16\
    512.201;40284 B16512.172;40308 B16512.202;40877 B16512.173;39818 B16512.230;40295 B16512.178;4\
    0309 B16512.227;40886 B16512.179;44583 B16512.205;44731 B16512.180;44743 B16512.206;44786 B165\
    12.181;44503 B16512.259;46067 B16512.186;46060 B16512.260;46176 B16512.187;46870 B16512.209;46\
    990 B16512.188;47007 B16512.210;47129 B16512.189;46875 B16512.222;47001 B16512.194;47008 B1651\
    2.223;47139 B16512.195;47174 B16512.213;47208 B16512.196;47212 B16512.214;47240 B16512.197"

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
noncomputable def row2 : WeightedRow := ⟨mkRat (-1086679) 67108864, degreeTerms% "14447 1;14\
    449 -1;30859 -1;32007 -1;32014 -1;34661 -1;39814 -1;40284 -1;40308 -1;40877 -1;39818 -1;40\
    295 -1;40309 -1;40886 -1;44583 -1;44731 -1;44743 -1;44786 -1;44503 -1;46067 -1;46060 -1;46\
    176 -1;46870 -1;46990 -1;47007 -1;47129 -1;46875 -1;47001 -1;47008 -1;47139 -1;47174 -1;47\
    208 -1;47212 -1;47240 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14447 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-396313) 33554432, degreeTerms% "14447 1;14448 -\
    1;43663 -1;44124 -1;44112 -1;45093 -1;44477 -1;46048 -1;46055 -1;46166 -1;44503 -2;46067 -2;46\
    060 -2;46176 -2;46870 -2;46990 -2;47007 -2;47129 -2;46875 -1;47001 -1;47008 -1;47139 -1;47174 \
    -1;47208 -1;47212 -1;47240 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14448 B16512.215;43663 B16512.265;44124 B16512.182;44112 B16512.217;45093 B16512.261;44477 B16\
    512.207;46048 B16512.234;46055 B16512.242;46166 B16512.185;44503 B16512.259;46067 B16512.186;4\
    6060 B16512.260;46176 B16512.187;46870 B16512.209;46990 B16512.188;47007 B16512.210;47129 B165\
    12.189;44503 B16512.266;46067 B16512.190;46060 B16512.264;46176 B16512.191;46870 B16512.211;46\
    990 B16512.192;47007 B16512.212;47129 B16512.193;46875 B16512.222;47001 B16512.194;47008 B1651\
    2.223;47139 B16512.195;47174 B16512.213;47208 B16512.196;47212 B16512.214;47240 B16512.197"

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
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14453 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-468789) 16777216, degreeTerms% "14453 1;14459 -\
    1;23462 -1;24123 -1;31996 -1;34651 -1;32005 -1;34662 -1;40285 -1;40878 -1;32008 -1;34665 -1;40\
    286 -1;40879 -1;40297 -1;40888 -1;44732 -1;44787 -1;44128 -1;45102 -1;46046 -1;46169 -1;46065 \
    -1;46179 -1;46994 -1;47133 -1;46069 -1;46181 -1;46995 -1;47134 -1;47005 -1;47143 -1;47209 -1;4\
    7241 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14459 B16512.215;23462 B16512.166;24123 B16512.167;31996 B16512.233;34651 B16512.169;32005 B16\
    512.235;34662 B16512.171;40285 B16512.172;40878 B16512.173;32008 B16512.174;34665 B16512.175;4\
    0286 B16512.176;40879 B16512.177;40297 B16512.178;40888 B16512.179;44732 B16512.180;44787 B165\
    12.181;44128 B16512.182;45102 B16512.183;46046 B16512.234;46169 B16512.185;46065 B16512.236;46\
    179 B16512.187;46994 B16512.188;47133 B16512.189;46069 B16512.190;46181 B16512.191;46995 B1651\
    2.192;47134 B16512.193;47005 B16512.194;47143 B16512.195;47209 B16512.196;47241 B16512.197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14453 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1598443) 67108864, degreeTerms% "14453 1;14\
    458 -1;23476 -1;24123 -1;32018 -1;34651 -1;32024 -1;34662 -1;40318 -1;40878 -1;32027 -1;34\
    665 -1;40319 -1;40879 -1;40326 -1;40888 -1;44750 -1;44787 -1;44144 -1;45102 -1;46071 -1;46\
    169 -1;46080 -1;46179 -1;47021 -1;47133 -1;46082 -1;46181 -1;47022 -1;47134 -1;47029 -1;47\
    143 -1;47221 -1;47241 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14458 B16512.215;23476 B16512.224;24123 B16512.167;32018 B16512.239;34651 B16512.169;32024 B16\
    512.225;34662 B16512.171;40318 B16512.202;40878 B16512.173;32027 B16512.226;34665 B16512.175;4\
    0319 B16512.204;40879 B16512.177;40326 B16512.227;40888 B16512.179;44750 B16512.206;44787 B165\
    12.181;44144 B16512.217;45102 B16512.183;46071 B16512.242;46169 B16512.185;46080 B16512.219;46\
    179 B16512.187;47021 B16512.210;47133 B16512.189;46082 B16512.221;46181 B16512.191;47022 B1651\
    2.212;47134 B16512.193;47029 B16512.223;47143 B16512.195;47221 B16512.214;47241 B16512.197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14453 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1717305) 67108864, degreeTerms% "14453 1;14\
    457 -1;30829 -1;31996 -1;32018 -1;34651 -1;39802 -1;40285 -1;40318 -1;40878 -1;39810 -1;40\
    286 -1;40319 -1;40879 -1;44584 -1;44732 -1;44750 -1;44787 -1;44474 -1;46046 -1;46071 -1;46\
    169 -1;46857 -1;46994 -1;47021 -1;47133 -1;46866 -1;46995 -1;47022 -1;47134 -1;47178 -1;47\
    209 -1;47221 -1;47241 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14457 B16512.215;30829 B16512.199;31996 B16512.233;32018 B16512.239;34651 B16512.169;39802 B16\
    512.240;40285 B16512.172;40318 B16512.202;40878 B16512.173;39810 B16512.241;40286 B16512.176;4\
    0319 B16512.204;40879 B16512.177;44584 B16512.205;44732 B16512.180;44750 B16512.206;44787 B165\
    12.181;44474 B16512.207;46046 B16512.234;46071 B16512.242;46169 B16512.185;46857 B16512.243;46\
    994 B16512.188;47021 B16512.210;47133 B16512.189;46866 B16512.244;46995 B16512.192;47022 B1651\
    2.212;47134 B16512.193;47178 B16512.213;47209 B16512.196;47221 B16512.214;47241 B16512.197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14453 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2066791) 67108864, degreeTerms% "14453 1;14\
    456 -1;30841 -1;32005 -1;32024 -1;34662 -1;39802 -1;40285 -1;40318 -1;40878 -1;39819 -1;40\
    297 -1;40326 -1;40888 -1;44584 -1;44732 -1;44750 -1;44787 -1;44489 -1;46065 -1;46080 -1;46\
    179 -1;46857 -1;46994 -1;47021 -1;47133 -1;46878 -1;47005 -1;47029 -1;47143 -1;47178 -1;47\
    209 -1;47221 -1;47241 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14456 B16512.215;30841 B16512.229;32005 B16512.235;32024 B16512.225;34662 B16512.171;39802 B16\
    512.240;40285 B16512.172;40318 B16512.202;40878 B16512.173;39819 B16512.230;40297 B16512.178;4\
    0326 B16512.227;40888 B16512.179;44584 B16512.205;44732 B16512.180;44750 B16512.206;44787 B165\
    12.181;44489 B16512.218;46065 B16512.236;46080 B16512.219;46179 B16512.187;46857 B16512.243;46\
    994 B16512.188;47021 B16512.210;47133 B16512.189;46878 B16512.222;47005 B16512.194;47029 B1651\
    2.223;47143 B16512.195;47178 B16512.213;47209 B16512.196;47221 B16512.214;47241 B16512.197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14453 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2252373) 67108864, degreeTerms% "14453 1;14\
    455 -1;30860 -1;32008 -1;32027 -1;34665 -1;39810 -1;40286 -1;40319 -1;40879 -1;39819 -1;40\
    297 -1;40326 -1;40888 -1;44584 -1;44732 -1;44750 -1;44787 -1;44516 -1;46069 -1;46082 -1;46\
    181 -1;46866 -1;46995 -1;47022 -1;47134 -1;46878 -1;47005 -1;47029 -1;47143 -1;47178 -1;47\
    209 -1;47221 -1;47241 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14455 B16512.215;30860 B16512.232;32008 B16512.174;32027 B16512.226;34665 B16512.175;39810 B16\
    512.241;40286 B16512.176;40319 B16512.204;40879 B16512.177;39819 B16512.230;40297 B16512.178;4\
    0326 B16512.227;40888 B16512.179;44584 B16512.205;44732 B16512.180;44750 B16512.206;44787 B165\
    12.181;44516 B16512.220;46069 B16512.190;46082 B16512.221;46181 B16512.191;46866 B16512.244;46\
    995 B16512.192;47022 B16512.212;47134 B16512.193;46878 B16512.222;47005 B16512.194;47029 B1651\
    2.223;47143 B16512.195;47178 B16512.213;47209 B16512.196;47221 B16512.214;47241 B16512.197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14453 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1188245) 33554432, degreeTerms% "14453 1;14\
    454 -1;43676 -1;44128 -1;44144 -1;45102 -1;44474 -1;46046 -1;46071 -1;46169 -1;44489 -1;46\
    065 -1;46080 -1;46179 -1;46857 -1;46994 -1;47021 -1;47133 -1;44516 -1;46069 -1;46082 -1;46\
    181 -1;46866 -1;46995 -1;47022 -1;47134 -1;46878 -1;47005 -1;47029 -1;47143 -1;47178 -1;47\
    209 -1;47221 -1;47241 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14454 B16512.215;43676 B16512.216;44128 B16512.182;44144 B16512.217;45102 B16512.183;44474 B16\
    512.207;46046 B16512.234;46071 B16512.242;46169 B16512.185;44489 B16512.218;46065 B16512.236;4\
    6080 B16512.219;46179 B16512.187;46857 B16512.243;46994 B16512.188;47021 B16512.210;47133 B165\
    12.189;44516 B16512.220;46069 B16512.190;46082 B16512.221;46181 B16512.191;46866 B16512.244;46\
    995 B16512.192;47022 B16512.212;47134 B16512.193;46878 B16512.222;47005 B16512.194;47029 B1651\
    2.223;47143 B16512.195;47178 B16512.213;47209 B16512.196;47221 B16512.214;47241 B16512.197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14460 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-59233) 67108864, degreeTerms% "14460 1;14465 -\
    1;23463 -1;24124 -1;32000 -1;34653 -1;32006 -2;34663 -2;40288 -2;40880 -2;40296 -1;40887 -1;44\
    734 -1;44788 -1;44129 -1;45103 -1;46051 -1;46170 -1;46066 -2;46180 -2;46996 -2;47135 -2;47004 \
    -1;47142 -1;47210 -1;47242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14465 B16512.215;23463 B16512.166;24124 B16512.167;32000 B16512.233;34653 B16512.169;32006 B16\
    512.235;34663 B16512.171;40288 B16512.172;40880 B16512.173;32006 B16512.237;34663 B16512.175;4\
    0288 B16512.176;40880 B16512.177;40296 B16512.178;40887 B16512.179;44734 B16512.180;44788 B165\
    12.181;44129 B16512.182;45103 B16512.183;46051 B16512.234;46170 B16512.185;46066 B16512.236;46\
    180 B16512.187;46996 B16512.188;47135 B16512.189;46066 B16512.238;46180 B16512.191;46996 B1651\
    2.192;47135 B16512.193;47004 B16512.194;47142 B16512.195;47210 B16512.196;47242 B16512.197"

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

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14460 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-18001) 2097152, degreeTerms% "14460 1;1446\
    4 -1;23477 -1;24124 -1;32020 -1;34653 -1;32025 -2;34663 -2;40321 -2;40880 -2;40325 -1;4088\
    7 -1;44752 -1;44788 -1;44145 -1;45103 -1;46074 -1;46170 -1;46081 -2;46180 -2;47023 -2;4713\
    5 -2;47028 -1;47142 -1;47222 -1;47242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14464 B16512.215;23477 B16512.224;24124 B16512.167;32020 B16512.200;34653 B16512.169;32025 B16\
    512.225;34663 B16512.171;40321 B16512.202;40880 B16512.173;32025 B16512.226;34663 B16512.175;4\
    0321 B16512.204;40880 B16512.177;40325 B16512.227;40887 B16512.179;44752 B16512.206;44788 B165\
    12.181;44145 B16512.217;45103 B16512.183;46074 B16512.208;46170 B16512.185;46081 B16512.219;46\
    180 B16512.187;47023 B16512.210;47135 B16512.189;46081 B16512.221;46180 B16512.191;47023 B1651\
    2.212;47135 B16512.193;47028 B16512.223;47142 B16512.195;47222 B16512.214;47242 B16512.197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14460 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-692115) 67108864, degreeTerms% "14460 1;14463 \
    -1;30836 -1;32000 -1;32020 -1;34653 -1;39813 -2;40288 -2;40321 -2;40880 -2;44586 -1;44734 -1;4\
    4752 -1;44788 -1;44482 -1;46051 -1;46074 -1;46170 -1;46869 -2;46996 -2;47023 -2;47135 -2;4717\
    9 -1;47210 -1;47222 -1;47242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14463 B16512.215;30836 B16512.199;32000 B16512.233;32020 B16512.200;34653 B16512.169;39813 B16\
    512.240;40288 B16512.172;40321 B16512.202;40880 B16512.173;39813 B16512.241;40288 B16512.176;4\
    0321 B16512.204;40880 B16512.177;44586 B16512.205;44734 B16512.180;44752 B16512.206;44788 B165\
    12.181;44482 B16512.207;46051 B16512.234;46074 B16512.208;46170 B16512.185;46869 B16512.243;46\
    996 B16512.188;47023 B16512.210;47135 B16512.189;46869 B16512.244;46996 B16512.192;47023 B1651\
    2.212;47135 B16512.193;47179 B16512.213;47210 B16512.196;47222 B16512.214;47242 B16512.197"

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

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14460 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-75325) 16777216, degreeTerms% "14460 1;14462 -\
    1;30842 -1;32006 -1;32025 -1;34663 -1;39813 -1;40288 -1;40321 -1;40880 -1;39806 -1;40296 -1;40\
    325 -1;40887 -1;44586 -1;44734 -1;44752 -1;44788 -1;44490 -1;46066 -1;46081 -1;46180 -1;46869 \
    -1;46996 -1;47023 -1;47135 -1;46863 -1;47004 -1;47028 -1;47142 -1;47179 -1;47210 -1;47222 -1;4\
    7242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14462 B16512.228;30842 B16512.267;32006 B16512.235;32025 B16512.225;34663 B16512.171;39813 B16\
    512.240;40288 B16512.172;40321 B16512.202;40880 B16512.173;39806 B16512.268;40296 B16512.178;4\
    0325 B16512.227;40887 B16512.179;44586 B16512.205;44734 B16512.180;44752 B16512.206;44788 B165\
    12.181;44490 B16512.269;46066 B16512.236;46081 B16512.219;46180 B16512.187;46869 B16512.243;46\
    996 B16512.188;47023 B16512.210;47135 B16512.189;46863 B16512.270;47004 B16512.194;47028 B1651\
    2.223;47142 B16512.195;47179 B16512.213;47210 B16512.196;47222 B16512.214;47242 B16512.197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-75325) 16777216, degreeTerms% "14460 1;14462 -\
    1;30842 -1;32006 -1;32025 -1;34663 -1;39813 -1;40288 -1;40321 -1;40880 -1;39806 -1;40296 -1;40\
    325 -1;40887 -1;44586 -1;44734 -1;44752 -1;44788 -1;44490 -1;46066 -1;46081 -1;46180 -1;46869 \
    -1;46996 -1;47023 -1;47135 -1;46863 -1;47004 -1;47028 -1;47142 -1;47179 -1;47210 -1;47222 -1;4\
    7242 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14460 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-49291) 33554432, degreeTerms% "14460 1;14461 -\
    1;43677 -1;44129 -1;44145 -1;45103 -1;44482 -1;46051 -1;46074 -1;46170 -1;44490 -2;46066 -2;46\
    081 -2;46180 -2;46869 -2;46996 -2;47023 -2;47135 -2;46863 -1;47004 -1;47028 -1;47142 -1;47179 \
    -1;47210 -1;47222 -1;47242 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14461 B16512.215;43677 B16512.216;44129 B16512.182;44145 B16512.217;45103 B16512.183;44482 B16\
    512.207;46051 B16512.234;46074 B16512.208;46170 B16512.185;44490 B16512.269;46066 B16512.236;4\
    6081 B16512.219;46180 B16512.187;46869 B16512.243;46996 B16512.188;47023 B16512.210;47135 B165\
    12.189;44490 B16512.271;46066 B16512.238;46081 B16512.221;46180 B16512.191;46869 B16512.244;46\
    996 B16512.192;47023 B16512.212;47135 B16512.193;46863 B16512.270;47004 B16512.194;47028 B1651\
    2.223;47142 B16512.195;47179 B16512.213;47210 B16512.196;47222 B16512.214;47242 B16512.197"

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

end EN.Certificate.ReplayDegreeRows.Rows16656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16672


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14466 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-627943) 67108864, degreeTerms% "14466 1;14470 -\
    1;23464 -1;24125 -1;32009 -3;34673 -3;40307 -3;40890 -3;44742 -1;44789 -1;44106 -1;45089 -1;46\
    052 -3;46182 -3;47006 -3;47144 -3;47211 -1;47243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14470 B16512.215;23464 B16512.166;24125 B16512.167;32009 B16512.233;34673 B16512.169;32009 B16\
    512.235;34673 B16512.171;40307 B16512.172;40890 B16512.173;32009 B16512.237;34673 B16512.175;4\
    0307 B16512.176;40890 B16512.177;40307 B16512.178;40890 B16512.179;44742 B16512.180;44789 B165\
    12.181;44106 B16512.182;45089 B16512.183;46052 B16512.234;46182 B16512.185;46052 B16512.236;46\
    182 B16512.187;47006 B16512.188;47144 B16512.189;46052 B16512.238;46182 B16512.191;47006 B1651\
    2.192;47144 B16512.193;47006 B16512.194;47144 B16512.195;47211 B16512.196;47243 B16512.197"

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
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14466 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-488705) 67108864, degreeTerms% "14466 1;14469 -\
    1;23478 -1;24125 -1;32028 -3;34673 -3;40328 -3;40890 -3;44754 -1;44789 -1;44135 -1;45089 -1;46\
    083 -3;46182 -3;47030 -3;47144 -3;47223 -1;47243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14469 B16512.215;23478 B16512.224;24125 B16512.167;32028 B16512.200;34673 B16512.169;32028 B16\
    512.225;34673 B16512.171;40328 B16512.202;40890 B16512.173;32028 B16512.226;34673 B16512.175;4\
    0328 B16512.204;40890 B16512.177;40328 B16512.227;40890 B16512.179;44754 B16512.206;44789 B165\
    12.181;44135 B16512.217;45089 B16512.183;46083 B16512.208;46182 B16512.185;46083 B16512.219;46\
    182 B16512.187;47030 B16512.210;47144 B16512.189;46083 B16512.221;46182 B16512.191;47030 B1651\
    2.212;47144 B16512.193;47030 B16512.223;47144 B16512.195;47223 B16512.214;47243 B16512.197"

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
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14466 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (81067) 33554432, degreeTerms% "14466 1;1446\
    8 -1;30861 -1;32009 -1;32028 -1;34673 -1;39821 -2;40307 -2;40328 -2;40890 -2;44588 -1;4474\
    2 -1;44754 -1;44789 -1;44498 -1;46052 -1;46083 -1;46182 -1;46879 -2;47006 -2;47030 -2;4714\
    4 -2;47180 -1;47211 -1;47223 -1;47243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14468 B16512.198;30861 B16512.199;32009 B16512.233;32028 B16512.200;34673 B16512.169;39821 B16\
    512.201;40307 B16512.172;40328 B16512.202;40890 B16512.173;39821 B16512.203;40307 B16512.176;4\
    0328 B16512.204;40890 B16512.177;44588 B16512.205;44742 B16512.180;44754 B16512.206;44789 B165\
    12.181;44498 B16512.207;46052 B16512.234;46083 B16512.208;46182 B16512.185;46879 B16512.209;47\
    006 B16512.188;47030 B16512.210;47144 B16512.189;46879 B16512.211;47006 B16512.192;47030 B1651\
    2.212;47144 B16512.193;47180 B16512.213;47211 B16512.196;47223 B16512.214;47243 B16512.197"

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

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (81067) 33554432, degreeTerms% "14466 1;1446\
    8 -1;30861 -1;32009 -1;32028 -1;34673 -1;39821 -2;40307 -2;40328 -2;40890 -2;44588 -1;4474\
    2 -1;44754 -1;44789 -1;44498 -1;46052 -1;46083 -1;46182 -1;46879 -2;47006 -2;47030 -2;4714\
    4 -2;47180 -1;47211 -1;47223 -1;47243 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (81067) 33554432, degreeTerms% "14466 1;1446\
    8 -1;30861 -1;32009 -1;32028 -1;34673 -1;39821 -2;40307 -2;40328 -2;40890 -2;44588 -1;4474\
    2 -1;44754 -1;44789 -1;44498 -1;46052 -1;46083 -1;46182 -1;46879 -2;47006 -2;47030 -2;4714\
    4 -2;47180 -1;47211 -1;47223 -1;47243 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14466 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-413005) 67108864, degreeTerms% "14466 1;14467 -\
    1;43658 -1;44106 -1;44135 -1;45089 -1;44498 -3;46052 -3;46083 -3;46182 -3;46879 -3;47006 -3;47\
    030 -3;47144 -3;47180 -1;47211 -1;47223 -1;47243 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14467 B16512.215;43658 B16512.216;44106 B16512.182;44135 B16512.217;45089 B16512.183;44498 B16\
    512.207;46052 B16512.234;46083 B16512.208;46182 B16512.185;44498 B16512.218;46052 B16512.236;4\
    6083 B16512.219;46182 B16512.187;46879 B16512.209;47006 B16512.188;47030 B16512.210;47144 B165\
    12.189;44498 B16512.220;46052 B16512.238;46083 B16512.221;46182 B16512.191;46879 B16512.211;47\
    006 B16512.192;47030 B16512.212;47144 B16512.193;46879 B16512.222;47006 B16512.194;47030 B1651\
    2.223;47144 B16512.195;47180 B16512.213;47211 B16512.196;47223 B16512.214;47243 B16512.197"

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
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14471 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (93121) 67108864, degreeTerms% "14471 1;14474 -1;\
    23467 -1;24127 -1;32015 -3;34674 -3;40310 -3;40891 -3;44744 -1;44790 -1;44110 -1;45092 -1;4605\
    8 -3;46183 -3;47009 -3;47145 -3;47213 -1;47244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14474 B16512.165;23467 B16512.166;24127 B16512.167;32015 B16512.233;34674 B16512.169;32015 B16\
    512.235;34674 B16512.171;40310 B16512.172;40891 B16512.173;32015 B16512.237;34674 B16512.175;4\
    0310 B16512.176;40891 B16512.177;40310 B16512.178;40891 B16512.179;44744 B16512.180;44790 B165\
    12.181;44110 B16512.182;45092 B16512.183;46058 B16512.234;46183 B16512.185;46058 B16512.236;46\
    183 B16512.187;47009 B16512.188;47145 B16512.189;46058 B16512.238;46183 B16512.191;47009 B1651\
    2.192;47145 B16512.193;47009 B16512.194;47145 B16512.195;47213 B16512.196;47244 B16512.197"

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

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (93121) 67108864, degreeTerms% "14471 1;14474 -1;\
    23467 -1;24127 -1;32015 -3;34674 -3;40310 -3;40891 -3;44744 -1;44790 -1;44110 -1;45092 -1;4605\
    8 -3;46183 -3;47009 -3;47145 -3;47213 -1;47244 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14471 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-218829) 33554432, degreeTerms% "14471 1;14473 -\
    1;30862 -1;32015 -2;34674 -1;39822 -2;40310 -4;40891 -2;44589 -1;44744 -2;44790 -1;44499 -1;46\
    058 -2;46183 -1;46880 -2;47009 -4;47145 -2;47181 -1;47213 -2;47244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14473 B16512.198;30862 B16512.199;32015 B16512.233;32015 B16512.239;34674 B16512.169;39822 B16\
    512.201;40310 B16512.172;40310 B16512.202;40891 B16512.173;39822 B16512.203;40310 B16512.176;4\
    0310 B16512.204;40891 B16512.177;44589 B16512.205;44744 B16512.180;44744 B16512.206;44790 B165\
    12.181;44499 B16512.207;46058 B16512.234;46058 B16512.242;46183 B16512.185;46880 B16512.209;47\
    009 B16512.188;47009 B16512.210;47145 B16512.189;46880 B16512.211;47009 B16512.192;47009 B1651\
    2.212;47145 B16512.193;47181 B16512.213;47213 B16512.196;47213 B16512.214;47244 B16512.197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-218829) 33554432, degreeTerms% "14471 1;14473 -\
    1;30862 -1;32015 -2;34674 -1;39822 -2;40310 -4;40891 -2;44589 -1;44744 -2;44790 -1;44499 -1;46\
    058 -2;46183 -1;46880 -2;47009 -4;47145 -2;47181 -1;47213 -2;47244 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-218829) 33554432, degreeTerms% "14471 1;14473 \
    -1;30862 -1;32015 -2;34674 -1;39822 -2;40310 -4;40891 -2;44589 -1;44744 -2;44790 -1;44499 -1;4\
    6058 -2;46183 -1;46880 -2;47009 -4;47145 -2;47181 -1;47213 -2;47244 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14471 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1697677) 67108864, degreeTerms% "14471 1;1\
    4472 -1;43659 -1;44110 -2;45092 -1;44499 -3;46058 -6;46183 -3;46880 -3;47009 -6;47145 -3;4\
    7181 -1;47213 -2;47244 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14472 B16512.215;43659 B16512.216;44110 B16512.182;44110 B16512.217;45092 B16512.183;44499 B16\
    512.207;46058 B16512.234;46058 B16512.242;46183 B16512.185;44499 B16512.218;46058 B16512.236;4\
    6058 B16512.260;46183 B16512.187;46880 B16512.209;47009 B16512.188;47009 B16512.210;47145 B165\
    12.189;44499 B16512.220;46058 B16512.238;46058 B16512.264;46183 B16512.191;46880 B16512.211;47\
    009 B16512.192;47009 B16512.212;47145 B16512.193;46880 B16512.222;47009 B16512.194;47009 B1651\
    2.223;47145 B16512.195;47181 B16512.213;47213 B16512.196;47213 B16512.214;47244 B16512.197"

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
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14475 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-687155) 67108864, degreeTerms% "14475 1;14480 \
    -1;23468 -1;24129 -1;32012 -2;34675 -2;40311 -1;40892 -1;32016 -1;34677 -1;40312 -2;40893 -2;4\
    4745 -1;44791 -1;44113 -1;45096 -1;46056 -2;46186 -2;47012 -1;47148 -1;46061 -1;46187 -1;4701\
    3 -2;47149 -2;47214 -1;47245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14480 B16512.215;23468 B16512.166;24129 B16512.167;32012 B16512.233;34675 B16512.169;32012 B16\
    512.235;34675 B16512.171;40311 B16512.172;40892 B16512.173;32016 B16512.237;34677 B16512.175;4\
    0312 B16512.176;40893 B16512.177;40312 B16512.178;40893 B16512.179;44745 B16512.180;44791 B165\
    12.181;44113 B16512.182;45096 B16512.183;46056 B16512.234;46186 B16512.185;46056 B16512.236;46\
    186 B16512.187;47012 B16512.188;47148 B16512.189;46061 B16512.238;46187 B16512.191;47013 B1651\
    2.192;47149 B16512.193;47013 B16512.194;47149 B16512.195;47214 B16512.196;47245 B16512.197"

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
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14475 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-555805) 16777216, degreeTerms% "14475 1;14479 \
    -1;23479 -1;24129 -1;32026 -2;34675 -2;40329 -1;40892 -1;32030 -1;34677 -1;40330 -2;40893 -2;4\
    4755 -1;44791 -1;44138 -1;45096 -1;46078 -2;46186 -2;47033 -1;47148 -1;46086 -1;46187 -1;4703\
    4 -2;47149 -2;47225 -1;47245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14479 B16512.215;23479 B16512.224;24129 B16512.167;32026 B16512.239;34675 B16512.169;32026 B16\
    512.262;34675 B16512.171;40329 B16512.202;40892 B16512.173;32030 B16512.226;34677 B16512.175;4\
    0330 B16512.204;40893 B16512.177;40330 B16512.227;40893 B16512.179;44755 B16512.206;44791 B165\
    12.181;44138 B16512.217;45096 B16512.183;46078 B16512.242;46186 B16512.185;46078 B16512.260;46\
    186 B16512.187;47033 B16512.210;47148 B16512.189;46086 B16512.221;46187 B16512.191;47034 B1651\
    2.212;47149 B16512.193;47034 B16512.223;47149 B16512.195;47225 B16512.214;47245 B16512.197"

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
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14475 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-746539) 33554432, degreeTerms% "14475 1;14\
    478 -1;30843 -1;32012 -1;32026 -1;34675 -1;39807 -1;40311 -1;40329 -1;40892 -1;39820 -1;40\
    312 -1;40330 -1;40893 -1;44590 -1;44745 -1;44755 -1;44791 -1;44486 -1;46056 -1;46078 -1;46\
    186 -1;46860 -1;47012 -1;47033 -1;47148 -1;46876 -1;47013 -1;47034 -1;47149 -1;47184 -1;47\
    214 -1;47225 -1;47245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14478 B16512.231;30843 B16512.199;32012 B16512.233;32026 B16512.239;34675 B16512.169;39807 B16\
    512.240;40311 B16512.172;40329 B16512.202;40892 B16512.173;39820 B16512.241;40312 B16512.176;4\
    0330 B16512.204;40893 B16512.177;44590 B16512.205;44745 B16512.180;44755 B16512.206;44791 B165\
    12.181;44486 B16512.207;46056 B16512.234;46078 B16512.242;46186 B16512.185;46860 B16512.243;47\
    012 B16512.188;47033 B16512.210;47148 B16512.189;46876 B16512.244;47013 B16512.192;47034 B1651\
    2.212;47149 B16512.193;47184 B16512.213;47214 B16512.196;47225 B16512.214;47245 B16512.197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-746539) 33554432, degreeTerms% "14475 1;14\
    478 -1;30843 -1;32012 -1;32026 -1;34675 -1;39807 -1;40311 -1;40329 -1;40892 -1;39820 -1;40\
    312 -1;40330 -1;40893 -1;44590 -1;44745 -1;44755 -1;44791 -1;44486 -1;46056 -1;46078 -1;46\
    186 -1;46860 -1;47012 -1;47033 -1;47148 -1;46876 -1;47013 -1;47034 -1;47149 -1;47184 -1;47\
    214 -1;47225 -1;47245 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows16672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16688


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14475 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-370931) 16777216, degreeTerms% "14475 1;14477 -\
    1;30863 -1;32016 -1;32030 -1;34677 -1;39820 -2;40312 -2;40330 -2;40893 -2;44590 -1;44745 -1;44\
    755 -1;44791 -1;44504 -1;46061 -1;46086 -1;46187 -1;46876 -2;47013 -2;47034 -2;47149 -2;47184 \
    -1;47214 -1;47225 -1;47245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14477 B16512.215;30863 B16512.232;32016 B16512.237;32030 B16512.226;34677 B16512.175;39820 B16\
    512.241;40312 B16512.176;40330 B16512.204;40893 B16512.177;39820 B16512.268;40312 B16512.178;4\
    0330 B16512.227;40893 B16512.179;44590 B16512.205;44745 B16512.180;44755 B16512.206;44791 B165\
    12.181;44504 B16512.220;46061 B16512.238;46086 B16512.221;46187 B16512.191;46876 B16512.244;47\
    013 B16512.192;47034 B16512.212;47149 B16512.193;46876 B16512.270;47013 B16512.194;47034 B1651\
    2.223;47149 B16512.195;47184 B16512.213;47214 B16512.196;47225 B16512.214;47245 B16512.197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14475 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-322881) 16777216, degreeTerms% "14475 1;14476 -\
    1;43664 -1;44113 -1;44138 -1;45096 -1;44486 -2;46056 -2;46078 -2;46186 -2;46860 -1;47012 -1;47\
    033 -1;47148 -1;44504 -1;46061 -1;46086 -1;46187 -1;46876 -2;47013 -2;47034 -2;47149 -2;47184 \
    -1;47214 -1;47225 -1;47245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14476 B16512.215;43664 B16512.216;44113 B16512.182;44138 B16512.217;45096 B16512.183;44486 B16\
    512.207;46056 B16512.234;46078 B16512.242;46186 B16512.185;44486 B16512.218;46056 B16512.236;4\
    6078 B16512.260;46186 B16512.187;46860 B16512.243;47012 B16512.188;47033 B16512.210;47148 B165\
    12.189;44504 B16512.220;46061 B16512.238;46086 B16512.221;46187 B16512.191;46876 B16512.244;47\
    013 B16512.192;47034 B16512.212;47149 B16512.193;46876 B16512.270;47013 B16512.194;47034 B1651\
    2.223;47149 B16512.195;47184 B16512.213;47214 B16512.196;47225 B16512.214;47245 B16512.197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14481 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-70653) 1048576, degreeTerms% "14481 1;1448\
    5 -1;23480 -1;24130 -1;32021 -2;34678 -2;40332 -1;40894 -1;32031 -1;34684 -1;40335 -2;4089\
    6 -2;44757 -1;44792 -1;44146 -1;45106 -1;46075 -2;46195 -2;47044 -1;47159 -1;46089 -1;4619\
    8 -1;47046 -2;47161 -2;47226 -1;47246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14485 B16512.165;23480 B16512.166;24130 B16512.167;32021 B16512.233;34678 B16512.169;32021 B16\
    512.235;34678 B16512.171;40332 B16512.172;40894 B16512.173;32031 B16512.174;34684 B16512.175;4\
    0335 B16512.176;40896 B16512.177;40335 B16512.178;40896 B16512.179;44757 B16512.180;44792 B165\
    12.181;44146 B16512.182;45106 B16512.183;46075 B16512.234;46195 B16512.185;46075 B16512.236;46\
    195 B16512.187;47044 B16512.188;47159 B16512.189;46089 B16512.190;46198 B16512.191;47046 B1651\
    2.192;47161 B16512.193;47046 B16512.194;47161 B16512.195;47226 B16512.196;47246 B16512.197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-70653) 1048576, degreeTerms% "14481 1;1448\
    5 -1;23480 -1;24130 -1;32021 -2;34678 -2;40332 -1;40894 -1;32031 -1;34684 -1;40335 -2;4089\
    6 -2;44757 -1;44792 -1;44146 -1;45106 -1;46075 -2;46195 -2;47044 -1;47159 -1;46089 -1;4619\
    8 -1;47046 -2;47161 -2;47226 -1;47246 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14481 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-753637) 67108864, degreeTerms% "14481 1;14484 -\
    1;30837 -1;32021 -2;34678 -1;39801 -1;40332 -2;40894 -1;39815 -1;40335 -2;40896 -1;44592 -1;44\
    757 -2;44792 -1;44483 -1;46075 -2;46195 -1;46856 -1;47044 -2;47159 -1;46872 -1;47046 -2;47161 \
    -1;47192 -1;47226 -2;47246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14484 B16512.231;30837 B16512.199;32021 B16512.233;32021 B16512.239;34678 B16512.169;39801 B16\
    512.240;40332 B16512.172;40332 B16512.202;40894 B16512.173;39815 B16512.241;40335 B16512.176;4\
    0335 B16512.204;40896 B16512.177;44592 B16512.205;44757 B16512.180;44757 B16512.206;44792 B165\
    12.181;44483 B16512.207;46075 B16512.234;46075 B16512.242;46195 B16512.185;46856 B16512.243;47\
    044 B16512.188;47044 B16512.210;47159 B16512.189;46872 B16512.244;47046 B16512.192;47046 B1651\
    2.212;47161 B16512.193;47192 B16512.213;47226 B16512.196;47226 B16512.214;47246 B16512.197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-753637) 67108864, degreeTerms% "14481 1;14484 -\
    1;30837 -1;32021 -2;34678 -1;39801 -1;40332 -2;40894 -1;39815 -1;40335 -2;40896 -1;44592 -1;44\
    757 -2;44792 -1;44483 -1;46075 -2;46195 -1;46856 -1;47044 -2;47159 -1;46872 -1;47046 -2;47161 \
    -1;47192 -1;47226 -2;47246 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14481 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-880929) 67108864, degreeTerms% "14481 1;14483 -\
    1;30864 -1;32031 -2;34684 -1;39815 -2;40335 -4;40896 -2;44592 -1;44757 -2;44792 -1;44517 -1;46\
    089 -2;46198 -1;46872 -2;47046 -4;47161 -2;47192 -1;47226 -2;47246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14483 B16512.215;30864 B16512.232;32031 B16512.174;32031 B16512.226;34684 B16512.175;39815 B16\
    512.241;40335 B16512.176;40335 B16512.204;40896 B16512.177;39815 B16512.268;40335 B16512.178;4\
    0335 B16512.227;40896 B16512.179;44592 B16512.205;44757 B16512.180;44757 B16512.206;44792 B165\
    12.181;44517 B16512.220;46089 B16512.190;46089 B16512.221;46198 B16512.191;46872 B16512.244;47\
    046 B16512.192;47046 B16512.212;47161 B16512.193;46872 B16512.270;47046 B16512.194;47046 B1651\
    2.223;47161 B16512.195;47192 B16512.213;47226 B16512.196;47226 B16512.214;47246 B16512.197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14481 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1915715) 67108864, degreeTerms% "14481 1;14482 \
    -1;43678 -1;44146 -2;45106 -1;44483 -2;46075 -4;46195 -2;46856 -1;47044 -2;47159 -1;44517 -1;4\
    6089 -2;46198 -1;46872 -2;47046 -4;47161 -2;47192 -1;47226 -2;47246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14482 B16512.215;43678 B16512.216;44146 B16512.182;44146 B16512.217;45106 B16512.183;44483 B16\
    512.207;46075 B16512.234;46075 B16512.242;46195 B16512.185;44483 B16512.218;46075 B16512.236;4\
    6075 B16512.260;46195 B16512.187;46856 B16512.243;47044 B16512.188;47044 B16512.210;47159 B165\
    12.189;44517 B16512.220;46089 B16512.190;46089 B16512.221;46198 B16512.191;46872 B16512.244;47\
    046 B16512.192;47046 B16512.212;47161 B16512.193;46872 B16512.270;47046 B16512.194;47046 B1651\
    2.223;47161 B16512.195;47192 B16512.213;47226 B16512.196;47226 B16512.214;47246 B16512.197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14486 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-114297) 8388608, degreeTerms% "14486 1;1449\
    0 -1;23481 -1;24131 -1;32022 -1;34679 -1;32027 -2;34681 -2;40333 -2;40895 -2;40337 -1;4089\
    8 -1;44758 -1;44793 -1;44147 -1;45107 -1;46076 -1;46196 -1;46082 -2;46197 -2;47045 -2;4716\
    0 -2;47047 -1;47162 -1;47227 -1;47247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14490 B16512.165;23481 B16512.166;24131 B16512.167;32022 B16512.233;34679 B16512.169;32027 B16\
    512.235;34681 B16512.171;40333 B16512.172;40895 B16512.173;32027 B16512.237;34681 B16512.175;4\
    0333 B16512.176;40895 B16512.177;40337 B16512.178;40898 B16512.179;44758 B16512.180;44793 B165\
    12.181;44147 B16512.182;45107 B16512.183;46076 B16512.234;46196 B16512.185;46082 B16512.236;46\
    197 B16512.187;47045 B16512.188;47160 B16512.189;46082 B16512.238;46197 B16512.191;47045 B1651\
    2.192;47160 B16512.193;47047 B16512.194;47162 B16512.195;47227 B16512.196;47247 B16512.197"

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
noncomputable def row9 : WeightedRow := ⟨mkRat (-114297) 8388608, degreeTerms% "14486 1;1449\
    0 -1;23481 -1;24131 -1;32022 -1;34679 -1;32027 -2;34681 -2;40333 -2;40895 -2;40337 -1;4089\
    8 -1;44758 -1;44793 -1;44147 -1;45107 -1;46076 -1;46196 -1;46082 -2;46197 -2;47045 -2;4716\
    0 -2;47047 -1;47162 -1;47227 -1;47247 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14486 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-417639) 33554432, degreeTerms% "14486 1;14489 \
    -1;30838 -1;32022 -2;34679 -1;39803 -2;40333 -4;40895 -2;44593 -1;44758 -2;44793 -1;44484 -1;4\
    6076 -2;46196 -1;46858 -2;47045 -4;47160 -2;47193 -1;47227 -2;47247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14489 B16512.215;30838 B16512.199;32022 B16512.233;32022 B16512.239;34679 B16512.169;39803 B16\
    512.240;40333 B16512.172;40333 B16512.202;40895 B16512.173;39803 B16512.241;40333 B16512.176;4\
    0333 B16512.204;40895 B16512.177;44593 B16512.205;44758 B16512.180;44758 B16512.206;44793 B165\
    12.181;44484 B16512.207;46076 B16512.234;46076 B16512.242;46196 B16512.185;46858 B16512.243;47\
    045 B16512.188;47045 B16512.210;47160 B16512.189;46858 B16512.244;47045 B16512.192;47045 B1651\
    2.212;47160 B16512.193;47193 B16512.213;47227 B16512.196;47227 B16512.214;47247 B16512.197"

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

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14486 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-79167) 67108864, degreeTerms% "14486 1;14488 -\
    1;30844 -1;32027 -2;34681 -1;39803 -1;40333 -2;40895 -1;39817 -1;40337 -2;40898 -1;44593 -1;44\
    758 -2;44793 -1;44491 -1;46082 -2;46197 -1;46858 -1;47045 -2;47160 -1;46874 -1;47047 -2;47162 \
    -1;47193 -1;47227 -2;47247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14488 B16512.228;30844 B16512.229;32027 B16512.235;32027 B16512.262;34681 B16512.171;39803 B16\
    512.240;40333 B16512.172;40333 B16512.202;40895 B16512.173;39817 B16512.268;40337 B16512.178;4\
    0337 B16512.227;40898 B16512.179;44593 B16512.205;44758 B16512.180;44758 B16512.206;44793 B165\
    12.181;44491 B16512.218;46082 B16512.236;46082 B16512.260;46197 B16512.187;46858 B16512.243;47\
    045 B16512.188;47045 B16512.210;47160 B16512.189;46874 B16512.270;47047 B16512.194;47047 B1651\
    2.223;47162 B16512.195;47193 B16512.213;47227 B16512.196;47227 B16512.214;47247 B16512.197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06143.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-79167) 67108864, degreeTerms% "14486 1;14488 -\
    1;30844 -1;32027 -2;34681 -1;39803 -1;40333 -2;40895 -1;39817 -1;40337 -2;40898 -1;44593 -1;44\
    758 -2;44793 -1;44491 -1;46082 -2;46197 -1;46858 -1;47045 -2;47160 -1;46874 -1;47047 -2;47162 \
    -1;47193 -1;47227 -2;47247 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6143, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14486 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-743627) 67108864, degreeTerms% "14486 1;14487 \
    -1;43679 -1;44147 -2;45107 -1;44484 -1;46076 -2;46196 -1;44491 -2;46082 -4;46197 -2;46858 -2;4\
    7045 -4;47160 -2;46874 -1;47047 -2;47162 -1;47193 -1;47227 -2;47247 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14487 B16512.215;43679 B16512.216;44147 B16512.182;44147 B16512.217;45107 B16512.183;44484 B16\
    512.207;46076 B16512.234;46076 B16512.242;46196 B16512.185;44491 B16512.218;46082 B16512.236;4\
    6082 B16512.260;46197 B16512.187;46858 B16512.243;47045 B16512.188;47045 B16512.210;47160 B165\
    12.189;44491 B16512.220;46082 B16512.238;46082 B16512.264;46197 B16512.191;46858 B16512.244;47\
    045 B16512.192;47045 B16512.212;47160 B16512.193;46874 B16512.270;47047 B16512.194;47047 B1651\
    2.223;47162 B16512.195;47193 B16512.213;47227 B16512.196;47227 B16512.214;47247 B16512.197"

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
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14491 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1651449) 67108864, degreeTerms% "14491 1;1\
    4496 -1;24412 -1;25586 -1;32900 -1;35580 -1;32910 -2;35588 -2;41355 -2;41833 -2;44966 -1;4\
    5065 -1;45884 -1;46090 -1;32921 -1;35596 -1;44976 -1;45073 -1;41374 -2;41853 -2;45905 -2;4\
    6112 -2;45917 -1;46123 -1;47252 -1;47284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14496 B16512.272;24412 B16512.273;25586 B16512.274;32900 B16512.275;35580 B16512.276;32910 B16\
    512.277;35588 B16512.278;41355 B16512.279;41833 B16512.280;32910 B16512.281;35588 B16512.282;4\
    1355 B16512.283;41833 B16512.284;44966 B16512.285;45065 B16512.286;45884 B16512.287;46090 B165\
    12.288;32921 B16512.289;35596 B16512.290;44976 B16512.291;45073 B16512.292;41374 B16512.293;41\
    853 B16512.294;45905 B16512.295;46112 B16512.296;41374 B16512.297;41853 B16512.298;45905 B1651\
    2.299;46112 B16512.300;45917 B16512.301;46123 B16512.302;47252 B16512.303;47284 B16512.304"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14491 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1592463) 67108864, degreeTerms% "14491 1;1\
    4495 -1;24424 -1;25586 -1;32936 -1;35580 -1;32951 -2;35588 -2;41384 -2;41833 -2;44992 -1;4\
    5065 -1;45925 -1;46090 -1;32955 -1;35596 -1;44998 -1;45073 -1;41392 -2;41853 -2;45932 -2;4\
    6112 -2;45940 -1;46123 -1;47263 -1;47284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14495 B16512.272;24424 B16512.305;25586 B16512.274;32936 B16512.306;35580 B16512.276;32951 B16\
    512.307;35588 B16512.278;41384 B16512.308;41833 B16512.280;32951 B16512.309;35588 B16512.282;4\
    1384 B16512.310;41833 B16512.284;44992 B16512.311;45065 B16512.286;45925 B16512.312;46090 B165\
    12.288;32955 B16512.313;35596 B16512.290;44998 B16512.314;45073 B16512.292;41392 B16512.315;41\
    853 B16512.294;45932 B16512.316;46112 B16512.296;41392 B16512.317;41853 B16512.298;45932 B1651\
    2.318;46112 B16512.300;45940 B16512.319;46123 B16512.302;47263 B16512.320;47284 B16512.304"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16688
end
end

/- ENReplay.Batches.Degree.B0261 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16704


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14491 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-965423) 67108864, degreeTerms% "14491 1;14494 -\
    1;30456 -1;32900 -1;32936 -1;35580 -1;37545 -2;41355 -2;41384 -2;41833 -2;42922 -1;45884 -1;45\
    925 -1;46090 -1;40346 -1;44976 -1;44998 -1;45073 -1;42940 -2;45905 -2;45932 -2;46112 -2;43543 \
    -1;47252 -1;47263 -1;47284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14494 B16704.0;30456 B16704.1;32900 B16704.2;32936 B16704.3;35580 B16704.4;37545 B16704.5;4135\
    5 B16704.6;41384 B16704.7;41833 B16704.8;37545 B16704.9;41355 B16704.10;41384 B16704.11;41833 \
    B16704.12;42922 B16704.13;45884 B16704.14;45925 B16704.15;46090 B16704.16;40346 B16704.17;4497\
    6 B16704.18;44998 B16704.19;45073 B16704.20;42940 B16704.21;45905 B16704.22;45932 B16704.23;46\
    112 B16704.24;42940 B16704.25;45905 B16704.26;45932 B16704.27;46112 B16704.28;43543 B16704.29;\
    47252 B16704.30;47263 B16704.31;47284 B16704.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14491 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-170305) 16777216, degreeTerms% "14491 1;14493 -\
    1;30474 -1;32910 -1;32951 -1;35588 -1;37545 -1;41355 -1;41384 -1;41833 -1;40361 -1;44966 -1;44\
    992 -1;45065 -1;42922 -1;45884 -1;45925 -1;46090 -1;37567 -1;41374 -1;41392 -1;41853 -1;42940 \
    -1;45905 -1;45932 -1;46112 -1;42951 -1;45917 -1;45940 -1;46123 -1;43543 -1;47252 -1;47263 -1;4\
    7284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14493 B16704.33;30474 B16704.34;32910 B16704.35;32951 B16704.36;35588 B16704.37;37545 B16\
      704.5;41355 B16704.6;41384 B16704.7;41833 B16704.8;40361 B16704.38;44966 B16704.39;4499\
      2 B16704.40;45065 B16704.41;42922 B16704.13;45884 B16704.14;45925 B16704.15;46090 B16704\
      .16;37567 B16704.42;41374 B16704.43;41392 B16704.44;41853 B16704.45;42940 B16704.21;4590\
      5 B16704.22;45932 B16704.23;46112 B16704.24;42951 B16704.46;45917 B16704.47;45940 B16704\
      .48;46123 B16704.49;43543 B16704.29;47252 B16704.30;47263 B16704.31;47284 B16704.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-170305) 16777216, degreeTerms% "14491 1;14493 -\
    1;30474 -1;32910 -1;32951 -1;35588 -1;37545 -1;41355 -1;41384 -1;41833 -1;40361 -1;44966 -1;44\
    992 -1;45065 -1;42922 -1;45884 -1;45925 -1;46090 -1;37567 -1;41374 -1;41392 -1;41853 -1;42940 \
    -1;45905 -1;45932 -1;46112 -1;42951 -1;45917 -1;45940 -1;46123 -1;43543 -1;47252 -1;47263 -1;4\
    7284 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14491 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1746271) 67108864, degreeTerms% "14491 1;14492 \
    -1;30481 -1;32921 -1;32955 -1;35596 -1;40346 -1;44976 -1;44998 -1;45073 -1;37567 -2;41374 -2;4\
    1392 -2;41853 -2;42940 -2;45905 -2;45932 -2;46112 -2;42951 -1;45917 -1;45940 -1;46123 -1;4354\
    3 -1;47252 -1;47263 -1;47284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14492 B16704.0;30481 B16704.50;32921 B16704.51;32955 B16704.52;35596 B16704.53;40346 B167\
      04.17;44976 B16704.18;44998 B16704.19;45073 B16704.20;37567 B16704.42;41374 B16704.43;41\
      392 B16704.44;41853 B16704.45;42940 B16704.21;45905 B16704.22;45932 B16704.23;46112 B167\
      04.24;37567 B16704.54;41374 B16704.55;41392 B16704.56;41853 B16704.57;42940 B16704.25;45\
      905 B16704.26;45932 B16704.27;46112 B16704.28;42951 B16704.46;45917 B16704.47;45940 B167\
      04.48;46123 B16704.49;43543 B16704.29;47252 B16704.30;47263 B16704.31;47284 B16704.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14497 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2603669) 67108864, degreeTerms% "14497 1;14501 \
    -1;24413 -1;25587 -1;32901 -2;35581 -2;41356 -1;41834 -1;32912 -2;35590 -2;41358 -2;41836 -2;4\
    4967 -2;45066 -2;45886 -2;46092 -2;41375 -1;41854 -1;45907 -2;46114 -2;47253 -1;47285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14501 B16704.0;24413 B16704.58;25587 B16704.59;32901 B16704.2;35581 B16704.4;32901 B16704\
      .35;35581 B16704.37;41356 B16704.6;41834 B16704.8;32912 B16704.60;35590 B16704.61;41358 \
      B16704.10;41836 B16704.12;44967 B16704.39;45066 B16704.41;45886 B16704.14;46092 B16704.1\
      6;32912 B16704.51;35590 B16704.53;44967 B16704.18;45066 B16704.20;41358 B16704.43;41836 \
      B16704.45;45886 B16704.22;46092 B16704.24;41375 B16704.55;41854 B16704.57;45907 B16704.2\
      6;46114 B16704.28;45907 B16704.47;46114 B16704.49;47253 B16704.30;47285 B16704.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14497 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-848863) 67108864, degreeTerms% "14497 1;14500 -\
    1;24425 -1;25587 -1;32939 -2;35581 -2;41385 -1;41834 -1;32953 -2;35590 -2;41386 -2;41836 -2;44\
    993 -2;45066 -2;45926 -2;46092 -2;41393 -1;41854 -1;45934 -2;46114 -2;47264 -1;47285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14500 B16704.0;24425 B16704.62;25587 B16704.59;32939 B16704.3;35581 B16704.4;32939 B16704\
      .36;35581 B16704.37;41385 B16704.7;41834 B16704.8;32953 B16704.63;35590 B16704.61;41386 \
      B16704.11;41836 B16704.12;44993 B16704.40;45066 B16704.41;45926 B16704.15;46092 B16704.1\
      6;32953 B16704.52;35590 B16704.53;44993 B16704.19;45066 B16704.20;41386 B16704.44;41836 \
      B16704.45;45926 B16704.23;46092 B16704.24;41393 B16704.56;41854 B16704.57;45934 B16704.2\
      7;46114 B16704.28;45934 B16704.48;46114 B16704.49;47264 B16704.31;47285 B16704.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14497 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-449197) 67108864, degreeTerms% "14497 1;14499 -\
    1;30460 -1;32901 -1;32939 -1;35581 -1;37549 -1;41356 -1;41385 -1;41834 -1;37553 -1;41358 -1;41\
    386 -1;41836 -1;42926 -2;45886 -2;45926 -2;46092 -2;40353 -1;44967 -1;44993 -1;45066 -1;42946 \
    -1;45907 -1;45934 -1;46114 -1;43545 -1;47253 -1;47264 -1;47285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14499 B16704.64;30460 B16704.1;32901 B16704.2;32939 B16704.3;35581 B16704.4;37549 B16704.5;413\
    56 B16704.6;41385 B16704.7;41834 B16704.8;37553 B16704.9;41358 B16704.10;41386 B16704.11;4183\
    6 B16704.12;42926 B16704.13;45886 B16704.14;45926 B16704.15;46092 B16704.16;40353 B16704.17;44\
    967 B16704.18;44993 B16704.19;45066 B16704.20;42926 B16704.21;45886 B16704.22;45926 B16704.23;\
    46092 B16704.24;42946 B16704.25;45907 B16704.26;45934 B16704.27;46114 B16704.28;43545 B16704.2\
    9;47253 B16704.30;47264 B16704.31;47285 B16704.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14497 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-449197) 67108864, degreeTerms% "14497 1;14499 -\
    1;30460 -1;32901 -1;32939 -1;35581 -1;37549 -1;41356 -1;41385 -1;41834 -1;40353 -1;44967 -1;44\
    993 -1;45066 -1;42926 -2;45886 -2;45926 -2;46092 -2;37553 -1;41358 -1;41386 -1;41836 -1;42946 \
    -1;45907 -1;45934 -1;46114 -1;43545 -1;47253 -1;47264 -1;47285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14499 B16704.64;30460 B16704.1;32901 B16704.2;32939 B16704.3;35581 B16704.4;37549 B16704.5;413\
    56 B16704.6;41385 B16704.7;41834 B16704.8;37553 B16704.9;41358 B16704.10;41386 B16704.11;4183\
    6 B16704.12;42926 B16704.13;45886 B16704.14;45926 B16704.15;46092 B16704.16;40353 B16704.17;44\
    967 B16704.18;44993 B16704.19;45066 B16704.20;42926 B16704.21;45886 B16704.22;45926 B16704.23;\
    46092 B16704.24;42946 B16704.25;45907 B16704.26;45934 B16704.27;46114 B16704.28;43545 B16704.2\
    9;47253 B16704.30;47264 B16704.31;47285 B16704.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14497 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-929217) 67108864, degreeTerms% "14497 1;14498 -\
    1;30476 -1;32912 -1;32953 -1;35590 -1;37553 -1;41358 -1;41386 -1;41836 -1;40353 -1;44967 -1;44\
    993 -1;45066 -1;42926 -1;45886 -1;45926 -1;46092 -1;37568 -1;41375 -1;41393 -1;41854 -1;42946 \
    -2;45907 -2;45934 -2;46114 -2;43545 -1;47253 -1;47264 -1;47285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14498 B16704.64;30476 B16704.65;32912 B16704.60;32953 B16704.63;35590 B16704.61;37553 B16\
      704.9;41358 B16704.10;41386 B16704.11;41836 B16704.12;40353 B16704.38;44967 B16704.39;44\
      993 B16704.40;45066 B16704.41;42926 B16704.13;45886 B16704.14;45926 B16704.15;46092 B167\
      04.16;37568 B16704.54;41375 B16704.55;41393 B16704.56;41854 B16704.57;42946 B16704.25;45\
      907 B16704.26;45934 B16704.27;46114 B16704.28;42946 B16704.46;45907 B16704.47;45934 B167\
      04.48;46114 B16704.49;43545 B16704.29;47253 B16704.30;47264 B16704.31;47285 B16704.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14497 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-929217) 67108864, degreeTerms% "14497 1;14498 -\
    1;30476 -1;32912 -1;32953 -1;35590 -1;40353 -1;44967 -1;44993 -1;45066 -1;37553 -1;41358 -1;41\
    386 -1;41836 -1;42926 -1;45886 -1;45926 -1;46092 -1;37568 -1;41375 -1;41393 -1;41854 -1;42946 \
    -2;45907 -2;45934 -2;46114 -2;43545 -1;47253 -1;47264 -1;47285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14498 B16704.64;30476 B16704.65;32912 B16704.60;32953 B16704.63;35590 B16704.61;37553 B16\
      704.9;41358 B16704.10;41386 B16704.11;41836 B16704.12;40353 B16704.38;44967 B16704.39;44\
      993 B16704.40;45066 B16704.41;42926 B16704.13;45886 B16704.14;45926 B16704.15;46092 B167\
      04.16;37568 B16704.54;41375 B16704.55;41393 B16704.56;41854 B16704.57;42946 B16704.25;45\
      907 B16704.26;45934 B16704.27;46114 B16704.28;42946 B16704.46;45907 B16704.47;45934 B167\
      04.48;46114 B16704.49;43545 B16704.29;47253 B16704.30;47264 B16704.31;47285 B16704.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14502 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-457937) 33554432, degreeTerms% "14502 1;14506 \
    -1;24414 -1;25588 -1;32902 -2;35582 -2;32911 -2;35589 -2;41359 -4;41837 -4;44969 -1;45067 -1;4\
    5887 -2;46093 -2;44977 -1;45074 -1;45906 -2;46113 -2;47254 -1;47286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14506 B16704.0;24414 B16704.58;25588 B16704.59;32902 B16704.2;35582 B16704.4;32911 B16704\
      .35;35589 B16704.37;41359 B16704.6;41837 B16704.8;32911 B16704.60;35589 B16704.61;41359 \
      B16704.10;41837 B16704.12;44969 B16704.39;45067 B16704.41;45887 B16704.14;46093 B16704.1\
      6;32902 B16704.51;35582 B16704.53;44977 B16704.18;45074 B16704.20;41359 B16704.66;41837 \
      B16704.67;45906 B16704.22;46113 B16704.24;41359 B16704.68;41837 B16704.69;45906 B16704.2\
      6;46113 B16704.28;45887 B16704.47;46093 B16704.49;47254 B16704.30;47286 B16704.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14502 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-43329) 16777216, degreeTerms% "14502 1;14505 -\
    1;24426 -1;25588 -1;32940 -2;35582 -2;32952 -2;35589 -2;41387 -4;41837 -4;44994 -1;45067 -1;45\
    927 -2;46093 -2;44999 -1;45074 -1;45933 -2;46113 -2;47265 -1;47286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14505 B16704.0;24426 B16704.62;25588 B16704.59;32940 B16704.3;35582 B16704.4;32952 B16704\
      .36;35589 B16704.37;41387 B16704.7;41837 B16704.8;32952 B16704.63;35589 B16704.61;41387 \
      B16704.11;41837 B16704.12;44994 B16704.40;45067 B16704.41;45927 B16704.15;46093 B16704.1\
      6;32940 B16704.52;35582 B16704.53;44999 B16704.19;45074 B16704.20;41387 B16704.70;41837 \
      B16704.67;45933 B16704.23;46113 B16704.24;41387 B16704.71;41837 B16704.69;45933 B16704.2\
      7;46113 B16704.28;45927 B16704.48;46093 B16704.49;47265 B16704.31;47286 B16704.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14502 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-558289) 67108864, degreeTerms% "14502 1;14503 \
    -1;30461 -1;32902 -1;32940 -1;35582 -1;37554 -2;41359 -2;41387 -2;41837 -2;42929 -1;45887 -1;4\
    5927 -1;46093 -1;40349 -1;44977 -1;44999 -1;45074 -1;42943 -2;45906 -2;45933 -2;46113 -2;4354\
    7 -1;47254 -1;47265 -1;47286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14503 B16704.72;30461 B16704.1;32902 B16704.2;32940 B16704.3;35582 B16704.4;37554 B16704.5;413\
    59 B16704.6;41387 B16704.7;41837 B16704.8;37554 B16704.9;41359 B16704.10;41387 B16704.11;4183\
    7 B16704.12;42929 B16704.13;45887 B16704.14;45927 B16704.15;46093 B16704.16;40349 B16704.17;44\
    977 B16704.18;44999 B16704.19;45074 B16704.20;42943 B16704.21;45906 B16704.22;45933 B16704.23;\
    46113 B16704.24;42943 B16704.25;45906 B16704.26;45933 B16704.27;46113 B16704.28;43547 B16704.2\
    9;47254 B16704.30;47265 B16704.31;47286 B16704.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14502 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-182051) 33554432, degreeTerms% "14502 1;14504 \
    -1;30475 -1;32911 -1;32952 -1;35589 -1;37554 -2;41359 -2;41387 -2;41837 -2;40363 -1;44969 -1;4\
    4994 -1;45067 -1;42929 -2;45887 -2;45927 -2;46093 -2;42943 -1;45906 -1;45933 -1;46113 -1;4354\
    7 -1;47254 -1;47265 -1;47286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14504 B16704.33;30475 B16704.34;32911 B16704.35;32952 B16704.36;35589 B16704.37;37554 B16\
      704.5;41359 B16704.6;41387 B16704.7;41837 B16704.8;40363 B16704.38;44969 B16704.39;4499\
      4 B16704.40;45067 B16704.41;42929 B16704.13;45887 B16704.14;45927 B16704.15;46093 B16704\
      .16;37554 B16704.73;41359 B16704.66;41387 B16704.70;41837 B16704.67;42943 B16704.21;4590\
      6 B16704.22;45933 B16704.23;46113 B16704.24;42929 B16704.46;45887 B16704.47;45927 B16704\
      .48;46093 B16704.49;43547 B16704.29;47254 B16704.30;47265 B16704.31;47286 B16704.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-182051) 33554432, degreeTerms% "14502 1;14504 \
    -1;30475 -1;32911 -1;32952 -1;35589 -1;37554 -2;41359 -2;41387 -2;41837 -2;40363 -1;44969 -1;4\
    4994 -1;45067 -1;42929 -2;45887 -2;45927 -2;46093 -2;42943 -1;45906 -1;45933 -1;46113 -1;4354\
    7 -1;47254 -1;47265 -1;47286 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14502 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-558289) 67108864, degreeTerms% "14502 1;14503 \
    -1;30461 -1;32902 -1;32940 -1;35582 -1;40349 -1;44977 -1;44999 -1;45074 -1;37554 -2;41359 -2;4\
    1387 -2;41837 -2;42943 -2;45906 -2;45933 -2;46113 -2;42929 -1;45887 -1;45927 -1;46093 -1;4354\
    7 -1;47254 -1;47265 -1;47286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14503 B16704.72;30461 B16704.1;32902 B16704.2;32940 B16704.3;35582 B16704.4;37554 B16704.5;413\
    59 B16704.6;41387 B16704.7;41837 B16704.8;37554 B16704.9;41359 B16704.10;41387 B16704.11;4183\
    7 B16704.12;42929 B16704.13;45887 B16704.14;45927 B16704.15;46093 B16704.16;40349 B16704.17;44\
    977 B16704.18;44999 B16704.19;45074 B16704.20;42943 B16704.21;45906 B16704.22;45933 B16704.23;\
    46113 B16704.24;42943 B16704.25;45906 B16704.26;45933 B16704.27;46113 B16704.28;43547 B16704.2\
    9;47254 B16704.30;47265 B16704.31;47286 B16704.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16720


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14507 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-630353) 67108864, degreeTerms% "14507 1;14511 -\
    1;24416 -1;25590 -1;32904 -1;35583 -1;32917 -2;35591 -2;41360 -2;41838 -2;44970 -1;45068 -1;45\
    888 -1;46094 -1;32927 -1;35598 -1;44980 -1;45075 -1;41378 -2;41855 -2;45909 -2;46115 -2;45920 \
    -1;46124 -1;47258 -1;47287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14511 B16704.74;24416 B16704.58;25590 B16704.59;32904 B16704.2;35583 B16704.4;32917 B16704.35;\
    35591 B16704.37;41360 B16704.6;41838 B16704.8;32917 B16704.60;35591 B16704.61;41360 B16704.10;\
    41838 B16704.12;44970 B16704.39;45068 B16704.41;45888 B16704.14;46094 B16704.16;32927 B16704.5\
    1;35598 B16704.53;44980 B16704.18;45075 B16704.20;41378 B16704.43;41855 B16704.45;45909 B16704\
    .22;46115 B16704.24;41378 B16704.55;41855 B16704.57;45909 B16704.26;46115 B16704.28;45920 B167\
    04.47;46124 B16704.49;47258 B16704.30;47287 B16704.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-630353) 67108864, degreeTerms% "14507 1;14511 -\
    1;24416 -1;25590 -1;32904 -1;35583 -1;32917 -2;35591 -2;41360 -2;41838 -2;44970 -1;45068 -1;45\
    888 -1;46094 -1;32927 -1;35598 -1;44980 -1;45075 -1;41378 -2;41855 -2;45909 -2;46115 -2;45920 \
    -1;46124 -1;47258 -1;47287 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14507 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-209567) 33554432, degreeTerms% "14507 1;14510 -\
    1;30457 -1;32904 -2;35583 -1;37546 -2;41360 -4;41838 -2;42923 -1;45888 -2;46094 -1;40347 -1;44\
    980 -2;45075 -1;42941 -2;45909 -4;46115 -2;43544 -1;47258 -2;47287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14510 B16704.0;30457 B16704.1;32904 B16704.2;32904 B16704.3;35583 B16704.4;37546 B16704.5;4136\
    0 B16704.6;41360 B16704.7;41838 B16704.8;37546 B16704.9;41360 B16704.10;41360 B16704.11;41838 \
    B16704.12;42923 B16704.13;45888 B16704.14;45888 B16704.15;46094 B16704.16;40347 B16704.17;4498\
    0 B16704.18;44980 B16704.19;45075 B16704.20;42941 B16704.21;45909 B16704.22;45909 B16704.23;46\
    115 B16704.24;42941 B16704.25;45909 B16704.26;45909 B16704.27;46115 B16704.28;43544 B16704.29;\
    47258 B16704.30;47258 B16704.31;47287 B16704.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14507 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-14237) 67108864, degreeTerms% "14507 1;1450\
    9 -1;30477 -1;32917 -2;35591 -1;37546 -1;41360 -2;41838 -1;40362 -1;44970 -2;45068 -1;4292\
    3 -1;45888 -2;46094 -1;37569 -1;41378 -2;41855 -1;42941 -1;45909 -2;46115 -1;42952 -1;4592\
    0 -2;46124 -1;43544 -1;47258 -2;47287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14509 B16704.33;30477 B16704.34;32917 B16704.35;32917 B16704.36;35591 B16704.37;37546 B16\
      704.5;41360 B16704.6;41360 B16704.7;41838 B16704.8;40362 B16704.38;44970 B16704.39;4497\
      0 B16704.40;45068 B16704.41;42923 B16704.13;45888 B16704.14;45888 B16704.15;46094 B16704\
      .16;37569 B16704.42;41378 B16704.43;41378 B16704.44;41855 B16704.45;42941 B16704.21;4590\
      9 B16704.22;45909 B16704.23;46115 B16704.24;42952 B16704.46;45920 B16704.47;45920 B16704\
      .48;46124 B16704.49;43544 B16704.29;47258 B16704.30;47258 B16704.31;47287 B16704.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-14237) 67108864, degreeTerms% "14507 1;1450\
    9 -1;30477 -1;32917 -2;35591 -1;37546 -1;41360 -2;41838 -1;40362 -1;44970 -2;45068 -1;4292\
    3 -1;45888 -2;46094 -1;37569 -1;41378 -2;41855 -1;42941 -1;45909 -2;46115 -1;42952 -1;4592\
    0 -2;46124 -1;43544 -1;47258 -2;47287 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14507 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-320797) 33554432, degreeTerms% "14507 1;14508 -\
    1;30482 -1;32927 -2;35598 -1;40347 -1;44980 -2;45075 -1;37569 -2;41378 -4;41855 -2;42941 -2;45\
    909 -4;46115 -2;42952 -1;45920 -2;46124 -1;43544 -1;47258 -2;47287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14508 B16704.0;30482 B16704.50;32927 B16704.51;32927 B16704.52;35598 B16704.53;40347 B167\
      04.17;44980 B16704.18;44980 B16704.19;45075 B16704.20;37569 B16704.42;41378 B16704.43;41\
      378 B16704.44;41855 B16704.45;42941 B16704.21;45909 B16704.22;45909 B16704.23;46115 B167\
      04.24;37569 B16704.54;41378 B16704.55;41378 B16704.56;41855 B16704.57;42941 B16704.25;45\
      909 B16704.26;45909 B16704.27;46115 B16704.28;42952 B16704.46;45920 B16704.47;45920 B167\
      04.48;46124 B16704.49;43544 B16704.29;47258 B16704.30;47258 B16704.31;47287 B16704.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14512 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-248227) 16777216, degreeTerms% "14512 1;14515 -\
    1;24417 -1;25591 -1;32907 -1;35584 -2;32914 -1;41361 -1;41839 -1;32919 -1;35593 -2;41362 -1;41\
    841 -2;44971 -1;45069 -2;45889 -1;46096 -2;32926 -1;44979 -1;41376 -1;45908 -1;41379 -1;41856 \
    -1;45911 -1;46117 -2;45919 -1;47259 -1;47288 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14515 B16704.75;24417 B16704.58;25591 B16704.59;32907 B16704.2;35584 B16704.4;32914 B16704.35;\
    35584 B16704.76;41361 B16704.6;41839 B16704.8;32919 B16704.60;35593 B16704.61;41362 B16704.10;\
    41841 B16704.12;44971 B16704.39;45069 B16704.41;45889 B16704.14;46096 B16704.16;32926 B16704.5\
    1;35593 B16704.77;44979 B16704.18;45069 B16704.78;41376 B16704.43;41841 B16704.79;45908 B16704\
    .22;46096 B16704.80;41379 B16704.55;41856 B16704.57;45911 B16704.26;46117 B16704.28;45919 B167\
    04.47;46117 B16704.81;47259 B16704.30;47288 B16704.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14512 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-248227) 16777216, degreeTerms% "14512 1;14515 -\
    1;24417 -1;25591 -1;32914 -1;35584 -2;32907 -1;41361 -1;41839 -1;32926 -1;35593 -2;41376 -1;41\
    841 -2;44979 -1;45069 -2;45908 -1;46096 -2;32919 -1;44971 -1;41362 -1;45889 -1;41379 -1;41856 \
    -1;45919 -1;46117 -2;45911 -1;47259 -1;47288 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14515 B16704.75;24417 B16704.58;25591 B16704.59;32907 B16704.2;35584 B16704.4;32914 B16704.35;\
    35584 B16704.76;41361 B16704.6;41839 B16704.8;32919 B16704.60;35593 B16704.61;41362 B16704.10;\
    41841 B16704.12;44971 B16704.39;45069 B16704.41;45889 B16704.14;46096 B16704.16;32926 B16704.5\
    1;35593 B16704.77;44979 B16704.18;45069 B16704.78;41376 B16704.43;41841 B16704.79;45908 B16704\
    .22;46096 B16704.80;41379 B16704.55;41856 B16704.57;45911 B16704.26;46117 B16704.28;45919 B167\
    04.47;46117 B16704.81;47259 B16704.30;47288 B16704.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14512 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (20679) 67108864, degreeTerms% "14512 1;1451\
    4 -1;30462 -1;32907 -1;32914 -1;35584 -1;37550 -1;41361 -2;41839 -1;37555 -1;41362 -1;4137\
    6 -1;41841 -1;42927 -2;45889 -2;45908 -2;46096 -2;40354 -1;44979 -1;44971 -1;45069 -1;4294\
    7 -1;45911 -1;45919 -1;46117 -1;43546 -1;47259 -2;47288 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14514 B16704.75;30462 B16704.1;32907 B16704.2;32914 B16704.3;35584 B16704.4;37550 B16704.5;413\
    61 B16704.6;41361 B16704.82;41839 B16704.8;37555 B16704.9;41362 B16704.10;41376 B16704.11;4184\
    1 B16704.12;42927 B16704.13;45889 B16704.14;45908 B16704.15;46096 B16704.16;40354 B16704.17;44\
    979 B16704.18;44971 B16704.19;45069 B16704.78;42927 B16704.83;45908 B16704.22;45889 B16704.23;\
    46096 B16704.80;42947 B16704.25;45911 B16704.26;45919 B16704.27;46117 B16704.28;43546 B16704.2\
    9;47259 B16704.30;47259 B16704.84;47288 B16704.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14512 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (20679) 67108864, degreeTerms% "14512 1;1451\
    4 -1;30462 -1;32914 -1;32907 -1;35584 -1;37550 -1;41361 -2;41839 -1;40354 -1;44971 -1;4497\
    9 -1;45069 -1;42927 -2;45889 -2;45908 -2;46096 -2;37555 -1;41376 -1;41362 -1;41841 -1;4294\
    7 -1;45919 -1;45911 -1;46117 -1;43546 -1;47259 -2;47288 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14514 B16704.75;30462 B16704.1;32907 B16704.2;32914 B16704.3;35584 B16704.4;37550 B16704.5;413\
    61 B16704.6;41361 B16704.82;41839 B16704.8;37555 B16704.9;41362 B16704.10;41376 B16704.11;4184\
    1 B16704.12;42927 B16704.13;45889 B16704.14;45908 B16704.15;46096 B16704.16;40354 B16704.17;44\
    979 B16704.18;44971 B16704.19;45069 B16704.78;42927 B16704.83;45908 B16704.22;45889 B16704.23;\
    46096 B16704.80;42947 B16704.25;45911 B16704.26;45919 B16704.27;46117 B16704.28;43546 B16704.2\
    9;47259 B16704.30;47259 B16704.84;47288 B16704.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14512 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-24701) 67108864, degreeTerms% "14512 1;14513 -\
    1;30479 -1;32919 -1;32926 -1;35593 -1;37555 -1;41362 -1;41376 -1;41841 -1;40354 -1;44971 -1;44\
    979 -1;45069 -1;42927 -1;45889 -1;45908 -1;46096 -1;37570 -1;41379 -2;41856 -1;42947 -2;45911 \
    -2;45919 -2;46117 -2;43546 -1;47259 -2;47288 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14513 B16704.75;30479 B16704.65;32919 B16704.60;32926 B16704.63;35593 B16704.61;37555 B16\
      704.9;41362 B16704.10;41376 B16704.11;41841 B16704.12;40354 B16704.85;44971 B16704.39;44\
      979 B16704.40;45069 B16704.41;42927 B16704.13;45889 B16704.14;45908 B16704.15;46096 B167\
      04.16;37570 B16704.54;41379 B16704.55;41379 B16704.71;41856 B16704.57;42947 B16704.25;45\
      911 B16704.26;45919 B16704.27;46117 B16704.28;42947 B16704.86;45919 B16704.47;45911 B167\
      04.48;46117 B16704.81;43546 B16704.29;47259 B16704.30;47259 B16704.84;47288 B16704.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14512 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-24701) 67108864, degreeTerms% "14512 1;14513 -\
    1;30479 -1;32926 -1;32919 -1;35593 -1;40354 -1;44979 -1;44971 -1;45069 -1;37555 -1;41376 -1;41\
    362 -1;41841 -1;42927 -1;45908 -1;45889 -1;46096 -1;37570 -1;41379 -2;41856 -1;42947 -2;45911 \
    -2;45919 -2;46117 -2;43546 -1;47259 -2;47288 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14513 B16704.75;30479 B16704.65;32919 B16704.60;32926 B16704.63;35593 B16704.61;37555 B16\
      704.9;41362 B16704.10;41376 B16704.11;41841 B16704.12;40354 B16704.85;44971 B16704.39;44\
      979 B16704.40;45069 B16704.41;42927 B16704.13;45889 B16704.14;45908 B16704.15;46096 B167\
      04.16;37570 B16704.54;41379 B16704.55;41379 B16704.71;41856 B16704.57;42947 B16704.25;45\
      911 B16704.26;45919 B16704.27;46117 B16704.28;42947 B16704.86;45919 B16704.47;45911 B167\
      04.48;46117 B16704.81;43546 B16704.29;47259 B16704.30;47259 B16704.84;47288 B16704.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14516 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-141677) 8388608, degreeTerms% "14516 1;14519 -\
    1;24418 -1;25592 -1;32908 -1;35585 -2;32918 -2;35592 -2;41363 -2;41842 -4;44972 -1;45070 -1;45\
    890 -1;46097 -2;32923 -1;44981 -1;45076 -1;41377 -2;45910 -2;46116 -2;45918 -1;47260 -1;47289 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14519 B16704.87;24418 B16704.58;25592 B16704.59;32908 B16704.2;35585 B16704.4;32918 B16704.35;\
    35592 B16704.37;41363 B16704.6;41842 B16704.8;32918 B16704.60;35592 B16704.61;41363 B16704.10;\
    41842 B16704.12;44972 B16704.39;45070 B16704.41;45890 B16704.14;46097 B16704.16;32923 B16704.5\
    1;35585 B16704.77;44981 B16704.18;45076 B16704.20;41377 B16704.43;41842 B16704.88;45910 B16704\
    .22;46116 B16704.24;41377 B16704.55;41842 B16704.89;45910 B16704.26;46116 B16704.28;45918 B167\
    04.47;46097 B16704.81;47260 B16704.30;47289 B16704.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14516 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-141677) 8388608, degreeTerms% "14516 1;14519 -\
    1;24418 -1;25592 -1;32923 -1;35585 -2;32918 -2;35592 -2;41377 -2;41842 -4;44972 -1;45070 -1;45\
    918 -1;46097 -2;32908 -1;44981 -1;45076 -1;41363 -2;45910 -2;46116 -2;45890 -1;47260 -1;47289 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14519 B16704.87;24418 B16704.58;25592 B16704.59;32908 B16704.2;35585 B16704.4;32918 B16704.35;\
    35592 B16704.37;41363 B16704.6;41842 B16704.8;32918 B16704.60;35592 B16704.61;41363 B16704.10;\
    41842 B16704.12;44972 B16704.39;45070 B16704.41;45890 B16704.14;46097 B16704.16;32923 B16704.5\
    1;35585 B16704.77;44981 B16704.18;45076 B16704.20;41377 B16704.43;41842 B16704.88;45910 B16704\
    .22;46116 B16704.24;41377 B16704.55;41842 B16704.89;45910 B16704.26;46116 B16704.28;45918 B167\
    04.47;46097 B16704.81;47260 B16704.30;47289 B16704.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14516 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-231781) 16777216, degreeTerms% "14516 1;14517 \
    -1;30463 -1;32908 -1;32923 -1;35585 -1;37556 -2;41363 -2;41377 -2;41842 -2;42930 -1;45890 -1;4\
    5918 -1;46097 -1;40350 -1;44981 -2;45076 -1;42944 -2;45910 -4;46116 -2;43548 -1;47260 -2;4728\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14517 B16704.87;30463 B16704.1;32908 B16704.2;32923 B16704.3;35585 B16704.4;37556 B16704.5;413\
    63 B16704.6;41377 B16704.82;41842 B16704.8;37556 B16704.9;41363 B16704.10;41377 B16704.90;4184\
    2 B16704.12;42930 B16704.13;45890 B16704.14;45918 B16704.15;46097 B16704.16;40350 B16704.17;44\
    981 B16704.18;44981 B16704.91;45076 B16704.20;42944 B16704.21;45910 B16704.22;45910 B16704.92;\
    46116 B16704.24;42944 B16704.25;45910 B16704.26;45910 B16704.93;46116 B16704.28;43548 B16704.2\
    9;47260 B16704.30;47260 B16704.94;47289 B16704.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14516 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-578485) 33554432, degreeTerms% "14516 1;14518 \
    -1;30478 -1;32918 -2;35592 -1;37556 -2;41363 -2;41377 -2;41842 -2;40364 -1;44972 -2;45070 -1;4\
    2930 -2;45890 -2;45918 -2;46097 -2;42944 -1;45910 -2;46116 -1;43548 -1;47260 -2;47289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14518 B16704.33;30478 B16704.34;32918 B16704.35;32918 B16704.95;35592 B16704.37;37556 B16\
      704.5;41363 B16704.6;41377 B16704.82;41842 B16704.8;40364 B16704.38;44972 B16704.39;4497\
      2 B16704.96;45070 B16704.41;42930 B16704.13;45890 B16704.14;45918 B16704.15;46097 B16704\
      .16;37556 B16704.97;41377 B16704.43;41363 B16704.70;41842 B16704.88;42944 B16704.21;4591\
      0 B16704.22;45910 B16704.92;46116 B16704.24;42930 B16704.86;45918 B16704.47;45890 B16704\
      .48;46097 B16704.81;43548 B16704.29;47260 B16704.30;47260 B16704.94;47289 B16704.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16736


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14516 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-578485) 33554432, degreeTerms% "14516 1;14518 -\
    1;30478 -1;32918 -2;35592 -1;37556 -2;41363 -2;41377 -2;41842 -2;40364 -1;44972 -2;45070 -1;42\
    930 -2;45890 -2;45918 -2;46097 -2;42944 -1;45910 -2;46116 -1;43548 -1;47260 -2;47289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14518 B16704.33;30478 B16704.34;32918 B16704.35;32918 B16704.95;35592 B16704.37;37556 B16\
      704.5;41363 B16704.6;41377 B16704.82;41842 B16704.8;40364 B16704.38;44972 B16704.39;4497\
      2 B16704.96;45070 B16704.41;42930 B16704.13;45890 B16704.14;45918 B16704.15;46097 B16704\
      .16;37556 B16704.97;41377 B16704.43;41363 B16704.70;41842 B16704.88;42944 B16704.21;4591\
      0 B16704.22;45910 B16704.92;46116 B16704.24;42930 B16704.86;45918 B16704.47;45890 B16704\
      .48;46097 B16704.81;43548 B16704.29;47260 B16704.30;47260 B16704.94;47289 B16704.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14516 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-231781) 16777216, degreeTerms% "14516 1;14517 -\
    1;30463 -1;32923 -1;32908 -1;35585 -1;40350 -1;44981 -2;45076 -1;37556 -2;41377 -2;41363 -2;41\
    842 -2;42944 -2;45910 -4;46116 -2;42930 -1;45918 -1;45890 -1;46097 -1;43548 -1;47260 -2;47289 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14517 B16704.87;30463 B16704.1;32908 B16704.2;32923 B16704.3;35585 B16704.4;37556 B16704.5;413\
    63 B16704.6;41377 B16704.82;41842 B16704.8;37556 B16704.9;41363 B16704.10;41377 B16704.90;4184\
    2 B16704.12;42930 B16704.13;45890 B16704.14;45918 B16704.15;46097 B16704.16;40350 B16704.17;44\
    981 B16704.18;44981 B16704.91;45076 B16704.20;42944 B16704.21;45910 B16704.22;45910 B16704.92;\
    46116 B16704.24;42944 B16704.25;45910 B16704.26;45910 B16704.93;46116 B16704.28;43548 B16704.2\
    9;47260 B16704.30;47260 B16704.94;47289 B16704.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14520 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-919907) 67108864, degreeTerms% "14520 1;14525 -\
    1;24419 -1;25594 -1;32905 -1;35586 -1;32920 -2;35595 -2;41365 -2;41844 -2;44973 -1;45071 -1;45\
    892 -1;46099 -1;32924 -1;35600 -1;44983 -1;45078 -1;41383 -2;41860 -2;45916 -2;46122 -2;45922 \
    -1;46126 -1;47261 -1;47290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14525 B16704.0;24419 B16704.58;25594 B16704.59;32905 B16704.2;35586 B16704.4;32920 B16704\
      .35;35595 B16704.37;41365 B16704.6;41844 B16704.8;32920 B16704.60;35595 B16704.61;41365 \
      B16704.10;41844 B16704.12;44973 B16704.39;45071 B16704.41;45892 B16704.14;46099 B16704.1\
      6;32924 B16704.51;35600 B16704.53;44983 B16704.18;45078 B16704.20;41383 B16704.43;41860 \
      B16704.45;45916 B16704.22;46122 B16704.24;41383 B16704.55;41860 B16704.57;45916 B16704.2\
      6;46122 B16704.28;45922 B16704.47;46126 B16704.49;47261 B16704.30;47290 B16704.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14520 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-750963) 67108864, degreeTerms% "14520 1;14524 -\
    1;24427 -1;25594 -1;32937 -1;35586 -1;32954 -2;35595 -2;41389 -2;41844 -2;44995 -1;45071 -1;45\
    929 -1;46099 -1;32945 -1;35600 -1;45001 -1;45078 -1;41397 -2;41860 -2;45939 -2;46122 -2;45942 \
    -1;46126 -1;47266 -1;47290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14524 B16704.0;24427 B16704.62;25594 B16704.59;32937 B16704.3;35586 B16704.4;32954 B16704\
      .36;35595 B16704.37;41389 B16704.7;41844 B16704.8;32954 B16704.63;35595 B16704.61;41389 \
      B16704.11;41844 B16704.12;44995 B16704.40;45071 B16704.41;45929 B16704.15;46099 B16704.1\
      6;32945 B16704.52;35600 B16704.53;45001 B16704.19;45078 B16704.20;41397 B16704.44;41860 \
      B16704.45;45939 B16704.23;46122 B16704.24;41397 B16704.56;41860 B16704.57;45939 B16704.2\
      7;46122 B16704.28;45942 B16704.48;46126 B16704.49;47266 B16704.31;47290 B16704.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14520 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-595021) 67108864, degreeTerms% "14520 1;14523 -\
    1;30458 -1;32905 -1;32937 -1;35586 -1;37547 -2;41365 -2;41389 -2;41844 -2;42916 -1;45892 -1;45\
    929 -1;46099 -1;40342 -1;44983 -1;45001 -1;45078 -1;42937 -2;45916 -2;45939 -2;46122 -2;43540 \
    -1;47261 -1;47266 -1;47290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14523 B16704.0;30458 B16704.1;32905 B16704.2;32937 B16704.3;35586 B16704.4;37547 B16704.5;4136\
    5 B16704.6;41389 B16704.7;41844 B16704.8;37547 B16704.9;41365 B16704.10;41389 B16704.11;41844 \
    B16704.12;42916 B16704.13;45892 B16704.14;45929 B16704.15;46099 B16704.16;40342 B16704.17;4498\
    3 B16704.18;45001 B16704.19;45078 B16704.20;42937 B16704.21;45916 B16704.22;45939 B16704.23;46\
    122 B16704.24;42937 B16704.25;45916 B16704.26;45939 B16704.27;46122 B16704.28;43540 B16704.29;\
    47261 B16704.30;47266 B16704.31;47290 B16704.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14520 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-960065) 67108864, degreeTerms% "14520 1;14522 -\
    1;30480 -1;32920 -1;32954 -1;35595 -1;37547 -1;41365 -1;41389 -1;41844 -1;40360 -1;44973 -1;44\
    995 -1;45071 -1;42916 -1;45892 -1;45929 -1;46099 -1;37562 -1;41383 -1;41397 -1;41860 -1;42937 \
    -1;45916 -1;45939 -1;46122 -1;42921 -1;45922 -1;45942 -1;46126 -1;43540 -1;47261 -1;47266 -1;4\
    7290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14522 B16704.33;30480 B16704.34;32920 B16704.35;32954 B16704.36;35595 B16704.37;37547 B16\
      704.5;41365 B16704.6;41389 B16704.7;41844 B16704.8;40360 B16704.38;44973 B16704.39;4499\
      5 B16704.40;45071 B16704.41;42916 B16704.13;45892 B16704.14;45929 B16704.15;46099 B16704\
      .16;37562 B16704.73;41383 B16704.43;41397 B16704.44;41860 B16704.45;42937 B16704.21;4591\
      6 B16704.22;45939 B16704.23;46122 B16704.24;42921 B16704.46;45922 B16704.47;45942 B16704\
      .48;46126 B16704.49;43540 B16704.29;47261 B16704.30;47266 B16704.31;47290 B16704.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-960065) 67108864, degreeTerms% "14520 1;14522 -\
    1;30480 -1;32920 -1;32954 -1;35595 -1;37547 -1;41365 -1;41389 -1;41844 -1;40360 -1;44973 -1;44\
    995 -1;45071 -1;42916 -1;45892 -1;45929 -1;46099 -1;37562 -1;41383 -1;41397 -1;41860 -1;42937 \
    -1;45916 -1;45939 -1;46122 -1;42921 -1;45922 -1;45942 -1;46126 -1;43540 -1;47261 -1;47266 -1;4\
    7290 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14520 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-42889) 4194304, degreeTerms% "14520 1;1452\
    1 -1;30468 -1;32924 -1;32945 -1;35600 -1;40342 -1;44983 -1;45001 -1;45078 -1;37562 -2;4138\
    3 -2;41397 -2;41860 -2;42937 -2;45916 -2;45939 -2;46122 -2;42921 -1;45922 -1;45942 -1;4612\
    6 -1;43540 -1;47261 -1;47266 -1;47290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14521 B16704.0;30468 B16704.50;32924 B16704.51;32945 B16704.52;35600 B16704.53;40342 B167\
      04.17;44983 B16704.18;45001 B16704.19;45078 B16704.20;37562 B16704.73;41383 B16704.43;41\
      397 B16704.44;41860 B16704.45;42937 B16704.21;45916 B16704.22;45939 B16704.23;46122 B167\
      04.24;37562 B16704.98;41383 B16704.55;41397 B16704.56;41860 B16704.57;42937 B16704.25;45\
      916 B16704.26;45939 B16704.27;46122 B16704.28;42921 B16704.46;45922 B16704.47;45942 B167\
      04.48;46126 B16704.49;43540 B16704.29;47261 B16704.30;47266 B16704.31;47290 B16704.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14526 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-157621) 16777216, degreeTerms% "14526 1;14531 -\
    1;24420 -1;25595 -1;32909 -1;35587 -1;32915 -2;35594 -2;41367 -2;41846 -2;44974 -1;45072 -1;45\
    894 -1;46101 -1;32928 -1;35602 -1;44982 -1;45077 -1;41381 -2;41858 -2;45913 -2;46119 -2;45924 \
    -1;46128 -1;47262 -1;47291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14531 B16704.0;24420 B16704.58;25595 B16704.59;32909 B16704.2;35587 B16704.4;32915 B16704\
      .35;35594 B16704.37;41367 B16704.6;41846 B16704.8;32915 B16704.60;35594 B16704.61;41367 \
      B16704.10;41846 B16704.12;44974 B16704.39;45072 B16704.41;45894 B16704.14;46101 B16704.1\
      6;32928 B16704.51;35602 B16704.53;44982 B16704.18;45077 B16704.20;41381 B16704.43;41858 \
      B16704.45;45913 B16704.22;46119 B16704.24;41381 B16704.55;41858 B16704.57;45913 B16704.2\
      6;46119 B16704.28;45924 B16704.47;46128 B16704.49;47262 B16704.30;47291 B16704.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14526 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-143859) 33554432, degreeTerms% "14526 1;14530 -\
    1;24428 -1;25595 -1;32941 -1;35587 -1;32944 -2;35594 -2;41391 -2;41846 -2;44996 -1;45072 -1;45\
    931 -1;46101 -1;32956 -1;35602 -1;45000 -1;45077 -1;41395 -2;41858 -2;45936 -2;46119 -2;45944 \
    -1;46128 -1;47267 -1;47291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14530 B16704.0;24428 B16704.62;25595 B16704.59;32941 B16704.3;35587 B16704.4;32944 B16704\
      .36;35594 B16704.37;41391 B16704.7;41846 B16704.8;32944 B16704.63;35594 B16704.61;41391 \
      B16704.11;41846 B16704.12;44996 B16704.40;45072 B16704.41;45931 B16704.15;46101 B16704.1\
      6;32956 B16704.52;35602 B16704.53;45000 B16704.19;45077 B16704.20;41395 B16704.44;41858 \
      B16704.45;45936 B16704.23;46119 B16704.24;41395 B16704.56;41858 B16704.57;45936 B16704.2\
      7;46119 B16704.28;45944 B16704.48;46128 B16704.49;47267 B16704.31;47291 B16704.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14526 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-34315) 4194304, degreeTerms% "14526 1;1452\
    9 -1;30464 -1;32909 -1;32941 -1;35587 -1;37551 -2;41367 -2;41391 -2;41846 -2;42925 -1;4589\
    4 -1;45931 -1;46101 -1;40352 -1;44982 -1;45000 -1;45077 -1;42919 -2;45913 -2;45936 -2;4611\
    9 -2;43542 -1;47262 -1;47267 -1;47291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14529 B16704.0;30464 B16704.1;32909 B16704.2;32941 B16704.3;35587 B16704.4;37551 B16704.5;4136\
    7 B16704.6;41391 B16704.7;41846 B16704.8;37551 B16704.9;41367 B16704.10;41391 B16704.11;41846 \
    B16704.12;42925 B16704.13;45894 B16704.14;45931 B16704.15;46101 B16704.16;40352 B16704.17;4498\
    2 B16704.18;45000 B16704.19;45077 B16704.20;42919 B16704.21;45913 B16704.22;45936 B16704.23;46\
    119 B16704.24;42919 B16704.25;45913 B16704.26;45936 B16704.27;46119 B16704.28;43542 B16704.99;\
    47262 B16704.30;47267 B16704.31;47291 B16704.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14526 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1921) 262144, degreeTerms% "14526 1;14528 \
    -1;30467 -1;32915 -1;32944 -1;35594 -1;37551 -1;41367 -1;41391 -1;41846 -1;40345 -1;44974 \
    -1;44996 -1;45072 -1;42925 -1;45894 -1;45931 -1;46101 -1;37561 -1;41381 -1;41395 -1;41858 \
    -1;42919 -1;45913 -1;45936 -1;46119 -1;42939 -1;45924 -1;45944 -1;46128 -1;43542 -1;47262 \
    -1;47267 -1;47291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14528 B16704.33;30467 B16704.34;32915 B16704.35;32944 B16704.36;35594 B16704.37;37551 B16\
      704.5;41367 B16704.6;41391 B16704.7;41846 B16704.8;40345 B16704.38;44974 B16704.39;4499\
      6 B16704.40;45072 B16704.41;42925 B16704.13;45894 B16704.14;45931 B16704.15;46101 B16704\
      .16;37561 B16704.42;41381 B16704.43;41395 B16704.44;41858 B16704.45;42919 B16704.21;4591\
      3 B16704.22;45936 B16704.23;46119 B16704.24;42939 B16704.46;45924 B16704.47;45944 B16704\
      .48;46128 B16704.49;43542 B16704.99;47262 B16704.30;47267 B16704.31;47291 B16704.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1921) 262144, degreeTerms% "14526 1;14528 \
    -1;30467 -1;32915 -1;32944 -1;35594 -1;37551 -1;41367 -1;41391 -1;41846 -1;40345 -1;44974 \
    -1;44996 -1;45072 -1;42925 -1;45894 -1;45931 -1;46101 -1;37561 -1;41381 -1;41395 -1;41858 \
    -1;42919 -1;45913 -1;45936 -1;46119 -1;42939 -1;45924 -1;45944 -1;46128 -1;43542 -1;47262 \
    -1;47267 -1;47291 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14526 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-241539) 33554432, degreeTerms% "14526 1;14527 \
    -1;30483 -1;32928 -1;32956 -1;35602 -1;40352 -1;44982 -1;45000 -1;45077 -1;37561 -2;41381 -2;4\
    1395 -2;41858 -2;42919 -2;45913 -2;45936 -2;46119 -2;42939 -1;45924 -1;45944 -1;46128 -1;4354\
    2 -1;47262 -1;47267 -1;47291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14527 B16704.0;30483 B16704.50;32928 B16704.51;32956 B16704.52;35602 B16704.53;40352 B167\
      04.17;44982 B16704.18;45000 B16704.19;45077 B16704.20;37561 B16704.42;41381 B16704.43;41\
      395 B16704.44;41858 B16704.45;42919 B16704.21;45913 B16704.22;45936 B16704.23;46119 B167\
      04.24;37561 B16704.54;41381 B16704.55;41395 B16704.56;41858 B16704.57;42919 B16704.25;45\
      913 B16704.26;45936 B16704.27;46119 B16704.28;42939 B16704.46;45924 B16704.47;45944 B167\
      04.48;46128 B16704.49;43542 B16704.99;47262 B16704.30;47267 B16704.31;47291 B16704.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14532 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (43433) 33554432, degreeTerms% "14532 1;1453\
    5 -1;24429 -1;25599 -1;32942 -2;35603 -2;32957 -2;35606 -2;41402 -4;41865 -4;45004 -1;4508\
    0 -1;45949 -2;46133 -2;45007 -1;45082 -1;45955 -2;46139 -2;47268 -1;47292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14535 B16704.74;24429 B16704.58;25599 B16704.59;32942 B16704.2;35603 B16704.4;32957 B16704.35;\
    35606 B16704.37;41402 B16704.6;41865 B16704.8;32957 B16704.60;35606 B16704.61;41402 B16704.10;\
    41865 B16704.12;45004 B16704.39;45080 B16704.41;45949 B16704.14;46133 B16704.16;32942 B16704.5\
    1;35603 B16704.53;45007 B16704.18;45082 B16704.20;41402 B16704.66;41865 B16704.67;45955 B16704\
    .22;46139 B16704.24;41402 B16704.68;41865 B16704.69;45955 B16704.26;46139 B16704.28;45949 B167\
    04.47;46133 B16704.49;47268 B16704.30;47292 B16704.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (43433) 33554432, degreeTerms% "14532 1;1453\
    5 -1;24429 -1;25599 -1;32942 -2;35603 -2;32957 -2;35606 -2;41402 -4;41865 -4;45004 -1;4508\
    0 -1;45949 -2;46133 -2;45007 -1;45082 -1;45955 -2;46139 -2;47268 -1;47292 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows16736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16752


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14532 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-253757) 33554432, degreeTerms% "14532 1;14533 -\
    1;30465 -1;32942 -2;35603 -1;37557 -2;41402 -4;41865 -2;42915 -1;45949 -2;46133 -1;40341 -1;45\
    007 -2;45082 -1;42936 -2;45955 -4;46139 -2;43539 -1;47268 -2;47292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14533 B16704.72;30465 B16704.1;32942 B16704.2;32942 B16704.3;35603 B16704.4;37557 B16704.5;414\
    02 B16704.6;41402 B16704.7;41865 B16704.8;37557 B16704.9;41402 B16704.10;41402 B16704.11;4186\
    5 B16704.12;42915 B16704.13;45949 B16704.14;45949 B16704.15;46133 B16704.16;40341 B16704.17;45\
    007 B16704.18;45007 B16704.19;45082 B16704.20;42936 B16704.21;45955 B16704.22;45955 B16704.23;\
    46139 B16704.24;42936 B16704.25;45955 B16704.26;45955 B16704.27;46139 B16704.28;43539 B16704.2\
    9;47268 B16704.30;47268 B16704.31;47292 B16704.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14532 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-120805) 67108864, degreeTerms% "14532 1;14534 -\
    1;30484 -1;32957 -2;35606 -1;37557 -2;41402 -4;41865 -2;40359 -1;45004 -2;45080 -1;42915 -2;45\
    949 -4;46133 -2;42936 -1;45955 -2;46139 -1;43539 -1;47268 -2;47292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14534 B16704.33;30484 B16704.34;32957 B16704.35;32957 B16704.36;35606 B16704.37;37557 B16\
      704.5;41402 B16704.6;41402 B16704.7;41865 B16704.8;40359 B16704.38;45004 B16704.39;4500\
      4 B16704.40;45080 B16704.41;42915 B16704.13;45949 B16704.14;45949 B16704.15;46133 B16704\
      .16;37557 B16704.73;41402 B16704.66;41402 B16704.70;41865 B16704.67;42936 B16704.21;4595\
      5 B16704.22;45955 B16704.23;46139 B16704.24;42915 B16704.46;45949 B16704.47;45949 B16704\
      .48;46133 B16704.49;43539 B16704.29;47268 B16704.30;47268 B16704.31;47292 B16704.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-120805) 67108864, degreeTerms% "14532 1;14534 -\
    1;30484 -1;32957 -2;35606 -1;37557 -2;41402 -4;41865 -2;40359 -1;45004 -2;45080 -1;42915 -2;45\
    949 -4;46133 -2;42936 -1;45955 -2;46139 -1;43539 -1;47268 -2;47292 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14532 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-253757) 33554432, degreeTerms% "14532 1;14533 -\
    1;30465 -1;32942 -2;35603 -1;40341 -1;45007 -2;45082 -1;37557 -2;41402 -4;41865 -2;42936 -2;45\
    955 -4;46139 -2;42915 -1;45949 -2;46133 -1;43539 -1;47268 -2;47292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14533 B16704.72;30465 B16704.1;32942 B16704.2;32942 B16704.3;35603 B16704.4;37557 B16704.5;414\
    02 B16704.6;41402 B16704.7;41865 B16704.8;37557 B16704.9;41402 B16704.10;41402 B16704.11;4186\
    5 B16704.12;42915 B16704.13;45949 B16704.14;45949 B16704.15;46133 B16704.16;40341 B16704.17;45\
    007 B16704.18;45007 B16704.19;45082 B16704.20;42936 B16704.21;45955 B16704.22;45955 B16704.23;\
    46139 B16704.24;42936 B16704.25;45955 B16704.26;45955 B16704.27;46139 B16704.28;43539 B16704.2\
    9;47268 B16704.30;47268 B16704.31;47292 B16704.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14536 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-412143) 67108864, degreeTerms% "14536 1;14538 -\
    1;24430 -1;25600 -1;32946 -4;35605 -4;41403 -4;41866 -4;45005 -2;45081 -2;45951 -4;46135 -4;47\
    269 -1;47293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14538 B16704.74;24430 B16704.58;25600 B16704.59;32946 B16704.2;35605 B16704.4;32946 B16704.35;\
    35605 B16704.37;41403 B16704.6;41866 B16704.8;32946 B16704.60;35605 B16704.61;41403 B16704.10;\
    41866 B16704.12;45005 B16704.39;45081 B16704.41;45951 B16704.14;46135 B16704.16;32946 B16704.5\
    1;35605 B16704.53;45005 B16704.18;45081 B16704.20;41403 B16704.43;41866 B16704.45;45951 B16704\
    .22;46135 B16704.24;41403 B16704.55;41866 B16704.57;45951 B16704.26;46135 B16704.28;45951 B167\
    04.47;46135 B16704.49;47269 B16704.30;47293 B16704.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-412143) 67108864, degreeTerms% "14536 1;14538 -\
    1;24430 -1;25600 -1;32946 -4;35605 -4;41403 -4;41866 -4;45005 -2;45081 -2;45951 -4;46135 -4;47\
    269 -1;47293 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14536 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-681749) 67108864, degreeTerms% "14536 1;14537 -\
    1;30469 -1;32946 -2;35605 -1;37559 -2;41403 -4;41866 -2;42918 -3;45951 -6;46135 -3;40344 -1;45\
    005 -2;45081 -1;43541 -1;47269 -2;47293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14537 B16704.72;30469 B16704.1;32946 B16704.2;32946 B16704.3;35605 B16704.4;37559 B16704.5;414\
    03 B16704.6;41403 B16704.7;41866 B16704.8;37559 B16704.9;41403 B16704.10;41403 B16704.11;4186\
    6 B16704.12;42918 B16704.13;45951 B16704.14;45951 B16704.15;46135 B16704.16;40344 B16704.17;45\
    005 B16704.18;45005 B16704.19;45081 B16704.20;42918 B16704.21;45951 B16704.22;45951 B16704.23;\
    46135 B16704.24;42918 B16704.25;45951 B16704.26;45951 B16704.27;46135 B16704.28;43541 B16704.2\
    9;47269 B16704.30;47269 B16704.31;47293 B16704.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14536 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-681749) 67108864, degreeTerms% "14536 1;14537 -\
    1;30469 -1;32946 -2;35605 -1;37559 -2;41403 -4;41866 -2;40344 -1;45005 -2;45081 -1;42918 -3;45\
    951 -6;46135 -3;43541 -1;47269 -2;47293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14537 B16704.72;30469 B16704.1;32946 B16704.2;32946 B16704.3;35605 B16704.4;37559 B16704.5;414\
    03 B16704.6;41403 B16704.7;41866 B16704.8;37559 B16704.9;41403 B16704.10;41403 B16704.11;4186\
    6 B16704.12;42918 B16704.13;45951 B16704.14;45951 B16704.15;46135 B16704.16;40344 B16704.17;45\
    005 B16704.18;45005 B16704.19;45081 B16704.20;42918 B16704.21;45951 B16704.22;45951 B16704.23;\
    46135 B16704.24;42918 B16704.25;45951 B16704.26;45951 B16704.27;46135 B16704.28;43541 B16704.2\
    9;47269 B16704.30;47269 B16704.31;47293 B16704.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-681749) 67108864, degreeTerms% "14536 1;14537 -\
    1;30469 -1;32946 -2;35605 -1;37559 -2;41403 -4;41866 -2;40344 -1;45005 -2;45081 -1;42918 -3;45\
    951 -6;46135 -3;43541 -1;47269 -2;47293 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14536 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-681749) 67108864, degreeTerms% "14536 1;14537 -\
    1;30469 -1;32946 -2;35605 -1;40344 -1;45005 -2;45081 -1;37559 -2;41403 -4;41866 -2;42918 -3;45\
    951 -6;46135 -3;43541 -1;47269 -2;47293 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14537 B16704.72;30469 B16704.1;32946 B16704.2;32946 B16704.3;35605 B16704.4;37559 B16704.5;414\
    03 B16704.6;41403 B16704.7;41866 B16704.8;37559 B16704.9;41403 B16704.10;41403 B16704.11;4186\
    6 B16704.12;42918 B16704.13;45951 B16704.14;45951 B16704.15;46135 B16704.16;40344 B16704.17;45\
    005 B16704.18;45005 B16704.19;45081 B16704.20;42918 B16704.21;45951 B16704.22;45951 B16704.23;\
    46135 B16704.24;42918 B16704.25;45951 B16704.26;45951 B16704.27;46135 B16704.28;43541 B16704.2\
    9;47269 B16704.30;47269 B16704.31;47293 B16704.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14539 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-854609) 67108864, degreeTerms% "14539 1;14541 \
    -1;24431 -1;25601 -1;33027 -4;35607 -4;41404 -4;41867 -4;45011 -2;45084 -2;45956 -4;46140 -4;4\
    7270 -1;47294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14541 B16704.100;24431 B16704.101;25601 B16704.102;33027 B16704.103;35607 B16704.104;33027 B16\
    704.105;35607 B16704.106;41404 B16704.107;41867 B16704.108;33027 B16704.109;35607 B16704.110;4\
    1404 B16704.111;41867 B16704.112;45011 B16704.113;45084 B16704.114;45956 B16704.115;46140 B167\
    04.116;33027 B16704.117;35607 B16704.118;45011 B16704.119;45084 B16704.120;41404 B16704.121;41\
    867 B16704.122;45956 B16704.123;46140 B16704.124;41404 B16704.125;41867 B16704.126;45956 B1670\
    4.127;46140 B16704.128;45956 B16704.129;46140 B16704.130;47270 B16704.131;47294 B16704.132"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-854609) 67108864, degreeTerms% "14539 1;14541 \
    -1;24431 -1;25601 -1;33027 -4;35607 -4;41404 -4;41867 -4;45011 -2;45084 -2;45956 -4;46140 -4;4\
    7270 -1;47294 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14539 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-805175) 67108864, degreeTerms% "14539 1;14540 \
    -1;30960 -1;33027 -2;35607 -1;39849 -2;41404 -4;41867 -2;45728 -3;45956 -6;46140 -3;44169 -1;4\
    5011 -2;45084 -1;47248 -1;47270 -2;47294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14540 B16704.133;30960 B16704.134;33027 B16704.103;33027 B16704.135;35607 B16704.104;39849 B16\
    704.136;41404 B16704.107;41404 B16704.137;41867 B16704.108;39849 B16704.138;41404 B16704.111;4\
    1404 B16704.139;41867 B16704.112;45728 B16704.140;45956 B16704.115;45956 B16704.141;46140 B167\
    04.116;44169 B16704.142;45011 B16704.119;45011 B16704.143;45084 B16704.120;45728 B16704.144;45\
    956 B16704.123;45956 B16704.145;46140 B16704.124;45728 B16704.146;45956 B16704.127;45956 B1670\
    4.147;46140 B16704.128;47248 B16704.148;47270 B16704.131;47270 B16704.149;47294 B16704.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14539 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-805175) 67108864, degreeTerms% "14539 1;14540 \
    -1;30960 -1;33027 -2;35607 -1;39849 -2;41404 -4;41867 -2;44169 -1;45011 -2;45084 -1;45728 -3;4\
    5956 -6;46140 -3;47248 -1;47270 -2;47294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14540 B16704.133;30960 B16704.134;33027 B16704.103;33027 B16704.135;35607 B16704.104;39849 B16\
    704.136;41404 B16704.107;41404 B16704.137;41867 B16704.108;39849 B16704.138;41404 B16704.111;4\
    1404 B16704.139;41867 B16704.112;45728 B16704.140;45956 B16704.115;45956 B16704.141;46140 B167\
    04.116;44169 B16704.142;45011 B16704.119;45011 B16704.143;45084 B16704.120;45728 B16704.144;45\
    956 B16704.123;45956 B16704.145;46140 B16704.124;45728 B16704.146;45956 B16704.127;45956 B1670\
    4.147;46140 B16704.128;47248 B16704.148;47270 B16704.131;47270 B16704.149;47294 B16704.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-805175) 67108864, degreeTerms% "14539 1;14540 \
    -1;30960 -1;33027 -2;35607 -1;39849 -2;41404 -4;41867 -2;44169 -1;45011 -2;45084 -1;45728 -3;4\
    5956 -6;46140 -3;47248 -1;47270 -2;47294 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14539 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-805175) 67108864, degreeTerms% "14539 1;14540 \
    -1;30960 -1;33027 -2;35607 -1;44169 -1;45011 -2;45084 -1;39849 -2;41404 -4;41867 -2;45728 -3;4\
    5956 -6;46140 -3;47248 -1;47270 -2;47294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14540 B16704.133;30960 B16704.134;33027 B16704.103;33027 B16704.135;35607 B16704.104;39849 B16\
    704.136;41404 B16704.107;41404 B16704.137;41867 B16704.108;39849 B16704.138;41404 B16704.111;4\
    1404 B16704.139;41867 B16704.112;45728 B16704.140;45956 B16704.115;45956 B16704.141;46140 B167\
    04.116;44169 B16704.142;45011 B16704.119;45011 B16704.143;45084 B16704.120;45728 B16704.144;45\
    956 B16704.123;45956 B16704.145;46140 B16704.124;45728 B16704.146;45956 B16704.127;45956 B1670\
    4.147;46140 B16704.128;47248 B16704.148;47270 B16704.131;47270 B16704.149;47294 B16704.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16752
end
end

/- ENReplay.Batches.Degree.B0262 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16768


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14542 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-36835) 2097152, degreeTerms% "14542 1;1454\
    7 -1;24432 -1;25602 -1;33017 -1;35608 -1;33028 -2;35609 -2;41405 -2;41868 -2;45012 -1;4508\
    5 -1;45957 -1;46141 -1;33029 -1;35610 -1;45013 -1;45086 -1;41407 -2;41870 -2;45959 -2;4614\
    3 -2;45960 -1;46144 -1;47272 -1;47296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14547 B16704.150;24432 B16704.101;25602 B16704.102;33017 B16704.103;35608 B16704.104;33028 B16\
    704.105;35609 B16704.106;41405 B16704.107;41868 B16704.108;33028 B16704.109;35609 B16704.110;4\
    1405 B16704.111;41868 B16704.112;45012 B16704.113;45085 B16704.114;45957 B16704.115;46141 B167\
    04.116;33029 B16704.117;35610 B16704.118;45013 B16704.119;45086 B16704.120;41407 B16704.121;41\
    870 B16704.122;45959 B16704.123;46143 B16704.124;41407 B16704.125;41870 B16704.126;45959 B1670\
    4.127;46143 B16704.128;45960 B16704.129;46144 B16704.130;47272 B16704.131;47296 B16704.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14542 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-313025) 16777216, degreeTerms% "14542 1;14546 -\
    1;24434 -1;25602 -1;33031 -1;35608 -1;33034 -2;35609 -2;41408 -2;41868 -2;45015 -1;45085 -1;45\
    961 -1;46141 -1;33035 -1;35610 -1;45016 -1;45086 -1;41409 -2;41870 -2;45962 -2;46143 -2;45963 \
    -1;46144 -1;47273 -1;47296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14546 B16704.150;24434 B16704.151;25602 B16704.102;33031 B16704.135;35608 B16704.104;33034 B16\
    704.152;35609 B16704.106;41408 B16704.137;41868 B16704.108;33034 B16704.153;35609 B16704.110;4\
    1408 B16704.139;41868 B16704.112;45015 B16704.154;45085 B16704.114;45961 B16704.141;46141 B167\
    04.116;33035 B16704.155;35610 B16704.118;45016 B16704.143;45086 B16704.120;41409 B16704.156;41\
    870 B16704.122;45962 B16704.145;46143 B16704.124;41409 B16704.157;41870 B16704.126;45962 B1670\
    4.147;46143 B16704.128;45963 B16704.158;46144 B16704.130;47273 B16704.149;47296 B16704.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14542 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-183869) 8388608, degreeTerms% "14542 1;1454\
    5 -1;30943 -1;33017 -1;33031 -1;35608 -1;39832 -2;41405 -2;41408 -2;41868 -2;45729 -1;4595\
    7 -1;45961 -1;46141 -1;44160 -1;45013 -1;45016 -1;45086 -1;45730 -2;45959 -2;45962 -2;4614\
    3 -2;47249 -1;47272 -1;47273 -1;47296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14545 B16704.150;30943 B16704.134;33017 B16704.103;33031 B16704.135;35608 B16704.104;39832 B16\
    704.136;41405 B16704.107;41408 B16704.137;41868 B16704.108;39832 B16704.138;41405 B16704.111;4\
    1408 B16704.139;41868 B16704.112;45729 B16704.140;45957 B16704.115;45961 B16704.141;46141 B167\
    04.116;44160 B16704.142;45013 B16704.119;45016 B16704.143;45086 B16704.120;45730 B16704.144;45\
    959 B16704.123;45962 B16704.145;46143 B16704.124;45730 B16704.146;45959 B16704.127;45962 B1670\
    4.147;46143 B16704.128;47249 B16704.148;47272 B16704.131;47273 B16704.149;47296 B16704.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14542 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-492211) 33554432, degreeTerms% "14542 1;14544 -\
    1;30961 -1;33028 -1;33034 -1;35609 -1;39832 -1;41405 -1;41408 -1;41868 -1;44170 -1;45012 -1;45\
    015 -1;45085 -1;45729 -1;45957 -1;45961 -1;46141 -1;39850 -1;41407 -1;41409 -1;41870 -1;45730 \
    -1;45959 -1;45962 -1;46143 -1;45731 -1;45960 -1;45963 -1;46144 -1;47249 -1;47272 -1;47273 -1;4\
    7296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14544 B16704.159;30961 B16704.160;33028 B16704.105;33034 B16704.152;35609 B16704.106;39832 B16\
    704.136;41405 B16704.107;41408 B16704.137;41868 B16704.108;44170 B16704.161;45012 B16704.113;4\
    5015 B16704.154;45085 B16704.114;45729 B16704.140;45957 B16704.115;45961 B16704.141;46141 B167\
    04.116;39850 B16704.162;41407 B16704.121;41409 B16704.156;41870 B16704.122;45730 B16704.144;45\
    959 B16704.123;45962 B16704.145;46143 B16704.124;45731 B16704.163;45960 B16704.129;45963 B1670\
    4.158;46144 B16704.130;47249 B16704.148;47272 B16704.131;47273 B16704.149;47296 B16704.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-492211) 33554432, degreeTerms% "14542 1;14544 -\
    1;30961 -1;33028 -1;33034 -1;35609 -1;39832 -1;41405 -1;41408 -1;41868 -1;44170 -1;45012 -1;45\
    015 -1;45085 -1;45729 -1;45957 -1;45961 -1;46141 -1;39850 -1;41407 -1;41409 -1;41870 -1;45730 \
    -1;45959 -1;45962 -1;46143 -1;45731 -1;45960 -1;45963 -1;46144 -1;47249 -1;47272 -1;47273 -1;4\
    7296 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14542 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1326145) 67108864, degreeTerms% "14542 1;14543 \
    -1;30962 -1;33029 -1;33035 -1;35610 -1;44160 -1;45013 -1;45016 -1;45086 -1;39850 -2;41407 -2;4\
    1409 -2;41870 -2;45730 -2;45959 -2;45962 -2;46143 -2;45731 -1;45960 -1;45963 -1;46144 -1;4724\
    9 -1;47272 -1;47273 -1;47296 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14543 B16704.150;30962 B16704.164;33029 B16704.117;33035 B16704.155;35610 B16704.118;44160 B16\
    704.142;45013 B16704.119;45016 B16704.143;45086 B16704.120;39850 B16704.162;41407 B16704.121;4\
    1409 B16704.156;41870 B16704.122;45730 B16704.144;45959 B16704.123;45962 B16704.145;46143 B167\
    04.124;39850 B16704.165;41407 B16704.125;41409 B16704.157;41870 B16704.126;45730 B16704.146;45\
    959 B16704.127;45962 B16704.147;46143 B16704.128;45731 B16704.163;45960 B16704.129;45963 B1670\
    4.158;46144 B16704.130;47249 B16704.148;47272 B16704.131;47273 B16704.149;47296 B16704.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14548 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-513725) 67108864, degreeTerms% "14548 1;14551 -\
    1;24435 -1;25604 -1;33032 -2;35611 -2;33036 -2;35612 -2;41411 -4;41872 -4;45017 -1;45087 -1;45\
    965 -2;46146 -2;45018 -1;45088 -1;45967 -2;46148 -2;47275 -1;47298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14551 B16704.100;24435 B16704.101;25604 B16704.102;33032 B16704.103;35611 B16704.104;33036 B16\
    704.105;35612 B16704.106;41411 B16704.107;41872 B16704.108;33036 B16704.109;35612 B16704.110;4\
    1411 B16704.111;41872 B16704.112;45017 B16704.113;45087 B16704.114;45965 B16704.115;46146 B167\
    04.116;33032 B16704.117;35611 B16704.118;45018 B16704.119;45088 B16704.120;41411 B16704.166;41\
    872 B16704.167;45967 B16704.123;46148 B16704.124;41411 B16704.168;41872 B16704.169;45967 B1670\
    4.127;46148 B16704.128;45965 B16704.129;46146 B16704.130;47275 B16704.131;47298 B16704.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-513725) 67108864, degreeTerms% "14548 1;14551 -\
    1;24435 -1;25604 -1;33032 -2;35611 -2;33036 -2;35612 -2;41411 -4;41872 -4;45017 -1;45087 -1;45\
    965 -2;46146 -2;45018 -1;45088 -1;45967 -2;46148 -2;47275 -1;47298 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14548 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-785107) 67108864, degreeTerms% "14548 1;14549 -\
    1;30951 -1;33032 -2;35611 -1;39841 -2;41411 -4;41872 -2;45733 -1;45965 -2;46146 -1;44151 -1;45\
    018 -2;45088 -1;45735 -2;45967 -4;46148 -2;47251 -1;47275 -2;47298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14549 B16704.133;30951 B16704.134;33032 B16704.103;33032 B16704.135;35611 B16704.104;39841 B16\
    704.136;41411 B16704.107;41411 B16704.137;41872 B16704.108;39841 B16704.138;41411 B16704.111;4\
    1411 B16704.139;41872 B16704.112;45733 B16704.140;45965 B16704.115;45965 B16704.141;46146 B167\
    04.116;44151 B16704.142;45018 B16704.119;45018 B16704.143;45088 B16704.120;45735 B16704.144;45\
    967 B16704.123;45967 B16704.145;46148 B16704.124;45735 B16704.146;45967 B16704.127;45967 B1670\
    4.147;46148 B16704.128;47251 B16704.148;47275 B16704.131;47275 B16704.149;47298 B16704.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14548 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-87403) 16777216, degreeTerms% "14548 1;1455\
    0 -1;30963 -1;33036 -2;35612 -1;39841 -2;41411 -4;41872 -2;44171 -1;45017 -2;45087 -1;4573\
    3 -2;45965 -4;46146 -2;45735 -1;45967 -2;46148 -1;47251 -1;47275 -2;47298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14550 B16704.159;30963 B16704.160;33036 B16704.105;33036 B16704.152;35612 B16704.106;39841 B16\
    704.136;41411 B16704.107;41411 B16704.137;41872 B16704.108;44171 B16704.161;45017 B16704.113;4\
    5017 B16704.154;45087 B16704.114;45733 B16704.140;45965 B16704.115;45965 B16704.141;46146 B167\
    04.116;39841 B16704.170;41411 B16704.166;41411 B16704.171;41872 B16704.167;45735 B16704.144;45\
    967 B16704.123;45967 B16704.145;46148 B16704.124;45733 B16704.163;45965 B16704.129;45965 B1670\
    4.158;46146 B16704.130;47251 B16704.148;47275 B16704.131;47275 B16704.149;47298 B16704.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-87403) 16777216, degreeTerms% "14548 1;14550 -\
    1;30963 -1;33036 -2;35612 -1;39841 -2;41411 -4;41872 -2;44171 -1;45017 -2;45087 -1;45733 -2;45\
    965 -4;46146 -2;45735 -1;45967 -2;46148 -1;47251 -1;47275 -2;47298 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14548 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-785107) 67108864, degreeTerms% "14548 1;14549 \
    -1;30951 -1;33032 -2;35611 -1;44151 -1;45018 -2;45088 -1;39841 -2;41411 -4;41872 -2;45735 -2;4\
    5967 -4;46148 -2;45733 -1;45965 -2;46146 -1;47251 -1;47275 -2;47298 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14549 B16704.133;30951 B16704.134;33032 B16704.103;33032 B16704.135;35611 B16704.104;39841 B16\
    704.136;41411 B16704.107;41411 B16704.137;41872 B16704.108;39841 B16704.138;41411 B16704.111;4\
    1411 B16704.139;41872 B16704.112;45733 B16704.140;45965 B16704.115;45965 B16704.141;46146 B167\
    04.116;44151 B16704.142;45018 B16704.119;45018 B16704.143;45088 B16704.120;45735 B16704.144;45\
    967 B16704.123;45967 B16704.145;46148 B16704.124;45735 B16704.146;45967 B16704.127;45967 B1670\
    4.147;46148 B16704.128;47251 B16704.148;47275 B16704.131;47275 B16704.149;47298 B16704.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14552 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3148261) 67108864, degreeTerms% "14552 1;1\
    4557 -1;24436 -1;25605 -1;33016 -1;35613 -1;33037 -2;35621 -2;41412 -2;41873 -2;45020 -1;4\
    5089 -1;45968 -1;46149 -1;33048 -1;35629 -1;45030 -1;45097 -1;41431 -2;41893 -2;45989 -2;4\
    6171 -2;46001 -1;46182 -1;47276 -1;47299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14557 B16704.150;24436 B16704.101;25605 B16704.102;33016 B16704.103;35613 B16704.104;33037 B16\
    704.105;35621 B16704.106;41412 B16704.107;41873 B16704.108;33037 B16704.109;35621 B16704.110;4\
    1412 B16704.111;41873 B16704.112;45020 B16704.113;45089 B16704.114;45968 B16704.115;46149 B167\
    04.116;33048 B16704.117;35629 B16704.118;45030 B16704.119;45097 B16704.120;41431 B16704.121;41\
    893 B16704.122;45989 B16704.123;46171 B16704.124;41431 B16704.125;41893 B16704.126;45989 B1670\
    4.127;46171 B16704.128;46001 B16704.129;46182 B16704.130;47276 B16704.131;47299 B16704.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14552 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1734615) 33554432, degreeTerms% "14552 1;1\
    4556 -1;24448 -1;25605 -1;33063 -1;35613 -1;33078 -2;35621 -2;41441 -2;41873 -2;45046 -1;4\
    5089 -1;46009 -1;46149 -1;33082 -1;35629 -1;45052 -1;45097 -1;41449 -2;41893 -2;46016 -2;4\
    6171 -2;46024 -1;46182 -1;47284 -1;47299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14556 B16704.150;24448 B16704.151;25605 B16704.102;33063 B16704.135;35613 B16704.104;33078 B16\
    704.152;35621 B16704.106;41441 B16704.137;41873 B16704.108;33078 B16704.153;35621 B16704.110;4\
    1441 B16704.139;41873 B16704.112;45046 B16704.154;45089 B16704.114;46009 B16704.141;46149 B167\
    04.116;33082 B16704.155;35629 B16704.118;45052 B16704.143;45097 B16704.120;41449 B16704.156;41\
    893 B16704.122;46016 B16704.145;46171 B16704.124;41449 B16704.157;41893 B16704.126;46016 B1670\
    4.147;46171 B16704.128;46024 B16704.158;46182 B16704.130;47284 B16704.149;47299 B16704.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14552 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1586733) 33554432, degreeTerms% "14552 1;1\
    4555 -1;30939 -1;33016 -1;33063 -1;35613 -1;39824 -2;41412 -2;41441 -2;41873 -2;45736 -1;4\
    5968 -1;46009 -1;46149 -1;44154 -1;45030 -1;45052 -1;45097 -1;45746 -2;45989 -2;46016 -2;4\
    6171 -2;47252 -1;47276 -1;47284 -1;47299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14555 B16704.150;30939 B16704.134;33016 B16704.103;33063 B16704.135;35613 B16704.104;39824 B16\
    704.136;41412 B16704.107;41441 B16704.137;41873 B16704.108;39824 B16704.138;41412 B16704.111;4\
    1441 B16704.139;41873 B16704.112;45736 B16704.140;45968 B16704.115;46009 B16704.141;46149 B167\
    04.116;44154 B16704.142;45030 B16704.119;45052 B16704.143;45097 B16704.120;45746 B16704.144;45\
    989 B16704.123;46016 B16704.145;46171 B16704.124;45746 B16704.146;45989 B16704.127;46016 B1670\
    4.147;46171 B16704.128;47252 B16704.148;47276 B16704.131;47284 B16704.149;47299 B16704.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14552 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1249103) 67108864, degreeTerms% "14552 1;1\
    4554 -1;30964 -1;33037 -1;33078 -1;35621 -1;39824 -1;41412 -1;41441 -1;41873 -1;44172 -1;4\
    5020 -1;45046 -1;45089 -1;45736 -1;45968 -1;46009 -1;46149 -1;39851 -1;41431 -1;41449 -1;4\
    1893 -1;45746 -1;45989 -1;46016 -1;46171 -1;45757 -1;46001 -1;46024 -1;46182 -1;47252 -1;4\
    7276 -1;47284 -1;47299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14554 B16704.159;30964 B16704.160;33037 B16704.105;33078 B16704.152;35621 B16704.106;39824 B16\
    704.136;41412 B16704.107;41441 B16704.137;41873 B16704.108;44172 B16704.161;45020 B16704.113;4\
    5046 B16704.154;45089 B16704.114;45736 B16704.140;45968 B16704.115;46009 B16704.141;46149 B167\
    04.116;39851 B16704.162;41431 B16704.121;41449 B16704.156;41893 B16704.122;45746 B16704.144;45\
    989 B16704.123;46016 B16704.145;46171 B16704.124;45757 B16704.163;46001 B16704.129;46024 B1670\
    4.158;46182 B16704.130;47252 B16704.148;47276 B16704.131;47284 B16704.149;47299 B16704.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16784


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14552 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1249103) 67108864, degreeTerms% "14552 1;14\
    554 -1;30964 -1;33037 -1;33078 -1;35621 -1;39824 -1;41412 -1;41441 -1;41873 -1;44172 -1;45\
    020 -1;45046 -1;45089 -1;45736 -1;45968 -1;46009 -1;46149 -1;39851 -1;41431 -1;41449 -1;41\
    893 -1;45746 -1;45989 -1;46016 -1;46171 -1;45757 -1;46001 -1;46024 -1;46182 -1;47252 -1;47\
    276 -1;47284 -1;47299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14554 B16704.159;30964 B16704.160;33037 B16704.105;33078 B16704.152;35621 B16704.106;39824 B16\
    704.136;41412 B16704.107;41441 B16704.137;41873 B16704.108;44172 B16704.161;45020 B16704.113;4\
    5046 B16704.154;45089 B16704.114;45736 B16704.140;45968 B16704.115;46009 B16704.141;46149 B167\
    04.116;39851 B16704.162;41431 B16704.121;41449 B16704.156;41893 B16704.122;45746 B16704.144;45\
    989 B16704.123;46016 B16704.145;46171 B16704.124;45757 B16704.163;46001 B16704.129;46024 B1670\
    4.158;46182 B16704.130;47252 B16704.148;47276 B16704.131;47284 B16704.149;47299 B16704.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14552 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3632295) 67108864, degreeTerms% "14552 1;14553 \
    -1;30971 -1;33048 -1;33082 -1;35629 -1;44154 -1;45030 -1;45052 -1;45097 -1;39851 -2;41431 -2;4\
    1449 -2;41893 -2;45746 -2;45989 -2;46016 -2;46171 -2;45757 -1;46001 -1;46024 -1;46182 -1;4725\
    2 -1;47276 -1;47284 -1;47299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14553 B16704.150;30971 B16704.164;33048 B16704.117;33082 B16704.155;35629 B16704.118;44154 B16\
    704.142;45030 B16704.119;45052 B16704.143;45097 B16704.120;39851 B16704.162;41431 B16704.121;4\
    1449 B16704.156;41893 B16704.122;45746 B16704.144;45989 B16704.123;46016 B16704.145;46171 B167\
    04.124;39851 B16704.165;41431 B16704.125;41449 B16704.157;41893 B16704.126;45746 B16704.146;45\
    989 B16704.127;46016 B16704.147;46171 B16704.128;45757 B16704.163;46001 B16704.129;46024 B1670\
    4.158;46182 B16704.130;47252 B16704.148;47276 B16704.131;47284 B16704.149;47299 B16704.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14558 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-405299) 16777216, degreeTerms% "14558 1;14562 -\
    1;24437 -1;25606 -1;33018 -2;35614 -2;41413 -1;41874 -1;33039 -2;35623 -2;41415 -2;41876 -2;45\
    021 -2;45090 -2;45970 -2;46151 -2;41432 -1;41894 -1;45991 -2;46173 -2;47277 -1;47300 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14562 B16704.150;24437 B16704.101;25606 B16704.102;33018 B16704.103;35614 B16704.104;33018 B16\
    704.105;35614 B16704.106;41413 B16704.107;41874 B16704.108;33039 B16704.109;35623 B16704.110;4\
    1415 B16704.111;41876 B16704.112;45021 B16704.113;45090 B16704.114;45970 B16704.115;46151 B167\
    04.116;33039 B16704.117;35623 B16704.118;45021 B16704.119;45090 B16704.120;41415 B16704.121;41\
    876 B16704.122;45970 B16704.123;46151 B16704.124;41432 B16704.125;41894 B16704.126;45991 B1670\
    4.127;46173 B16704.128;45991 B16704.129;46173 B16704.130;47277 B16704.131;47300 B16704.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14558 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-696015) 33554432, degreeTerms% "14558 1;14561 -\
    1;24449 -1;25606 -1;33066 -2;35614 -2;41442 -1;41874 -1;33080 -2;35623 -2;41443 -2;41876 -2;45\
    047 -2;45090 -2;46010 -2;46151 -2;41450 -1;41894 -1;46018 -2;46173 -2;47285 -1;47300 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14561 B16704.150;24449 B16704.151;25606 B16704.102;33066 B16704.135;35614 B16704.104;33066 B16\
    704.152;35614 B16704.106;41442 B16704.137;41874 B16704.108;33080 B16704.153;35623 B16704.110;4\
    1443 B16704.139;41876 B16704.112;45047 B16704.154;45090 B16704.114;46010 B16704.141;46151 B167\
    04.116;33080 B16704.155;35623 B16704.118;45047 B16704.143;45090 B16704.120;41443 B16704.156;41\
    876 B16704.122;46010 B16704.145;46151 B16704.124;41450 B16704.157;41894 B16704.126;46018 B1670\
    4.147;46173 B16704.128;46018 B16704.158;46173 B16704.130;47285 B16704.149;47300 B16704.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14558 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-28217) 2097152, degreeTerms% "14558 1;1456\
    0 -1;30944 -1;33018 -1;33066 -1;35614 -1;39828 -1;41413 -1;41442 -1;41874 -1;39833 -1;4141\
    5 -1;41443 -1;41876 -1;45737 -2;45970 -2;46010 -2;46151 -2;44161 -1;45021 -1;45047 -1;4509\
    0 -1;45748 -1;45991 -1;46018 -1;46173 -1;47253 -1;47277 -1;47285 -1;47300 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14560 B16704.172;30944 B16704.134;33018 B16704.103;33066 B16704.135;35614 B16704.104;39828 B16\
    704.136;41413 B16704.107;41442 B16704.137;41874 B16704.108;39833 B16704.138;41415 B16704.111;4\
    1443 B16704.139;41876 B16704.112;45737 B16704.140;45970 B16704.115;46010 B16704.141;46151 B167\
    04.116;44161 B16704.142;45021 B16704.119;45047 B16704.143;45090 B16704.120;45737 B16704.144;45\
    970 B16704.123;46010 B16704.145;46151 B16704.124;45748 B16704.146;45991 B16704.127;46018 B1670\
    4.147;46173 B16704.128;47253 B16704.148;47277 B16704.131;47285 B16704.149;47300 B16704.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14558 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-28217) 2097152, degreeTerms% "14558 1;1456\
    0 -1;30944 -1;33018 -1;33066 -1;35614 -1;39828 -1;41413 -1;41442 -1;41874 -1;44161 -1;4502\
    1 -1;45047 -1;45090 -1;45737 -2;45970 -2;46010 -2;46151 -2;39833 -1;41415 -1;41443 -1;4187\
    6 -1;45748 -1;45991 -1;46018 -1;46173 -1;47253 -1;47277 -1;47285 -1;47300 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14560 B16704.172;30944 B16704.134;33018 B16704.103;33066 B16704.135;35614 B16704.104;39828 B16\
    704.136;41413 B16704.107;41442 B16704.137;41874 B16704.108;39833 B16704.138;41415 B16704.111;4\
    1443 B16704.139;41876 B16704.112;45737 B16704.140;45970 B16704.115;46010 B16704.141;46151 B167\
    04.116;44161 B16704.142;45021 B16704.119;45047 B16704.143;45090 B16704.120;45737 B16704.144;45\
    970 B16704.123;46010 B16704.145;46151 B16704.124;45748 B16704.146;45991 B16704.127;46018 B1670\
    4.147;46173 B16704.128;47253 B16704.148;47277 B16704.131;47285 B16704.149;47300 B16704.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14558 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-376383) 33554432, degreeTerms% "14558 1;14559 -\
    1;30966 -1;33039 -1;33080 -1;35623 -1;39833 -1;41415 -1;41443 -1;41876 -1;44161 -1;45021 -1;45\
    047 -1;45090 -1;45737 -1;45970 -1;46010 -1;46151 -1;39852 -1;41432 -1;41450 -1;41894 -1;45748 \
    -2;45991 -2;46018 -2;46173 -2;47253 -1;47277 -1;47285 -1;47300 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14559 B16704.172;30966 B16704.173;33039 B16704.109;33080 B16704.153;35623 B16704.110;39833 B16\
    704.138;41415 B16704.111;41443 B16704.139;41876 B16704.112;44161 B16704.161;45021 B16704.113;4\
    5047 B16704.154;45090 B16704.114;45737 B16704.140;45970 B16704.115;46010 B16704.141;46151 B167\
    04.116;39852 B16704.165;41432 B16704.125;41450 B16704.157;41894 B16704.126;45748 B16704.146;45\
    991 B16704.127;46018 B16704.147;46173 B16704.128;45748 B16704.163;45991 B16704.129;46018 B1670\
    4.158;46173 B16704.130;47253 B16704.148;47277 B16704.131;47285 B16704.149;47300 B16704.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14558 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-376383) 33554432, degreeTerms% "14558 1;14559 -\
    1;30966 -1;33039 -1;33080 -1;35623 -1;44161 -1;45021 -1;45047 -1;45090 -1;39833 -1;41415 -1;41\
    443 -1;41876 -1;45737 -1;45970 -1;46010 -1;46151 -1;39852 -1;41432 -1;41450 -1;41894 -1;45748 \
    -2;45991 -2;46018 -2;46173 -2;47253 -1;47277 -1;47285 -1;47300 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14559 B16704.172;30966 B16704.173;33039 B16704.109;33080 B16704.153;35623 B16704.110;39833 B16\
    704.138;41415 B16704.111;41443 B16704.139;41876 B16704.112;44161 B16704.161;45021 B16704.113;4\
    5047 B16704.154;45090 B16704.114;45737 B16704.140;45970 B16704.115;46010 B16704.141;46151 B167\
    04.116;39852 B16704.165;41432 B16704.125;41450 B16704.157;41894 B16704.126;45748 B16704.146;45\
    991 B16704.127;46018 B16704.147;46173 B16704.128;45748 B16704.163;45991 B16704.129;46018 B1670\
    4.158;46173 B16704.130;47253 B16704.148;47277 B16704.131;47285 B16704.149;47300 B16704.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14563 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1236889) 33554432, degreeTerms% "14563 1;14567 \
    -1;24438 -1;25607 -1;33019 -2;35615 -2;33038 -2;35622 -2;41416 -4;41877 -4;45023 -1;45091 -1;4\
    5971 -2;46152 -2;45031 -1;45098 -1;45990 -2;46172 -2;47278 -1;47301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14567 B16704.150;24438 B16704.101;25607 B16704.102;33019 B16704.103;35615 B16704.104;33038 B16\
    704.105;35622 B16704.106;41416 B16704.107;41877 B16704.108;33038 B16704.109;35622 B16704.110;4\
    1416 B16704.111;41877 B16704.112;45023 B16704.113;45091 B16704.114;45971 B16704.115;46152 B167\
    04.116;33019 B16704.117;35615 B16704.118;45031 B16704.119;45098 B16704.120;41416 B16704.166;41\
    877 B16704.167;45990 B16704.123;46172 B16704.124;41416 B16704.168;41877 B16704.169;45990 B1670\
    4.127;46172 B16704.128;45971 B16704.129;46152 B16704.130;47278 B16704.131;47301 B16704.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14563 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2523357) 67108864, degreeTerms% "14563 1;14566 \
    -1;24450 -1;25607 -1;33067 -2;35615 -2;33079 -2;35622 -2;41444 -4;41877 -4;45048 -1;45091 -1;4\
    6011 -2;46152 -2;45053 -1;45098 -1;46017 -2;46172 -2;47286 -1;47301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14566 B16704.150;24450 B16704.151;25607 B16704.102;33067 B16704.135;35615 B16704.104;33079 B16\
    704.152;35622 B16704.106;41444 B16704.137;41877 B16704.108;33079 B16704.153;35622 B16704.110;4\
    1444 B16704.139;41877 B16704.112;45048 B16704.154;45091 B16704.114;46011 B16704.141;46152 B167\
    04.116;33067 B16704.155;35615 B16704.118;45053 B16704.143;45098 B16704.120;41444 B16704.171;41\
    877 B16704.167;46017 B16704.145;46172 B16704.124;41444 B16704.174;41877 B16704.169;46017 B1670\
    4.147;46172 B16704.128;46011 B16704.158;46152 B16704.130;47286 B16704.149;47301 B16704.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14563 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-649069) 67108864, degreeTerms% "14563 1;14564 \
    -1;30945 -1;33019 -1;33067 -1;35615 -1;39834 -2;41416 -2;41444 -2;41877 -2;45738 -1;45971 -1;4\
    6011 -1;46152 -1;44157 -1;45031 -1;45053 -1;45098 -1;45747 -2;45990 -2;46017 -2;46172 -2;4725\
    4 -1;47278 -1;47286 -1;47301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14564 B16704.133;30945 B16704.134;33019 B16704.103;33067 B16704.135;35615 B16704.104;39834 B16\
    704.136;41416 B16704.107;41444 B16704.137;41877 B16704.108;39834 B16704.138;41416 B16704.111;4\
    1444 B16704.139;41877 B16704.112;45738 B16704.140;45971 B16704.115;46011 B16704.141;46152 B167\
    04.116;44157 B16704.142;45031 B16704.119;45053 B16704.143;45098 B16704.120;45747 B16704.144;45\
    990 B16704.123;46017 B16704.145;46172 B16704.124;45747 B16704.146;45990 B16704.127;46017 B1670\
    4.147;46172 B16704.128;47254 B16704.148;47278 B16704.131;47286 B16704.149;47301 B16704.132"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14563 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2352869) 67108864, degreeTerms% "14563 1;1\
    4565 -1;30965 -1;33038 -1;33079 -1;35622 -1;39834 -2;41416 -2;41444 -2;41877 -2;44173 -1;4\
    5023 -1;45048 -1;45091 -1;45738 -2;45971 -2;46011 -2;46152 -2;45747 -1;45990 -1;46017 -1;4\
    6172 -1;47254 -1;47278 -1;47286 -1;47301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14565 B16704.159;30965 B16704.160;33038 B16704.105;33079 B16704.152;35622 B16704.106;39834 B16\
    704.136;41416 B16704.107;41444 B16704.137;41877 B16704.108;44173 B16704.161;45023 B16704.113;4\
    5048 B16704.154;45091 B16704.114;45738 B16704.140;45971 B16704.115;46011 B16704.141;46152 B167\
    04.116;39834 B16704.170;41416 B16704.166;41444 B16704.171;41877 B16704.167;45747 B16704.144;45\
    990 B16704.123;46017 B16704.145;46172 B16704.124;45738 B16704.163;45971 B16704.129;46011 B1670\
    4.158;46152 B16704.130;47254 B16704.148;47278 B16704.131;47286 B16704.149;47301 B16704.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2352869) 67108864, degreeTerms% "14563 1;1\
    4565 -1;30965 -1;33038 -1;33079 -1;35622 -1;39834 -2;41416 -2;41444 -2;41877 -2;44173 -1;4\
    5023 -1;45048 -1;45091 -1;45738 -2;45971 -2;46011 -2;46152 -2;45747 -1;45990 -1;46017 -1;4\
    6172 -1;47254 -1;47278 -1;47286 -1;47301 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14563 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-649069) 67108864, degreeTerms% "14563 1;14564 \
    -1;30945 -1;33019 -1;33067 -1;35615 -1;44157 -1;45031 -1;45053 -1;45098 -1;39834 -2;41416 -2;4\
    1444 -2;41877 -2;45747 -2;45990 -2;46017 -2;46172 -2;45738 -1;45971 -1;46011 -1;46152 -1;4725\
    4 -1;47278 -1;47286 -1;47301 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14564 B16704.133;30945 B16704.134;33019 B16704.103;33067 B16704.135;35615 B16704.104;39834 B16\
    704.136;41416 B16704.107;41444 B16704.137;41877 B16704.108;39834 B16704.138;41416 B16704.111;4\
    1444 B16704.139;41877 B16704.112;45738 B16704.140;45971 B16704.115;46011 B16704.141;46152 B167\
    04.116;44157 B16704.142;45031 B16704.119;45053 B16704.143;45098 B16704.120;45747 B16704.144;45\
    990 B16704.123;46017 B16704.145;46172 B16704.124;45747 B16704.146;45990 B16704.127;46017 B1670\
    4.147;46172 B16704.128;47254 B16704.148;47278 B16704.131;47286 B16704.149;47301 B16704.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14568 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-23995) 8388608, degreeTerms% "14568 1;1457\
    2 -1;24440 -1;25609 -1;33021 -1;35616 -1;33044 -2;35624 -2;41417 -2;41878 -2;45024 -1;4509\
    2 -1;45972 -1;46153 -1;33054 -1;35631 -1;45034 -1;45099 -1;41435 -2;41895 -2;45993 -2;4617\
    4 -2;46004 -1;46183 -1;47279 -1;47302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14572 B16704.100;24440 B16704.101;25609 B16704.102;33021 B16704.103;35616 B16704.104;33044 B16\
    704.105;35624 B16704.106;41417 B16704.107;41878 B16704.108;33044 B16704.109;35624 B16704.110;4\
    1417 B16704.111;41878 B16704.112;45024 B16704.113;45092 B16704.114;45972 B16704.115;46153 B167\
    04.116;33054 B16704.117;35631 B16704.118;45034 B16704.119;45099 B16704.120;41435 B16704.121;41\
    895 B16704.122;45993 B16704.123;46174 B16704.124;41435 B16704.125;41895 B16704.126;45993 B1670\
    4.127;46174 B16704.128;46004 B16704.129;46183 B16704.130;47279 B16704.131;47302 B16704.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-23995) 8388608, degreeTerms% "14568 1;1457\
    2 -1;24440 -1;25609 -1;33021 -1;35616 -1;33044 -2;35624 -2;41417 -2;41878 -2;45024 -1;4509\
    2 -1;45972 -1;46153 -1;33054 -1;35631 -1;45034 -1;45099 -1;41435 -2;41895 -2;45993 -2;4617\
    4 -2;46004 -1;46183 -1;47279 -1;47302 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows16784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16800


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14568 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-491829) 33554432, degreeTerms% "14568 1;14571 -\
    1;30940 -1;33021 -2;35616 -1;39825 -2;41417 -4;41878 -2;45739 -1;45972 -2;46153 -1;44155 -1;45\
    034 -2;45099 -1;45749 -2;45993 -4;46174 -2;47255 -1;47279 -2;47302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14571 B16704.150;30940 B16704.134;33021 B16704.103;33021 B16704.135;35616 B16704.104;39825 B16\
    704.136;41417 B16704.107;41417 B16704.137;41878 B16704.108;39825 B16704.138;41417 B16704.111;4\
    1417 B16704.139;41878 B16704.112;45739 B16704.140;45972 B16704.115;45972 B16704.141;46153 B167\
    04.116;44155 B16704.142;45034 B16704.119;45034 B16704.143;45099 B16704.120;45749 B16704.144;45\
    993 B16704.123;45993 B16704.145;46174 B16704.124;45749 B16704.146;45993 B16704.127;45993 B1670\
    4.147;46174 B16704.128;47255 B16704.148;47279 B16704.131;47279 B16704.149;47302 B16704.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14568 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-55661) 33554432, degreeTerms% "14568 1;1457\
    0 -1;30967 -1;33044 -2;35624 -1;39825 -1;41417 -2;41878 -1;44174 -1;45024 -2;45092 -1;4573\
    9 -1;45972 -2;46153 -1;39853 -1;41435 -2;41895 -1;45749 -1;45993 -2;46174 -1;45758 -1;4600\
    4 -2;46183 -1;47255 -1;47279 -2;47302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14570 B16704.159;30967 B16704.160;33044 B16704.105;33044 B16704.152;35624 B16704.106;39825 B16\
    704.136;41417 B16704.107;41417 B16704.137;41878 B16704.108;44174 B16704.161;45024 B16704.113;4\
    5024 B16704.154;45092 B16704.114;45739 B16704.140;45972 B16704.115;45972 B16704.141;46153 B167\
    04.116;39853 B16704.162;41435 B16704.121;41435 B16704.156;41895 B16704.122;45749 B16704.144;45\
    993 B16704.123;45993 B16704.145;46174 B16704.124;45758 B16704.163;46004 B16704.129;46004 B1670\
    4.158;46183 B16704.130;47255 B16704.148;47279 B16704.131;47279 B16704.149;47302 B16704.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-55661) 33554432, degreeTerms% "14568 1;1457\
    0 -1;30967 -1;33044 -2;35624 -1;39825 -1;41417 -2;41878 -1;44174 -1;45024 -2;45092 -1;4573\
    9 -1;45972 -2;46153 -1;39853 -1;41435 -2;41895 -1;45749 -1;45993 -2;46174 -1;45758 -1;4600\
    4 -2;46183 -1;47255 -1;47279 -2;47302 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14568 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1366309) 67108864, degreeTerms% "14568 1;14569 \
    -1;30972 -1;33054 -2;35631 -1;44155 -1;45034 -2;45099 -1;39853 -2;41435 -4;41895 -2;45749 -2;4\
    5993 -4;46174 -2;45758 -1;46004 -2;46183 -1;47255 -1;47279 -2;47302 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14569 B16704.150;30972 B16704.164;33054 B16704.117;33054 B16704.155;35631 B16704.118;44155 B16\
    704.142;45034 B16704.119;45034 B16704.143;45099 B16704.120;39853 B16704.162;41435 B16704.121;4\
    1435 B16704.156;41895 B16704.122;45749 B16704.144;45993 B16704.123;45993 B16704.145;46174 B167\
    04.124;39853 B16704.165;41435 B16704.125;41435 B16704.157;41895 B16704.126;45749 B16704.146;45\
    993 B16704.127;45993 B16704.147;46174 B16704.128;45758 B16704.163;46004 B16704.129;46004 B1670\
    4.158;46183 B16704.130;47255 B16704.148;47279 B16704.131;47279 B16704.149;47302 B16704.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14573 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-173335) 67108864, degreeTerms% "14573 1;14576 -\
    1;24441 -1;25610 -1;33024 -1;35617 -2;33041 -1;41418 -1;41879 -1;33046 -1;35626 -2;41419 -1;41\
    881 -2;45025 -1;45093 -2;45973 -1;46155 -2;33053 -1;45033 -1;41433 -1;45992 -1;41436 -1;41896 \
    -1;45995 -1;46176 -2;46003 -1;47280 -1;47303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14576 B16704.175;24441 B16704.101;25610 B16704.102;33024 B16704.103;35617 B16704.104;33041 B16\
    704.105;35617 B16704.176;41418 B16704.107;41879 B16704.108;33046 B16704.109;35626 B16704.110;4\
    1419 B16704.111;41881 B16704.112;45025 B16704.113;45093 B16704.114;45973 B16704.115;46155 B167\
    04.116;33053 B16704.117;35626 B16704.177;45033 B16704.119;45093 B16704.178;41433 B16704.121;41\
    881 B16704.179;45992 B16704.123;46155 B16704.180;41436 B16704.125;41896 B16704.126;45995 B1670\
    4.127;46176 B16704.128;46003 B16704.129;46176 B16704.181;47280 B16704.131;47303 B16704.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14573 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-173335) 67108864, degreeTerms% "14573 1;14576 -\
    1;24441 -1;25610 -1;33041 -1;35617 -2;33024 -1;41418 -1;41879 -1;33053 -1;35626 -2;41433 -1;41\
    881 -2;45033 -1;45093 -2;45992 -1;46155 -2;33046 -1;45025 -1;41419 -1;45973 -1;41436 -1;41896 \
    -1;46003 -1;46176 -2;45995 -1;47280 -1;47303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14576 B16704.175;24441 B16704.101;25610 B16704.102;33024 B16704.103;35617 B16704.104;33041 B16\
    704.105;35617 B16704.176;41418 B16704.107;41879 B16704.108;33046 B16704.109;35626 B16704.110;4\
    1419 B16704.111;41881 B16704.112;45025 B16704.113;45093 B16704.114;45973 B16704.115;46155 B167\
    04.116;33053 B16704.117;35626 B16704.177;45033 B16704.119;45093 B16704.178;41433 B16704.121;41\
    881 B16704.179;45992 B16704.123;46155 B16704.180;41436 B16704.125;41896 B16704.126;45995 B1670\
    4.127;46176 B16704.128;46003 B16704.129;46176 B16704.181;47280 B16704.131;47303 B16704.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14573 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1012441) 67108864, degreeTerms% "14573 1;14575 \
    -1;30946 -1;33024 -1;33041 -1;35617 -1;39829 -1;41418 -2;41879 -1;39835 -1;41419 -1;41433 -1;4\
    1881 -1;45740 -2;45973 -2;45992 -2;46155 -2;44162 -1;45033 -1;45025 -1;45093 -1;45751 -1;4599\
    5 -1;46003 -1;46176 -1;47256 -1;47280 -2;47303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14575 B16704.175;30946 B16704.134;33024 B16704.103;33041 B16704.135;35617 B16704.104;39829 B16\
    704.136;41418 B16704.107;41418 B16704.182;41879 B16704.108;39835 B16704.138;41419 B16704.111;4\
    1433 B16704.139;41881 B16704.112;45740 B16704.140;45973 B16704.115;45992 B16704.141;46155 B167\
    04.116;44162 B16704.142;45033 B16704.119;45025 B16704.143;45093 B16704.178;45740 B16704.183;45\
    992 B16704.123;45973 B16704.145;46155 B16704.180;45751 B16704.146;45995 B16704.127;46003 B1670\
    4.147;46176 B16704.128;47256 B16704.148;47280 B16704.131;47280 B16704.184;47303 B16704.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14573 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1012441) 67108864, degreeTerms% "14573 1;14575 \
    -1;30946 -1;33041 -1;33024 -1;35617 -1;39829 -1;41418 -2;41879 -1;44162 -1;45025 -1;45033 -1;4\
    5093 -1;45740 -2;45973 -2;45992 -2;46155 -2;39835 -1;41433 -1;41419 -1;41881 -1;45751 -1;4600\
    3 -1;45995 -1;46176 -1;47256 -1;47280 -2;47303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14575 B16704.175;30946 B16704.134;33024 B16704.103;33041 B16704.135;35617 B16704.104;39829 B16\
    704.136;41418 B16704.107;41418 B16704.182;41879 B16704.108;39835 B16704.138;41419 B16704.111;4\
    1433 B16704.139;41881 B16704.112;45740 B16704.140;45973 B16704.115;45992 B16704.141;46155 B167\
    04.116;44162 B16704.142;45033 B16704.119;45025 B16704.143;45093 B16704.178;45740 B16704.183;45\
    992 B16704.123;45973 B16704.145;46155 B16704.180;45751 B16704.146;45995 B16704.127;46003 B1670\
    4.147;46176 B16704.128;47256 B16704.148;47280 B16704.131;47280 B16704.184;47303 B16704.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14573 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-399803) 67108864, degreeTerms% "14573 1;14574 -\
    1;30969 -1;33046 -1;33053 -1;35626 -1;39835 -1;41419 -1;41433 -1;41881 -1;44162 -1;45025 -1;45\
    033 -1;45093 -1;45740 -1;45973 -1;45992 -1;46155 -1;39854 -1;41436 -2;41896 -1;45751 -2;45995 \
    -2;46003 -2;46176 -2;47256 -1;47280 -2;47303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14574 B16704.175;30969 B16704.173;33046 B16704.109;33053 B16704.153;35626 B16704.110;39835 B16\
    704.138;41419 B16704.111;41433 B16704.139;41881 B16704.112;44162 B16704.185;45025 B16704.113;4\
    5033 B16704.154;45093 B16704.114;45740 B16704.140;45973 B16704.115;45992 B16704.141;46155 B167\
    04.116;39854 B16704.165;41436 B16704.125;41436 B16704.174;41896 B16704.126;45751 B16704.146;45\
    995 B16704.127;46003 B16704.147;46176 B16704.128;45751 B16704.186;46003 B16704.129;45995 B1670\
    4.158;46176 B16704.181;47256 B16704.148;47280 B16704.131;47280 B16704.184;47303 B16704.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14573 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-399803) 67108864, degreeTerms% "14573 1;14574 -\
    1;30969 -1;33053 -1;33046 -1;35626 -1;44162 -1;45033 -1;45025 -1;45093 -1;39835 -1;41433 -1;41\
    419 -1;41881 -1;45740 -1;45992 -1;45973 -1;46155 -1;39854 -1;41436 -2;41896 -1;45751 -2;45995 \
    -2;46003 -2;46176 -2;47256 -1;47280 -2;47303 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14574 B16704.175;30969 B16704.173;33046 B16704.109;33053 B16704.153;35626 B16704.110;39835 B16\
    704.138;41419 B16704.111;41433 B16704.139;41881 B16704.112;44162 B16704.185;45025 B16704.113;4\
    5033 B16704.154;45093 B16704.114;45740 B16704.140;45973 B16704.115;45992 B16704.141;46155 B167\
    04.116;39854 B16704.165;41436 B16704.125;41436 B16704.174;41896 B16704.126;45751 B16704.146;45\
    995 B16704.127;46003 B16704.147;46176 B16704.128;45751 B16704.186;46003 B16704.129;45995 B1670\
    4.158;46176 B16704.181;47256 B16704.148;47280 B16704.131;47280 B16704.184;47303 B16704.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14577 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-898033) 67108864, degreeTerms% "14577 1;14580 \
    -1;24442 -1;25611 -1;33025 -1;35618 -2;33045 -2;35625 -2;41420 -2;41882 -4;45026 -1;45094 -1;4\
    5974 -1;46156 -2;33050 -1;45035 -1;45100 -1;41434 -2;45994 -2;46175 -2;46002 -1;47281 -1;4730\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14580 B16704.187;24442 B16704.101;25611 B16704.102;33025 B16704.103;35618 B16704.104;33045 B16\
    704.105;35625 B16704.106;41420 B16704.107;41882 B16704.108;33045 B16704.109;35625 B16704.110;4\
    1420 B16704.111;41882 B16704.112;45026 B16704.113;45094 B16704.114;45974 B16704.115;46156 B167\
    04.116;33050 B16704.117;35618 B16704.177;45035 B16704.119;45100 B16704.120;41434 B16704.121;41\
    882 B16704.188;45994 B16704.123;46175 B16704.124;41434 B16704.125;41882 B16704.189;45994 B1670\
    4.127;46175 B16704.128;46002 B16704.129;46156 B16704.181;47281 B16704.131;47304 B16704.132"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14577 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-898033) 67108864, degreeTerms% "14577 1;14580 \
    -1;24442 -1;25611 -1;33050 -1;35618 -2;33045 -2;35625 -2;41434 -2;41882 -4;45026 -1;45094 -1;4\
    6002 -1;46156 -2;33025 -1;45035 -1;45100 -1;41420 -2;45994 -2;46175 -2;45974 -1;47281 -1;4730\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14580 B16704.187;24442 B16704.101;25611 B16704.102;33025 B16704.103;35618 B16704.104;33045 B16\
    704.105;35625 B16704.106;41420 B16704.107;41882 B16704.108;33045 B16704.109;35625 B16704.110;4\
    1420 B16704.111;41882 B16704.112;45026 B16704.113;45094 B16704.114;45974 B16704.115;46156 B167\
    04.116;33050 B16704.117;35618 B16704.177;45035 B16704.119;45100 B16704.120;41434 B16704.121;41\
    882 B16704.188;45994 B16704.123;46175 B16704.124;41434 B16704.125;41882 B16704.189;45994 B1670\
    4.127;46175 B16704.128;46002 B16704.129;46156 B16704.181;47281 B16704.131;47304 B16704.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14577 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-81631) 4194304, degreeTerms% "14577 1;1457\
    8 -1;30947 -1;33025 -1;33050 -1;35618 -1;39836 -2;41420 -2;41434 -2;41882 -2;45741 -1;4597\
    4 -1;46002 -1;46156 -1;44158 -1;45035 -2;45100 -1;45750 -2;45994 -4;46175 -2;47257 -1;4728\
    1 -2;47304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14578 B16704.187;30947 B16704.134;33025 B16704.103;33050 B16704.135;35618 B16704.104;39836 B16\
    704.136;41420 B16704.107;41434 B16704.182;41882 B16704.108;39836 B16704.138;41420 B16704.111;4\
    1434 B16704.190;41882 B16704.112;45741 B16704.140;45974 B16704.115;46002 B16704.141;46156 B167\
    04.116;44158 B16704.142;45035 B16704.119;45035 B16704.191;45100 B16704.120;45750 B16704.144;45\
    994 B16704.123;45994 B16704.192;46175 B16704.124;45750 B16704.146;45994 B16704.127;45994 B1670\
    4.193;46175 B16704.128;47257 B16704.148;47281 B16704.131;47281 B16704.194;47304 B16704.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14577 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1506487) 67108864, degreeTerms% "14577 1;1\
    4579 -1;30968 -1;33045 -2;35625 -1;39836 -2;41420 -2;41434 -2;41882 -2;44175 -1;45026 -2;4\
    5094 -1;45741 -2;45974 -2;46002 -2;46156 -2;45750 -1;45994 -2;46175 -1;47257 -1;47281 -2;4\
    7304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14579 B16704.159;30968 B16704.160;33045 B16704.105;33045 B16704.195;35625 B16704.106;39836 B16\
    704.136;41420 B16704.107;41434 B16704.182;41882 B16704.108;44175 B16704.161;45026 B16704.113;4\
    5026 B16704.196;45094 B16704.114;45741 B16704.140;45974 B16704.115;46002 B16704.141;46156 B167\
    04.116;39836 B16704.197;41434 B16704.121;41420 B16704.171;41882 B16704.188;45750 B16704.144;45\
    994 B16704.123;45994 B16704.192;46175 B16704.124;45741 B16704.186;46002 B16704.129;45974 B1670\
    4.158;46156 B16704.181;47257 B16704.148;47281 B16704.131;47281 B16704.194;47304 B16704.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1506487) 67108864, degreeTerms% "14577 1;1\
    4579 -1;30968 -1;33045 -2;35625 -1;39836 -2;41420 -2;41434 -2;41882 -2;44175 -1;45026 -2;4\
    5094 -1;45741 -2;45974 -2;46002 -2;46156 -2;45750 -1;45994 -2;46175 -1;47257 -1;47281 -2;4\
    7304 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14577 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-81631) 4194304, degreeTerms% "14577 1;1457\
    8 -1;30947 -1;33050 -1;33025 -1;35618 -1;44158 -1;45035 -2;45100 -1;39836 -2;41434 -2;4142\
    0 -2;41882 -2;45750 -2;45994 -4;46175 -2;45741 -1;46002 -1;45974 -1;46156 -1;47257 -1;4728\
    1 -2;47304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14578 B16704.187;30947 B16704.134;33025 B16704.103;33050 B16704.135;35618 B16704.104;39836 B16\
    704.136;41420 B16704.107;41434 B16704.182;41882 B16704.108;39836 B16704.138;41420 B16704.111;4\
    1434 B16704.190;41882 B16704.112;45741 B16704.140;45974 B16704.115;46002 B16704.141;46156 B167\
    04.116;44158 B16704.142;45035 B16704.119;45035 B16704.191;45100 B16704.120;45750 B16704.144;45\
    994 B16704.123;45994 B16704.192;46175 B16704.124;45750 B16704.146;45994 B16704.127;45994 B1670\
    4.193;46175 B16704.128;47257 B16704.148;47281 B16704.131;47281 B16704.194;47304 B16704.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16816


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14581 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1452981) 67108864, degreeTerms% "14581 1;14586 \
    -1;24443 -1;25613 -1;33022 -1;35619 -1;33047 -2;35628 -2;41422 -2;41884 -2;45027 -1;45095 -1;4\
    5976 -1;46158 -1;33051 -1;35633 -1;45037 -1;45102 -1;41440 -2;41900 -2;46000 -2;46181 -2;4600\
    6 -1;46185 -1;47282 -1;47305 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14586 B16704.150;24443 B16704.101;25613 B16704.102;33022 B16704.103;35619 B16704.104;33047 B16\
    704.105;35628 B16704.106;41422 B16704.107;41884 B16704.108;33047 B16704.109;35628 B16704.110;4\
    1422 B16704.111;41884 B16704.112;45027 B16704.113;45095 B16704.114;45976 B16704.115;46158 B167\
    04.116;33051 B16704.117;35633 B16704.118;45037 B16704.119;45102 B16704.120;41440 B16704.121;41\
    900 B16704.122;46000 B16704.123;46181 B16704.124;41440 B16704.125;41900 B16704.126;46000 B1670\
    4.127;46181 B16704.128;46006 B16704.129;46185 B16704.130;47282 B16704.131;47305 B16704.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14581 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-586019) 33554432, degreeTerms% "14581 1;14585 -\
    1;24451 -1;25613 -1;33064 -1;35619 -1;33081 -2;35628 -2;41446 -2;41884 -2;45049 -1;45095 -1;46\
    013 -1;46158 -1;33072 -1;35633 -1;45055 -1;45102 -1;41454 -2;41900 -2;46023 -2;46181 -2;46026 \
    -1;46185 -1;47290 -1;47305 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14585 B16704.150;24451 B16704.151;25613 B16704.102;33064 B16704.135;35619 B16704.104;33081 B16\
    704.152;35628 B16704.106;41446 B16704.137;41884 B16704.108;33081 B16704.153;35628 B16704.110;4\
    1446 B16704.139;41884 B16704.112;45049 B16704.154;45095 B16704.114;46013 B16704.141;46158 B167\
    04.116;33072 B16704.155;35633 B16704.118;45055 B16704.143;45102 B16704.120;41454 B16704.156;41\
    900 B16704.122;46023 B16704.145;46181 B16704.124;41454 B16704.157;41900 B16704.126;46023 B1670\
    4.147;46181 B16704.128;46026 B16704.158;46185 B16704.130;47290 B16704.149;47305 B16704.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14581 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-161907) 8388608, degreeTerms% "14581 1;1458\
    4 -1;30941 -1;33022 -1;33064 -1;35619 -1;39826 -2;41422 -2;41446 -2;41884 -2;45743 -1;4597\
    6 -1;46013 -1;46158 -1;44149 -1;45037 -1;45055 -1;45102 -1;45756 -2;46000 -2;46023 -2;4618\
    1 -2;47261 -1;47282 -1;47290 -1;47305 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14584 B16704.150;30941 B16704.134;33022 B16704.103;33064 B16704.135;35619 B16704.104;39826 B16\
    704.136;41422 B16704.107;41446 B16704.137;41884 B16704.108;39826 B16704.138;41422 B16704.111;4\
    1446 B16704.139;41884 B16704.112;45743 B16704.140;45976 B16704.115;46013 B16704.141;46158 B167\
    04.116;44149 B16704.142;45037 B16704.119;45055 B16704.143;45102 B16704.120;45756 B16704.144;46\
    000 B16704.123;46023 B16704.145;46181 B16704.124;45756 B16704.146;46000 B16704.127;46023 B1670\
    4.147;46181 B16704.128;47261 B16704.148;47282 B16704.131;47290 B16704.149;47305 B16704.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14581 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-478351) 33554432, degreeTerms% "14581 1;14583 -\
    1;30970 -1;33047 -1;33081 -1;35628 -1;39826 -1;41422 -1;41446 -1;41884 -1;44176 -1;45027 -1;45\
    049 -1;45095 -1;45743 -1;45976 -1;46013 -1;46158 -1;39843 -1;41440 -1;41454 -1;41900 -1;45756 \
    -1;46000 -1;46023 -1;46181 -1;45760 -1;46006 -1;46026 -1;46185 -1;47261 -1;47282 -1;47290 -1;4\
    7305 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14583 B16704.159;30970 B16704.160;33047 B16704.105;33081 B16704.152;35628 B16704.106;39826 B16\
    704.136;41422 B16704.107;41446 B16704.137;41884 B16704.108;44176 B16704.161;45027 B16704.113;4\
    5049 B16704.154;45095 B16704.114;45743 B16704.140;45976 B16704.115;46013 B16704.141;46158 B167\
    04.116;39843 B16704.170;41440 B16704.121;41454 B16704.156;41900 B16704.122;45756 B16704.144;46\
    000 B16704.123;46023 B16704.145;46181 B16704.124;45760 B16704.163;46006 B16704.129;46026 B1670\
    4.158;46185 B16704.130;47261 B16704.148;47282 B16704.131;47290 B16704.149;47305 B16704.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-478351) 33554432, degreeTerms% "14581 1;14583 -\
    1;30970 -1;33047 -1;33081 -1;35628 -1;39826 -1;41422 -1;41446 -1;41884 -1;44176 -1;45027 -1;45\
    049 -1;45095 -1;45743 -1;45976 -1;46013 -1;46158 -1;39843 -1;41440 -1;41454 -1;41900 -1;45756 \
    -1;46000 -1;46023 -1;46181 -1;45760 -1;46006 -1;46026 -1;46185 -1;47261 -1;47282 -1;47290 -1;4\
    7305 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14581 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-312249) 16777216, degreeTerms% "14581 1;14582 -\
    1;30953 -1;33051 -1;33072 -1;35633 -1;44149 -1;45037 -1;45055 -1;45102 -1;39843 -2;41440 -2;41\
    454 -2;41900 -2;45756 -2;46000 -2;46023 -2;46181 -2;45760 -1;46006 -1;46026 -1;46185 -1;47261 \
    -1;47282 -1;47290 -1;47305 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14582 B16704.150;30953 B16704.164;33051 B16704.117;33072 B16704.155;35633 B16704.118;44149 B16\
    704.142;45037 B16704.119;45055 B16704.143;45102 B16704.120;39843 B16704.170;41440 B16704.121;4\
    1454 B16704.156;41900 B16704.122;45756 B16704.144;46000 B16704.123;46023 B16704.145;46181 B167\
    04.124;39843 B16704.198;41440 B16704.125;41454 B16704.157;41900 B16704.126;45756 B16704.146;46\
    000 B16704.127;46023 B16704.147;46181 B16704.128;45760 B16704.163;46006 B16704.129;46026 B1670\
    4.158;46185 B16704.130;47261 B16704.148;47282 B16704.131;47290 B16704.149;47305 B16704.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14587 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-941349) 67108864, degreeTerms% "14587 1;14592 -\
    1;24444 -1;25614 -1;33026 -1;35620 -1;33042 -2;35627 -2;41424 -2;41886 -2;45028 -1;45096 -1;45\
    978 -1;46160 -1;33055 -1;35635 -1;45036 -1;45101 -1;41438 -2;41898 -2;45997 -2;46178 -2;46008 \
    -1;46187 -1;47283 -1;47306 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14592 B16704.150;24444 B16704.101;25614 B16704.102;33026 B16704.103;35620 B16704.104;33042 B16\
    704.105;35627 B16704.106;41424 B16704.107;41886 B16704.108;33042 B16704.109;35627 B16704.110;4\
    1424 B16704.111;41886 B16704.112;45028 B16704.113;45096 B16704.114;45978 B16704.115;46160 B167\
    04.116;33055 B16704.117;35635 B16704.118;45036 B16704.119;45101 B16704.120;41438 B16704.121;41\
    898 B16704.122;45997 B16704.123;46178 B16704.124;41438 B16704.125;41898 B16704.126;45997 B1670\
    4.127;46178 B16704.128;46008 B16704.129;46187 B16704.130;47283 B16704.131;47306 B16704.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14587 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1114457) 67108864, degreeTerms% "14587 1;14591 \
    -1;24452 -1;25614 -1;33068 -1;35620 -1;33071 -2;35627 -2;41448 -2;41886 -2;45050 -1;45096 -1;4\
    6015 -1;46160 -1;33083 -1;35635 -1;45054 -1;45101 -1;41452 -2;41898 -2;46020 -2;46178 -2;4602\
    8 -1;46187 -1;47291 -1;47306 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14591 B16704.150;24452 B16704.151;25614 B16704.102;33068 B16704.135;35620 B16704.104;33071 B16\
    704.152;35627 B16704.106;41448 B16704.137;41886 B16704.108;33071 B16704.153;35627 B16704.110;4\
    1448 B16704.139;41886 B16704.112;45050 B16704.154;45096 B16704.114;46015 B16704.141;46160 B167\
    04.116;33083 B16704.155;35635 B16704.118;45054 B16704.143;45101 B16704.120;41452 B16704.156;41\
    898 B16704.122;46020 B16704.145;46178 B16704.124;41452 B16704.157;41898 B16704.126;46020 B1670\
    4.147;46178 B16704.128;46028 B16704.158;46187 B16704.130;47291 B16704.149;47306 B16704.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14587 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-424267) 33554432, degreeTerms% "14587 1;14590 -\
    1;30948 -1;33026 -1;33068 -1;35620 -1;39830 -2;41424 -2;41448 -2;41886 -2;45745 -1;45978 -1;46\
    015 -1;46160 -1;44163 -1;45036 -1;45054 -1;45101 -1;45753 -2;45997 -2;46020 -2;46178 -2;47262 \
    -1;47283 -1;47291 -1;47306 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14590 B16704.150;30948 B16704.134;33026 B16704.103;33068 B16704.135;35620 B16704.104;39830 B16\
    704.136;41424 B16704.107;41448 B16704.137;41886 B16704.108;39830 B16704.138;41424 B16704.111;4\
    1448 B16704.139;41886 B16704.112;45745 B16704.140;45978 B16704.115;46015 B16704.141;46160 B167\
    04.116;44163 B16704.142;45036 B16704.119;45054 B16704.143;45101 B16704.120;45753 B16704.144;45\
    997 B16704.123;46020 B16704.145;46178 B16704.124;45753 B16704.146;45997 B16704.127;46020 B1670\
    4.147;46178 B16704.128;47262 B16704.148;47283 B16704.131;47291 B16704.149;47306 B16704.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14587 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-578563) 33554432, degreeTerms% "14587 1;14589 -\
    1;30952 -1;33042 -1;33071 -1;35627 -1;39830 -1;41424 -1;41448 -1;41886 -1;44152 -1;45028 -1;45\
    050 -1;45096 -1;45745 -1;45978 -1;46015 -1;46160 -1;39842 -1;41438 -1;41452 -1;41898 -1;45753 \
    -1;45997 -1;46020 -1;46178 -1;45762 -1;46008 -1;46028 -1;46187 -1;47262 -1;47283 -1;47291 -1;4\
    7306 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14589 B16704.159;30952 B16704.160;33042 B16704.105;33071 B16704.152;35627 B16704.106;39830 B16\
    704.136;41424 B16704.107;41448 B16704.137;41886 B16704.108;44152 B16704.161;45028 B16704.113;4\
    5050 B16704.154;45096 B16704.114;45745 B16704.140;45978 B16704.115;46015 B16704.141;46160 B167\
    04.116;39842 B16704.162;41438 B16704.121;41452 B16704.156;41898 B16704.122;45753 B16704.144;45\
    997 B16704.123;46020 B16704.145;46178 B16704.124;45762 B16704.163;46008 B16704.129;46028 B1670\
    4.158;46187 B16704.130;47262 B16704.148;47283 B16704.131;47291 B16704.149;47306 B16704.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-578563) 33554432, degreeTerms% "14587 1;14\
    589 -1;30952 -1;33042 -1;33071 -1;35627 -1;39830 -1;41424 -1;41448 -1;41886 -1;44152 -1;45\
    028 -1;45050 -1;45096 -1;45745 -1;45978 -1;46015 -1;46160 -1;39842 -1;41438 -1;41452 -1;41\
    898 -1;45753 -1;45997 -1;46020 -1;46178 -1;45762 -1;46008 -1;46028 -1;46187 -1;47262 -1;47\
    283 -1;47291 -1;47306 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14587 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-488397) 33554432, degreeTerms% "14587 1;14588 \
    -1;30973 -1;33055 -1;33083 -1;35635 -1;44163 -1;45036 -1;45054 -1;45101 -1;39842 -2;41438 -2;4\
    1452 -2;41898 -2;45753 -2;45997 -2;46020 -2;46178 -2;45762 -1;46008 -1;46028 -1;46187 -1;4726\
    2 -1;47283 -1;47291 -1;47306 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14588 B16704.150;30973 B16704.164;33055 B16704.117;33083 B16704.155;35635 B16704.118;44163 B16\
    704.142;45036 B16704.119;45054 B16704.143;45101 B16704.120;39842 B16704.162;41438 B16704.121;4\
    1452 B16704.156;41898 B16704.122;45753 B16704.144;45997 B16704.123;46020 B16704.145;46178 B167\
    04.124;39842 B16704.165;41438 B16704.125;41452 B16704.157;41898 B16704.126;45753 B16704.146;45\
    997 B16704.127;46020 B16704.147;46178 B16704.128;45762 B16704.163;46008 B16704.129;46028 B1670\
    4.158;46187 B16704.130;47262 B16704.148;47283 B16704.131;47291 B16704.149;47306 B16704.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14593 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-15139) 1048576, degreeTerms% "14593 1;1459\
    6 -1;24453 -1;25618 -1;33069 -2;35636 -2;33084 -2;35639 -2;41459 -4;41905 -4;45058 -1;4510\
    4 -1;46033 -2;46192 -2;45061 -1;45106 -1;46039 -2;46198 -2;47292 -1;47307 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14596 B16704.100;24453 B16704.101;25618 B16704.102;33069 B16704.103;35636 B16704.104;33084 B16\
    704.105;35639 B16704.106;41459 B16704.107;41905 B16704.108;33084 B16704.109;35639 B16704.110;4\
    1459 B16704.111;41905 B16704.112;45058 B16704.113;45104 B16704.114;46033 B16704.115;46192 B167\
    04.116;33069 B16704.117;35636 B16704.118;45061 B16704.119;45106 B16704.120;41459 B16704.166;41\
    905 B16704.167;46039 B16704.123;46198 B16704.124;41459 B16704.168;41905 B16704.169;46039 B1670\
    4.127;46198 B16704.128;46033 B16704.129;46192 B16704.130;47292 B16704.131;47307 B16704.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-15139) 1048576, degreeTerms% "14593 1;1459\
    6 -1;24453 -1;25618 -1;33069 -2;35636 -2;33084 -2;35639 -2;41459 -4;41905 -4;45058 -1;4510\
    4 -1;46033 -2;46192 -2;45061 -1;45106 -1;46039 -2;46198 -2;47292 -1;47307 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14593 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-939933) 67108864, degreeTerms% "14593 1;14594 \
    -1;30949 -1;33069 -2;35636 -1;39837 -2;41459 -4;41905 -2;45767 -1;46033 -2;46192 -1;44148 -1;4\
    5061 -2;45106 -1;45773 -2;46039 -4;46198 -2;47268 -1;47292 -2;47307 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14594 B16704.133;30949 B16704.134;33069 B16704.103;33069 B16704.135;35636 B16704.104;39837 B16\
    704.136;41459 B16704.107;41459 B16704.137;41905 B16704.108;39837 B16704.138;41459 B16704.111;4\
    1459 B16704.139;41905 B16704.112;45767 B16704.140;46033 B16704.115;46033 B16704.141;46192 B167\
    04.116;44148 B16704.142;45061 B16704.119;45061 B16704.143;45106 B16704.120;45773 B16704.144;46\
    039 B16704.123;46039 B16704.145;46198 B16704.124;45773 B16704.146;46039 B16704.127;46039 B1670\
    4.147;46198 B16704.128;47268 B16704.148;47292 B16704.131;47292 B16704.149;47307 B16704.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14593 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-155919) 67108864, degreeTerms% "14593 1;14595 \
    -1;30974 -1;33084 -2;35639 -1;39837 -2;41459 -4;41905 -2;44177 -1;45058 -2;45104 -1;45767 -2;4\
    6033 -4;46192 -2;45773 -1;46039 -2;46198 -1;47268 -1;47292 -2;47307 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14595 B16704.159;30974 B16704.160;33084 B16704.105;33084 B16704.152;35639 B16704.106;39837 B16\
    704.136;41459 B16704.107;41459 B16704.137;41905 B16704.108;44177 B16704.161;45058 B16704.113;4\
    5058 B16704.154;45104 B16704.114;45767 B16704.140;46033 B16704.115;46033 B16704.141;46192 B167\
    04.116;39837 B16704.170;41459 B16704.166;41459 B16704.171;41905 B16704.167;45773 B16704.144;46\
    039 B16704.123;46039 B16704.145;46198 B16704.124;45767 B16704.163;46033 B16704.129;46033 B1670\
    4.158;46192 B16704.130;47268 B16704.148;47292 B16704.131;47292 B16704.149;47307 B16704.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16816
end
end

/- ENReplay.Batches.Degree.B0263 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16832


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14593 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-155919) 67108864, degreeTerms% "14593 1;14595 -\
    1;30974 -1;33084 -2;35639 -1;39837 -2;41459 -4;41905 -2;44177 -1;45058 -2;45104 -1;45767 -2;46\
    033 -4;46192 -2;45773 -1;46039 -2;46198 -1;47268 -1;47292 -2;47307 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14595 B16704.159;30974 B16704.160;33084 B16704.105;33084 B16704.152;35639 B16704.106;39837 B16\
    704.136;41459 B16704.107;41459 B16704.137;41905 B16704.108;44177 B16704.161;45058 B16704.113;4\
    5058 B16704.154;45104 B16704.114;45767 B16704.140;46033 B16704.115;46033 B16704.141;46192 B167\
    04.116;39837 B16704.170;41459 B16704.166;41459 B16704.171;41905 B16704.167;45773 B16704.144;46\
    039 B16704.123;46039 B16704.145;46198 B16704.124;45767 B16704.163;46033 B16704.129;46033 B1670\
    4.158;46192 B16704.130;47268 B16704.148;47292 B16704.131;47292 B16704.149;47307 B16704.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14593 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-939933) 67108864, degreeTerms% "14593 1;14594 -\
    1;30949 -1;33069 -2;35636 -1;44148 -1;45061 -2;45106 -1;39837 -2;41459 -4;41905 -2;45773 -2;46\
    039 -4;46198 -2;45767 -1;46033 -2;46192 -1;47268 -1;47292 -2;47307 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14594 B16704.133;30949 B16704.134;33069 B16704.103;33069 B16704.135;35636 B16704.104;39837 B16\
    704.136;41459 B16704.107;41459 B16704.137;41905 B16704.108;39837 B16704.138;41459 B16704.111;4\
    1459 B16704.139;41905 B16704.112;45767 B16704.140;46033 B16704.115;46033 B16704.141;46192 B167\
    04.116;44148 B16704.142;45061 B16704.119;45061 B16704.143;45106 B16704.120;45773 B16704.144;46\
    039 B16704.123;46039 B16704.145;46198 B16704.124;45773 B16704.146;46039 B16704.127;46039 B1670\
    4.147;46198 B16704.128;47268 B16704.148;47292 B16704.131;47292 B16704.149;47307 B16704.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14597 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-830973) 67108864, degreeTerms% "14597 1;14599 -\
    1;24454 -1;25619 -1;33073 -4;35638 -4;41460 -4;41906 -4;45059 -2;45105 -2;46035 -4;46194 -4;47\
    293 -1;47308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14599 B16704.100;24454 B16704.101;25619 B16704.102;33073 B16704.103;35638 B16704.104;33073 B16\
    704.105;35638 B16704.106;41460 B16704.107;41906 B16704.108;33073 B16704.109;35638 B16704.110;4\
    1460 B16704.111;41906 B16704.112;45059 B16704.113;45105 B16704.114;46035 B16704.115;46194 B167\
    04.116;33073 B16704.117;35638 B16704.118;45059 B16704.119;45105 B16704.120;41460 B16704.121;41\
    906 B16704.122;46035 B16704.123;46194 B16704.124;41460 B16704.125;41906 B16704.126;46035 B1670\
    4.127;46194 B16704.128;46035 B16704.129;46194 B16704.130;47293 B16704.131;47308 B16704.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-830973) 67108864, degreeTerms% "14597 1;14599 -\
    1;24454 -1;25619 -1;33073 -4;35638 -4;41460 -4;41906 -4;45059 -2;45105 -2;46035 -4;46194 -4;47\
    293 -1;47308 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14597 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-188965) 16777216, degreeTerms% "14597 1;14598 -\
    1;30954 -1;33073 -2;35638 -1;39839 -2;41460 -4;41906 -2;45769 -3;46035 -6;46194 -3;44153 -1;45\
    059 -2;45105 -1;47269 -1;47293 -2;47308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14598 B16704.133;30954 B16704.134;33073 B16704.103;33073 B16704.135;35638 B16704.104;39839 B16\
    704.136;41460 B16704.107;41460 B16704.137;41906 B16704.108;39839 B16704.138;41460 B16704.111;4\
    1460 B16704.139;41906 B16704.112;45769 B16704.140;46035 B16704.115;46035 B16704.141;46194 B167\
    04.116;44153 B16704.142;45059 B16704.119;45059 B16704.143;45105 B16704.120;45769 B16704.144;46\
    035 B16704.123;46035 B16704.145;46194 B16704.124;45769 B16704.146;46035 B16704.127;46035 B1670\
    4.147;46194 B16704.128;47269 B16704.148;47293 B16704.131;47293 B16704.149;47308 B16704.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14597 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-188965) 16777216, degreeTerms% "14597 1;14598 -\
    1;30954 -1;33073 -2;35638 -1;39839 -2;41460 -4;41906 -2;44153 -1;45059 -2;45105 -1;45769 -3;46\
    035 -6;46194 -3;47269 -1;47293 -2;47308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14598 B16704.133;30954 B16704.134;33073 B16704.103;33073 B16704.135;35638 B16704.104;39839 B16\
    704.136;41460 B16704.107;41460 B16704.137;41906 B16704.108;39839 B16704.138;41460 B16704.111;4\
    1460 B16704.139;41906 B16704.112;45769 B16704.140;46035 B16704.115;46035 B16704.141;46194 B167\
    04.116;44153 B16704.142;45059 B16704.119;45059 B16704.143;45105 B16704.120;45769 B16704.144;46\
    035 B16704.123;46035 B16704.145;46194 B16704.124;45769 B16704.146;46035 B16704.127;46035 B1670\
    4.147;46194 B16704.128;47269 B16704.148;47293 B16704.131;47293 B16704.149;47308 B16704.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-188965) 16777216, degreeTerms% "14597 1;14598 -\
    1;30954 -1;33073 -2;35638 -1;39839 -2;41460 -4;41906 -2;44153 -1;45059 -2;45105 -1;45769 -3;46\
    035 -6;46194 -3;47269 -1;47293 -2;47308 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14597 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-188965) 16777216, degreeTerms% "14597 1;14598 -\
    1;30954 -1;33073 -2;35638 -1;44153 -1;45059 -2;45105 -1;39839 -2;41460 -4;41906 -2;45769 -3;46\
    035 -6;46194 -3;47269 -1;47293 -2;47308 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14598 B16704.133;30954 B16704.134;33073 B16704.103;33073 B16704.135;35638 B16704.104;39839 B16\
    704.136;41460 B16704.107;41460 B16704.137;41906 B16704.108;39839 B16704.138;41460 B16704.111;4\
    1460 B16704.139;41906 B16704.112;45769 B16704.140;46035 B16704.115;46035 B16704.141;46194 B167\
    04.116;44153 B16704.142;45059 B16704.119;45059 B16704.143;45105 B16704.120;45769 B16704.144;46\
    035 B16704.123;46035 B16704.145;46194 B16704.124;45769 B16704.146;46035 B16704.127;46035 B1670\
    4.147;46194 B16704.128;47269 B16704.148;47293 B16704.131;47293 B16704.149;47308 B16704.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14600 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-513997) 33554432, degreeTerms% "14600 1;14604 -\
    1;25726 -1;29858 -1;29866 -2;36216 -2;41083 -1;42274 -1;29877 -2;41070 -2;36226 -2;42283 -2;41\
    090 -2;45686 -2;45697 -2;46508 -2;36234 -1;45706 -1;42303 -2;46531 -2;46543 -1;47324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14604 B16704.199;25726 B16704.200;29858 B16704.201;29866 B16704.202;36216 B16704.203;29866 B16\
    704.204;36216 B16704.205;41083 B16704.206;42274 B16704.207;29877 B16704.208;41070 B16704.209;3\
    6226 B16704.210;42283 B16704.211;41090 B16704.212;45686 B16704.213;45697 B16704.214;46508 B167\
    04.215;29877 B16704.216;41070 B16704.217;41090 B16704.218;45686 B16704.219;36226 B16704.220;42\
    283 B16704.221;45697 B16704.222;46508 B16704.223;36234 B16704.224;45706 B16704.225;42303 B1670\
    4.226;46531 B16704.227;42303 B16704.228;46531 B16704.229;46543 B16704.230;47324 B16704.231"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14600 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-580155) 67108864, degreeTerms% "14600 1;14603 -\
    1;27014 -1;29858 -1;33932 -2;36216 -2;41924 -1;42274 -1;38839 -2;41070 -2;41950 -2;42283 -2;45\
    309 -2;45686 -2;46394 -2;46508 -2;45336 -1;45706 -1;46408 -2;46531 -2;47309 -1;47324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14603 B16704.199;27014 B16704.232;29858 B16704.201;33932 B16704.233;36216 B16704.203;33932 B16\
    704.234;36216 B16704.205;41924 B16704.235;42274 B16704.207;38839 B16704.236;41070 B16704.209;4\
    1950 B16704.237;42283 B16704.211;45309 B16704.238;45686 B16704.213;46394 B16704.239;46508 B167\
    04.215;38839 B16704.240;41070 B16704.217;45309 B16704.241;45686 B16704.219;41950 B16704.242;42\
    283 B16704.221;46394 B16704.243;46508 B16704.223;45336 B16704.244;45706 B16704.225;46408 B1670\
    4.245;46531 B16704.227;46408 B16704.246;46531 B16704.229;47309 B16704.247;47324 B16704.231"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14600 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-374617) 33554432, degreeTerms% "14600 1;14602 \
    -1;27036 -1;29866 -1;33932 -1;36216 -1;38866 -1;41083 -1;41924 -1;42274 -1;33968 -1;36226 -1;4\
    1950 -1;42283 -1;45343 -2;45697 -2;46394 -2;46508 -2;38869 -1;41090 -1;45309 -1;45686 -1;4195\
    9 -1;42303 -1;46408 -1;46531 -1;46420 -1;46543 -1;47309 -1;47324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14602 B16704.248;27036 B16704.249;29866 B16704.202;33932 B16704.233;36216 B16704.203;38866 B16\
    704.250;41083 B16704.206;41924 B16704.235;42274 B16704.207;33968 B16704.251;36226 B16704.210;4\
    1950 B16704.237;42283 B16704.211;45343 B16704.252;45697 B16704.214;46394 B16704.239;46508 B167\
    04.215;38869 B16704.253;41090 B16704.218;45309 B16704.241;45686 B16704.219;45343 B16704.254;45\
    697 B16704.222;46394 B16704.243;46508 B16704.223;41959 B16704.255;42303 B16704.226;46408 B1670\
    4.245;46531 B16704.227;46420 B16704.256;46543 B16704.230;47309 B16704.247;47324 B16704.231"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14600 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-374617) 33554432, degreeTerms% "14600 1;14602 \
    -1;27036 -1;29866 -1;33932 -1;36216 -1;38866 -1;41083 -1;41924 -1;42274 -1;38869 -1;41090 -1;4\
    5309 -1;45686 -1;45343 -2;45697 -2;46394 -2;46508 -2;33968 -1;36226 -1;41950 -1;42283 -1;4195\
    9 -1;42303 -1;46408 -1;46531 -1;46420 -1;46543 -1;47309 -1;47324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14602 B16704.248;27036 B16704.249;29866 B16704.202;33932 B16704.233;36216 B16704.203;38866 B16\
    704.250;41083 B16704.206;41924 B16704.235;42274 B16704.207;33968 B16704.251;36226 B16704.210;4\
    1950 B16704.237;42283 B16704.211;45343 B16704.252;45697 B16704.214;46394 B16704.239;46508 B167\
    04.215;38869 B16704.253;41090 B16704.218;45309 B16704.241;45686 B16704.219;45343 B16704.254;45\
    697 B16704.222;46394 B16704.243;46508 B16704.223;41959 B16704.255;42303 B16704.226;46408 B1670\
    4.245;46531 B16704.227;46420 B16704.256;46543 B16704.230;47309 B16704.247;47324 B16704.231"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14600 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-321869) 33554432, degreeTerms% "14600 1;14601 \
    -1;27043 -1;29877 -1;38839 -1;41070 -1;33968 -1;36226 -1;41950 -1;42283 -1;38869 -1;41090 -1;4\
    5309 -1;45686 -1;45343 -1;45697 -1;46394 -1;46508 -1;33972 -1;36234 -1;45336 -1;45706 -1;4195\
    9 -2;42303 -2;46408 -2;46531 -2;46420 -1;46543 -1;47309 -1;47324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14601 B16704.248;27043 B16704.257;29877 B16704.208;38839 B16704.236;41070 B16704.209;33968 B16\
    704.251;36226 B16704.210;41950 B16704.237;42283 B16704.211;38869 B16704.258;41090 B16704.212;4\
    5309 B16704.238;45686 B16704.213;45343 B16704.252;45697 B16704.214;46394 B16704.239;46508 B167\
    04.215;33972 B16704.259;36234 B16704.224;45336 B16704.244;45706 B16704.225;41959 B16704.255;42\
    303 B16704.226;46408 B16704.245;46531 B16704.227;41959 B16704.260;42303 B16704.228;46408 B1670\
    4.246;46531 B16704.229;46420 B16704.256;46543 B16704.230;47309 B16704.247;47324 B16704.231"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14600 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-321869) 33554432, degreeTerms% "14600 1;14601 \
    -1;27043 -1;29877 -1;38839 -1;41070 -1;38869 -1;41090 -1;45309 -1;45686 -1;33968 -1;36226 -1;4\
    1950 -1;42283 -1;45343 -1;45697 -1;46394 -1;46508 -1;33972 -1;36234 -1;45336 -1;45706 -1;4195\
    9 -2;42303 -2;46408 -2;46531 -2;46420 -1;46543 -1;47309 -1;47324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14601 B16704.248;27043 B16704.257;29877 B16704.208;38839 B16704.236;41070 B16704.209;33968 B16\
    704.251;36226 B16704.210;41950 B16704.237;42283 B16704.211;38869 B16704.258;41090 B16704.212;4\
    5309 B16704.238;45686 B16704.213;45343 B16704.252;45697 B16704.214;46394 B16704.239;46508 B167\
    04.215;33972 B16704.259;36234 B16704.224;45336 B16704.244;45706 B16704.225;41959 B16704.255;42\
    303 B16704.226;46408 B16704.245;46531 B16704.227;41959 B16704.260;42303 B16704.228;46408 B1670\
    4.246;46531 B16704.229;46420 B16704.256;46543 B16704.230;47309 B16704.247;47324 B16704.231"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14605 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-318347) 33554432, degreeTerms% "14605 1;14609 \
    -1;25727 -1;29859 -2;36217 -1;29868 -2;36218 -2;41072 -2;42275 -2;41091 -1;45687 -2;46509 -1;2\
    9878 -1;41073 -2;45688 -1;36228 -2;42286 -2;45698 -2;46511 -2;42304 -1;46533 -2;47325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14609 B16704.199;25727 B16704.200;29859 B16704.201;29859 B16704.202;36217 B16704.203;29868 B16\
    704.204;36218 B16704.205;41072 B16704.206;42275 B16704.207;29868 B16704.208;41072 B16704.209;3\
    6218 B16704.210;42275 B16704.211;41091 B16704.212;45687 B16704.213;45687 B16704.214;46509 B167\
    04.215;29878 B16704.216;41073 B16704.217;41073 B16704.218;45688 B16704.219;36228 B16704.220;42\
    286 B16704.221;45698 B16704.222;46511 B16704.223;36228 B16704.224;45698 B16704.225;42286 B1670\
    4.226;46511 B16704.227;42304 B16704.228;46533 B16704.229;46533 B16704.230;47325 B16704.231"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14605 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (72565) 67108864, degreeTerms% "14605 1;1460\
    8 -1;27017 -1;29859 -1;33936 -1;36217 -1;33940 -1;36218 -1;41927 -2;42275 -2;38845 -1;4107\
    2 -1;45317 -1;45687 -1;46395 -1;46509 -1;38846 -1;41073 -1;45312 -1;45688 -1;41952 -1;4228\
    6 -1;46396 -2;46511 -2;45338 -1;45698 -1;46410 -1;46533 -1;47310 -1;47325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14608 B16704.261;27017 B16704.232;29859 B16704.201;33936 B16704.233;36217 B16704.203;33940 B16\
    704.234;36218 B16704.205;41927 B16704.235;42275 B16704.207;38845 B16704.236;41072 B16704.209;4\
    1927 B16704.237;42275 B16704.211;45317 B16704.238;45687 B16704.213;46395 B16704.239;46509 B167\
    04.215;38846 B16704.240;41073 B16704.217;45312 B16704.241;45688 B16704.219;41952 B16704.242;42\
    286 B16704.221;46396 B16704.243;46511 B16704.223;45338 B16704.244;45698 B16704.225;46396 B1670\
    4.245;46511 B16704.227;46410 B16704.246;46533 B16704.229;47310 B16704.247;47325 B16704.231"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16848


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14605 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (72565) 67108864, degreeTerms% "14605 1;1460\
    8 -1;27017 -1;29859 -1;33936 -1;36217 -1;38845 -1;41072 -1;41927 -2;42275 -2;33940 -1;3621\
    8 -1;45317 -1;45687 -1;46395 -1;46509 -1;38846 -1;41073 -1;45312 -1;45688 -1;45338 -1;4569\
    8 -1;46396 -2;46511 -2;41952 -1;42286 -1;46410 -1;46533 -1;47310 -1;47325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14608 B16704.261;27017 B16704.232;29859 B16704.201;33936 B16704.233;36217 B16704.203;33940 B16\
    704.234;36218 B16704.205;41927 B16704.235;42275 B16704.207;38845 B16704.236;41072 B16704.209;4\
    1927 B16704.237;42275 B16704.211;45317 B16704.238;45687 B16704.213;46395 B16704.239;46509 B167\
    04.215;38846 B16704.240;41073 B16704.217;45312 B16704.241;45688 B16704.219;41952 B16704.242;42\
    286 B16704.221;46396 B16704.243;46511 B16704.223;45338 B16704.244;45698 B16704.225;46396 B1670\
    4.245;46511 B16704.227;46410 B16704.246;46533 B16704.229;47310 B16704.247;47325 B16704.231"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14605 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-69433) 67108864, degreeTerms% "14605 1;1460\
    7 -1;27038 -1;29868 -1;33940 -1;36218 -1;38845 -1;41072 -1;41927 -1;42275 -1;38870 -1;4109\
    1 -1;45317 -2;45687 -2;46395 -1;46509 -1;33970 -1;36228 -1;41952 -1;42286 -1;45338 -1;4569\
    8 -1;46396 -1;46511 -1;41960 -1;42304 -1;46410 -2;46533 -2;47310 -1;47325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14607 B16704.261;27038 B16704.262;29868 B16704.204;33940 B16704.234;36218 B16704.205;38845 B16\
    704.250;41072 B16704.206;41927 B16704.235;42275 B16704.207;38870 B16704.258;41091 B16704.212;4\
    5317 B16704.238;45687 B16704.213;45317 B16704.252;45687 B16704.214;46395 B16704.239;46509 B167\
    04.215;33970 B16704.263;36228 B16704.220;41952 B16704.242;42286 B16704.221;45338 B16704.254;45\
    698 B16704.222;46396 B16704.243;46511 B16704.223;41960 B16704.260;42304 B16704.228;46410 B1670\
    4.246;46533 B16704.229;46410 B16704.256;46533 B16704.230;47310 B16704.247;47325 B16704.231"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14605 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-69433) 67108864, degreeTerms% "14605 1;1460\
    7 -1;27038 -1;29868 -1;38845 -1;41072 -1;33940 -1;36218 -1;41927 -1;42275 -1;38870 -1;4109\
    1 -1;45317 -2;45687 -2;46395 -1;46509 -1;33970 -1;36228 -1;45338 -1;45698 -1;41952 -1;4228\
    6 -1;46396 -1;46511 -1;41960 -1;42304 -1;46410 -2;46533 -2;47310 -1;47325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14607 B16704.261;27038 B16704.262;29868 B16704.204;33940 B16704.234;36218 B16704.205;38845 B16\
    704.250;41072 B16704.206;41927 B16704.235;42275 B16704.207;38870 B16704.258;41091 B16704.212;4\
    5317 B16704.238;45687 B16704.213;45317 B16704.252;45687 B16704.214;46395 B16704.239;46509 B167\
    04.215;33970 B16704.263;36228 B16704.220;41952 B16704.242;42286 B16704.221;45338 B16704.254;45\
    698 B16704.222;46396 B16704.243;46511 B16704.223;41960 B16704.260;42304 B16704.228;46410 B1670\
    4.246;46533 B16704.229;46410 B16704.256;46533 B16704.230;47310 B16704.247;47325 B16704.231"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14605 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-375225) 67108864, degreeTerms% "14605 1;14606 -\
    1;27044 -1;29878 -1;38846 -2;41073 -2;45312 -1;45688 -1;33970 -2;36228 -2;41952 -2;42286 -2;45\
    338 -2;45698 -2;46396 -2;46511 -2;41960 -1;42304 -1;46410 -2;46533 -2;47310 -1;47325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14606 B16704.199;27044 B16704.264;29878 B16704.216;38846 B16704.240;41073 B16704.217;38846 B16\
    704.253;41073 B16704.218;45312 B16704.241;45688 B16704.219;33970 B16704.263;36228 B16704.220;4\
    1952 B16704.242;42286 B16704.221;45338 B16704.254;45698 B16704.222;46396 B16704.243;46511 B167\
    04.223;33970 B16704.259;36228 B16704.224;45338 B16704.244;45698 B16704.225;41952 B16704.255;42\
    286 B16704.226;46396 B16704.245;46511 B16704.227;41960 B16704.260;42304 B16704.228;46410 B1670\
    4.246;46533 B16704.229;46410 B16704.256;46533 B16704.230;47310 B16704.247;47325 B16704.231"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14610 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-271105) 33554432, degreeTerms% "14610 1;14614 -\
    1;25728 -1;29860 -2;29867 -1;36219 -2;29869 -2;36220 -2;41084 -2;42277 -2;41071 -1;42284 -1;41\
    074 -2;45689 -2;45690 -2;46512 -2;36227 -1;42287 -2;45699 -1;46513 -2;46532 -1;47326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14614 B16704.199;25728 B16704.200;29860 B16704.201;29867 B16704.202;36219 B16704.203;29869 B16\
    704.204;36220 B16704.205;41084 B16704.206;42277 B16704.207;29860 B16704.208;41071 B16704.209;3\
    6219 B16704.265;42284 B16704.211;41074 B16704.266;45689 B16704.213;45690 B16704.267;46512 B167\
    04.215;29869 B16704.268;41074 B16704.217;41084 B16704.218;45690 B16704.219;36227 B16704.220;42\
    287 B16704.221;45699 B16704.222;46513 B16704.223;36220 B16704.224;45689 B16704.225;42277 B1670\
    4.226;46512 B16704.269;42287 B16704.270;46532 B16704.229;46513 B16704.230;47326 B16704.231"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14610 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-355813) 67108864, degreeTerms% "14610 1;14612 -\
    1;27018 -1;29860 -1;33941 -1;36219 -1;33942 -1;36220 -1;41928 -1;42277 -1;38842 -1;41071 -1;41\
    951 -1;42284 -1;45315 -2;45689 -2;46397 -2;46512 -2;38847 -1;41074 -1;45318 -1;45690 -1;41953 \
    -1;42287 -1;46398 -1;46513 -1;46409 -1;46532 -1;47311 -1;47326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14612 B16704.271;27018 B16704.232;29860 B16704.201;33941 B16704.233;36219 B16704.203;33942 B16\
    704.234;36220 B16704.205;41928 B16704.235;42277 B16704.207;38842 B16704.236;41071 B16704.209;4\
    1951 B16704.237;42284 B16704.211;45315 B16704.238;45689 B16704.213;46397 B16704.239;46512 B167\
    04.215;38847 B16704.240;41074 B16704.217;45318 B16704.241;45690 B16704.219;41953 B16704.242;42\
    287 B16704.221;46398 B16704.243;46513 B16704.223;45315 B16704.244;45689 B16704.225;46397 B1670\
    4.272;46512 B16704.269;46409 B16704.246;46532 B16704.229;47311 B16704.247;47326 B16704.231"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14610 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-337399) 33554432, degreeTerms% "14610 1;14613 -\
    1;27037 -1;29867 -1;33941 -2;36219 -2;38867 -2;41084 -2;41928 -2;42277 -2;41951 -1;42284 -1;45\
    318 -2;45690 -2;46397 -2;46512 -2;45344 -1;45699 -1;46398 -2;46513 -2;47311 -1;47326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14613 B16704.199;27037 B16704.249;29867 B16704.202;33941 B16704.233;36219 B16704.203;38867 B16\
    704.250;41084 B16704.206;41928 B16704.235;42277 B16704.207;33941 B16704.273;36219 B16704.265;4\
    1951 B16704.237;42284 B16704.211;45318 B16704.274;45690 B16704.267;46397 B16704.239;46512 B167\
    04.215;38867 B16704.253;41084 B16704.218;45318 B16704.241;45690 B16704.219;45344 B16704.254;45\
    699 B16704.222;46398 B16704.243;46513 B16704.223;41928 B16704.255;42277 B16704.226;46397 B1670\
    4.272;46512 B16704.269;46398 B16704.256;46513 B16704.230;47311 B16704.247;47326 B16704.231"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14610 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (4049) 16777216, degreeTerms% "14610 1;14611 \
    -1;27039 -1;29869 -1;33942 -1;36220 -1;38867 -1;41084 -1;41928 -1;42277 -1;38847 -1;41074 \
    -1;45315 -1;45689 -1;45318 -1;45690 -1;46397 -1;46512 -1;33969 -1;36227 -1;41953 -2;42287 \
    -2;45344 -1;45699 -1;46398 -2;46513 -2;46409 -1;46532 -1;47311 -1;47326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14611 B16704.271;27039 B16704.262;29869 B16704.204;33942 B16704.234;36220 B16704.205;38867 B16\
    704.250;41084 B16704.206;41928 B16704.235;42277 B16704.207;38847 B16704.275;41074 B16704.266;4\
    5315 B16704.238;45689 B16704.213;45318 B16704.274;45690 B16704.267;46397 B16704.239;46512 B167\
    04.215;33969 B16704.263;36227 B16704.220;41953 B16704.242;42287 B16704.221;45344 B16704.254;45\
    699 B16704.222;46398 B16704.243;46513 B16704.223;41953 B16704.276;42287 B16704.270;46409 B1670\
    4.246;46532 B16704.229;46398 B16704.256;46513 B16704.230;47311 B16704.247;47326 B16704.231"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14610 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-355813) 67108864, degreeTerms% "14610 1;14612 -\
    1;27018 -1;29860 -1;38842 -1;41071 -1;33941 -1;36219 -1;41951 -1;42284 -1;38847 -1;41074 -1;45\
    315 -2;45689 -2;45318 -1;45690 -1;46397 -2;46512 -2;33942 -1;36220 -1;41928 -1;42277 -1;41953 \
    -1;42287 -1;46409 -1;46532 -1;46398 -1;46513 -1;47311 -1;47326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14612 B16704.271;27018 B16704.232;29860 B16704.201;33941 B16704.233;36219 B16704.203;33942 B16\
    704.234;36220 B16704.205;41928 B16704.235;42277 B16704.207;38842 B16704.236;41071 B16704.209;4\
    1951 B16704.237;42284 B16704.211;45315 B16704.238;45689 B16704.213;46397 B16704.239;46512 B167\
    04.215;38847 B16704.240;41074 B16704.217;45318 B16704.241;45690 B16704.219;41953 B16704.242;42\
    287 B16704.221;46398 B16704.243;46513 B16704.223;45315 B16704.244;45689 B16704.225;46397 B1670\
    4.272;46512 B16704.269;46409 B16704.246;46532 B16704.229;47311 B16704.247;47326 B16704.231"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14610 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (4049) 16777216, degreeTerms% "14610 1;14611 \
    -1;27039 -1;29869 -1;38847 -1;41074 -1;38867 -1;41084 -1;45318 -1;45690 -1;33969 -1;36227 \
    -1;41953 -2;42287 -2;45344 -1;45699 -1;46398 -2;46513 -2;33942 -1;36220 -1;45315 -1;45689 \
    -1;41928 -1;42277 -1;46397 -1;46512 -1;46409 -1;46532 -1;47311 -1;47326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14611 B16704.271;27039 B16704.262;29869 B16704.204;33942 B16704.234;36220 B16704.205;38867 B16\
    704.250;41084 B16704.206;41928 B16704.235;42277 B16704.207;38847 B16704.275;41074 B16704.266;4\
    5315 B16704.238;45689 B16704.213;45318 B16704.274;45690 B16704.267;46397 B16704.239;46512 B167\
    04.215;33969 B16704.263;36227 B16704.220;41953 B16704.242;42287 B16704.221;45344 B16704.254;45\
    699 B16704.222;46398 B16704.243;46513 B16704.223;41953 B16704.276;42287 B16704.270;46409 B1670\
    4.246;46532 B16704.229;46398 B16704.256;46513 B16704.230;47311 B16704.247;47326 B16704.231"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14615 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-721049) 67108864, degreeTerms% "14615 1;14\
    621 -1;25730 -1;29862 -1;29874 -1;36221 -1;29875 -1;36222 -1;41089 -1;42279 -1;29880 -1;41\
    076 -1;36231 -1;42291 -1;41096 -1;45691 -1;45702 -1;46515 -1;29885 -1;41077 -1;41098 -1;45\
    692 -1;36233 -1;42293 -1;45703 -1;46516 -1;36237 -1;45708 -1;42306 -1;46538 -1;42312 -1;46\
    542 -1;46546 -1;47330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14621 B16704.199;25730 B16704.200;29862 B16704.201;29874 B16704.202;36221 B16704.203;29875 B16\
    704.204;36222 B16704.205;41089 B16704.206;42279 B16704.207;29880 B16704.208;41076 B16704.209;3\
    6231 B16704.210;42291 B16704.211;41096 B16704.212;45691 B16704.213;45702 B16704.214;46515 B167\
    04.215;29885 B16704.216;41077 B16704.217;41098 B16704.218;45692 B16704.219;36233 B16704.220;42\
    293 B16704.221;45703 B16704.222;46516 B16704.223;36237 B16704.224;45708 B16704.225;42306 B1670\
    4.226;46538 B16704.227;42312 B16704.228;46542 B16704.229;46546 B16704.230;47330 B16704.231"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14615 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-992237) 67108864, degreeTerms% "14615 1;14\
    620 -1;27015 -1;29862 -1;33933 -1;36221 -1;33934 -1;36222 -1;41926 -1;42279 -1;38833 -1;41\
    076 -1;41954 -1;42291 -1;45297 -1;45691 -1;46400 -1;46515 -1;38840 -1;41077 -1;45310 -1;45\
    692 -1;41956 -1;42293 -1;46401 -1;46516 -1;45304 -1;45708 -1;46415 -1;46538 -1;46419 -1;46\
    542 -1;47315 -1;47330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14620 B16704.199;27015 B16704.232;29862 B16704.201;33933 B16704.233;36221 B16704.203;33934 B16\
    704.234;36222 B16704.205;41926 B16704.235;42279 B16704.207;38833 B16704.236;41076 B16704.209;4\
    1954 B16704.237;42291 B16704.211;45297 B16704.238;45691 B16704.213;46400 B16704.239;46515 B167\
    04.215;38840 B16704.240;41077 B16704.217;45310 B16704.241;45692 B16704.219;41956 B16704.242;42\
    293 B16704.221;46401 B16704.243;46516 B16704.223;45304 B16704.244;45708 B16704.225;46415 B1670\
    4.245;46538 B16704.227;46419 B16704.246;46542 B16704.229;47315 B16704.247;47330 B16704.231"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14615 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-348743) 33554432, degreeTerms% "14615 1;14\
    619 -1;27040 -1;29874 -1;33933 -1;36221 -1;38868 -1;41089 -1;41926 -1;42279 -1;33951 -1;36\
    231 -1;41954 -1;42291 -1;45327 -1;45702 -1;46400 -1;46515 -1;38871 -1;41098 -1;45310 -1;45\
    692 -1;45345 -1;45703 -1;46401 -1;46516 -1;41943 -1;42306 -1;46415 -1;46538 -1;46423 -1;46\
    546 -1;47315 -1;47330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14619 B16704.199;27040 B16704.249;29874 B16704.202;33933 B16704.233;36221 B16704.203;38868 B16\
    704.250;41089 B16704.206;41926 B16704.235;42279 B16704.207;33951 B16704.273;36231 B16704.210;4\
    1954 B16704.237;42291 B16704.211;45327 B16704.274;45702 B16704.214;46400 B16704.239;46515 B167\
    04.215;38871 B16704.253;41098 B16704.218;45310 B16704.241;45692 B16704.219;45345 B16704.254;45\
    703 B16704.222;46401 B16704.243;46516 B16704.223;41943 B16704.255;42306 B16704.226;46415 B1670\
    4.245;46538 B16704.227;46423 B16704.256;46546 B16704.230;47315 B16704.247;47330 B16704.231"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14615 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1674075) 67108864, degreeTerms% "14615 1;1\
    4618 -1;27041 -1;29875 -1;33934 -1;36222 -1;38868 -1;41089 -1;41926 -1;42279 -1;38856 -1;4\
    1096 -1;45297 -1;45691 -1;45327 -1;45702 -1;46400 -1;46515 -1;33971 -1;36233 -1;41956 -1;4\
    2293 -1;45345 -1;45703 -1;46401 -1;46516 -1;41965 -1;42312 -1;46419 -1;46542 -1;46423 -1;4\
    6546 -1;47315 -1;47330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14618 B16704.199;27041 B16704.262;29875 B16704.204;33934 B16704.234;36222 B16704.205;38868 B16\
    704.250;41089 B16704.206;41926 B16704.235;42279 B16704.207;38856 B16704.275;41096 B16704.212;4\
    5297 B16704.238;45691 B16704.213;45327 B16704.274;45702 B16704.214;46400 B16704.239;46515 B167\
    04.215;33971 B16704.263;36233 B16704.220;41956 B16704.242;42293 B16704.221;45345 B16704.254;45\
    703 B16704.222;46401 B16704.243;46516 B16704.223;41965 B16704.260;42312 B16704.228;46419 B1670\
    4.246;46542 B16704.229;46423 B16704.256;46546 B16704.230;47315 B16704.247;47330 B16704.231"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14615 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1190087) 67108864, degreeTerms% "14615 1;1\
    4617 -1;27026 -1;29880 -1;38833 -1;41076 -1;33951 -1;36231 -1;41954 -1;42291 -1;38856 -1;4\
    1096 -1;45297 -1;45691 -1;45327 -1;45702 -1;46400 -1;46515 -1;33960 -1;36237 -1;45304 -1;4\
    5708 -1;41943 -1;42306 -1;46415 -1;46538 -1;41965 -1;42312 -1;46419 -1;46542 -1;46423 -1;4\
    6546 -1;47315 -1;47330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14617 B16704.199;27026 B16704.257;29880 B16704.208;38833 B16704.236;41076 B16704.209;33951 B16\
    704.273;36231 B16704.210;41954 B16704.237;42291 B16704.211;38856 B16704.275;41096 B16704.212;4\
    5297 B16704.238;45691 B16704.213;45327 B16704.274;45702 B16704.214;46400 B16704.239;46515 B167\
    04.215;33960 B16704.259;36237 B16704.224;45304 B16704.244;45708 B16704.225;41943 B16704.255;42\
    306 B16704.226;46415 B16704.245;46538 B16704.227;41965 B16704.260;42312 B16704.228;46419 B1670\
    4.246;46542 B16704.229;46423 B16704.256;46546 B16704.230;47315 B16704.247;47330 B16704.231"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14615 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-289129) 16777216, degreeTerms% "14615 1;14\
    616 -1;27047 -1;29885 -1;38840 -1;41077 -1;38871 -1;41098 -1;45310 -1;45692 -1;33971 -1;36\
    233 -1;41956 -1;42293 -1;45345 -1;45703 -1;46401 -1;46516 -1;33960 -1;36237 -1;45304 -1;45\
    708 -1;41943 -1;42306 -1;46415 -1;46538 -1;41965 -1;42312 -1;46419 -1;46542 -1;46423 -1;46\
    546 -1;47315 -1;47330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14616 B16704.199;27047 B16704.264;29885 B16704.216;38840 B16704.240;41077 B16704.217;38871 B16\
    704.253;41098 B16704.218;45310 B16704.241;45692 B16704.219;33971 B16704.263;36233 B16704.220;4\
    1956 B16704.242;42293 B16704.221;45345 B16704.254;45703 B16704.222;46401 B16704.243;46516 B167\
    04.223;33960 B16704.259;36237 B16704.224;45304 B16704.244;45708 B16704.225;41943 B16704.255;42\
    306 B16704.226;46415 B16704.245;46538 B16704.227;41965 B16704.260;42312 B16704.228;46419 B1670\
    4.246;46542 B16704.229;46423 B16704.256;46546 B16704.230;47315 B16704.247;47330 B16704.231"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16864


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14622 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-923919) 67108864, degreeTerms% "14622 1;14626 -\
    1;25731 -1;29864 -1;29871 -2;36223 -2;41086 -1;42280 -1;29884 -2;41081 -2;36230 -2;42289 -2;41\
    094 -2;45693 -2;45700 -2;46518 -2;36239 -1;45711 -1;42310 -2;46536 -2;46548 -1;47331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14626 B16704.199;25731 B16704.200;29864 B16704.201;29871 B16704.202;36223 B16704.203;29871 B16\
    704.204;36223 B16704.205;41086 B16704.206;42280 B16704.207;29884 B16704.208;41081 B16704.209;3\
    6230 B16704.210;42289 B16704.211;41094 B16704.212;45693 B16704.213;45700 B16704.214;46518 B167\
    04.215;29884 B16704.216;41081 B16704.217;41094 B16704.218;45693 B16704.219;36230 B16704.220;42\
    289 B16704.221;45700 B16704.222;46518 B16704.223;36239 B16704.224;45711 B16704.225;42310 B1670\
    4.226;46536 B16704.227;42310 B16704.228;46536 B16704.229;46548 B16704.230;47331 B16704.231"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14622 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-559143) 67108864, degreeTerms% "14622 1;14625 -\
    1;27019 -1;29864 -1;33937 -2;36223 -2;41929 -1;42280 -1;38848 -2;41081 -2;41941 -2;42289 -2;45\
    313 -2;45693 -2;46403 -2;46518 -2;45339 -1;45711 -1;46413 -2;46536 -2;47316 -1;47331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14625 B16704.199;27019 B16704.232;29864 B16704.201;33937 B16704.233;36223 B16704.203;33937 B16\
    704.234;36223 B16704.205;41929 B16704.235;42280 B16704.207;38848 B16704.236;41081 B16704.209;4\
    1941 B16704.237;42289 B16704.211;45313 B16704.238;45693 B16704.213;46403 B16704.239;46518 B167\
    04.215;38848 B16704.240;41081 B16704.217;45313 B16704.241;45693 B16704.219;41941 B16704.242;42\
    289 B16704.221;46403 B16704.243;46518 B16704.223;45339 B16704.244;45711 B16704.225;46413 B1670\
    4.245;46536 B16704.227;46413 B16704.246;46536 B16704.229;47316 B16704.247;47331 B16704.231"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14622 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-807145) 67108864, degreeTerms% "14622 1;14624 -\
    1;27024 -1;29871 -1;33937 -1;36223 -1;38836 -1;41086 -1;41929 -1;42280 -1;33958 -1;36230 -1;41\
    941 -1;42289 -1;45306 -2;45700 -2;46403 -2;46518 -2;38855 -1;41094 -1;45313 -1;45693 -1;41963 \
    -1;42310 -1;46413 -1;46536 -1;46425 -1;46548 -1;47316 -1;47331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14624 B16704.248;27024 B16704.249;29871 B16704.202;33937 B16704.233;36223 B16704.203;38836 B16\
    704.250;41086 B16704.206;41929 B16704.235;42280 B16704.207;33958 B16704.251;36230 B16704.210;4\
    1941 B16704.237;42289 B16704.211;45306 B16704.252;45700 B16704.214;46403 B16704.239;46518 B167\
    04.215;38855 B16704.253;41094 B16704.218;45313 B16704.241;45693 B16704.219;45306 B16704.254;45\
    700 B16704.222;46403 B16704.243;46518 B16704.223;41963 B16704.255;42310 B16704.226;46413 B1670\
    4.245;46536 B16704.227;46425 B16704.256;46548 B16704.230;47316 B16704.247;47331 B16704.231"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14622 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-807145) 67108864, degreeTerms% "14622 1;14624 -\
    1;27024 -1;29871 -1;33937 -1;36223 -1;38836 -1;41086 -1;41929 -1;42280 -1;38855 -1;41094 -1;45\
    313 -1;45693 -1;45306 -2;45700 -2;46403 -2;46518 -2;33958 -1;36230 -1;41941 -1;42289 -1;41963 \
    -1;42310 -1;46413 -1;46536 -1;46425 -1;46548 -1;47316 -1;47331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14624 B16704.248;27024 B16704.249;29871 B16704.202;33937 B16704.233;36223 B16704.203;38836 B16\
    704.250;41086 B16704.206;41929 B16704.235;42280 B16704.207;33958 B16704.251;36230 B16704.210;4\
    1941 B16704.237;42289 B16704.211;45306 B16704.252;45700 B16704.214;46403 B16704.239;46518 B167\
    04.215;38855 B16704.253;41094 B16704.218;45313 B16704.241;45693 B16704.219;45306 B16704.254;45\
    700 B16704.222;46403 B16704.243;46518 B16704.223;41963 B16704.255;42310 B16704.226;46413 B1670\
    4.245;46536 B16704.227;46425 B16704.256;46548 B16704.230;47316 B16704.247;47331 B16704.231"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14622 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-806009) 33554432, degreeTerms% "14622 1;14623 -\
    1;27046 -1;29884 -1;38848 -1;41081 -1;33958 -1;36230 -1;41941 -1;42289 -1;38855 -1;41094 -1;45\
    313 -1;45693 -1;45306 -1;45700 -1;46403 -1;46518 -1;33973 -1;36239 -1;45339 -1;45711 -1;41963 \
    -2;42310 -2;46413 -2;46536 -2;46425 -1;46548 -1;47316 -1;47331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14623 B16704.248;27046 B16704.257;29884 B16704.208;38848 B16704.236;41081 B16704.209;33958 B16\
    704.251;36230 B16704.210;41941 B16704.237;42289 B16704.211;38855 B16704.258;41094 B16704.212;4\
    5313 B16704.238;45693 B16704.213;45306 B16704.252;45700 B16704.214;46403 B16704.239;46518 B167\
    04.215;33973 B16704.259;36239 B16704.224;45339 B16704.244;45711 B16704.225;41963 B16704.255;42\
    310 B16704.226;46413 B16704.245;46536 B16704.227;41963 B16704.260;42310 B16704.228;46413 B1670\
    4.246;46536 B16704.229;46425 B16704.256;46548 B16704.230;47316 B16704.247;47331 B16704.231"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14622 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-806009) 33554432, degreeTerms% "14622 1;14623 -\
    1;27046 -1;29884 -1;38848 -1;41081 -1;38855 -1;41094 -1;45313 -1;45693 -1;33958 -1;36230 -1;41\
    941 -1;42289 -1;45306 -1;45700 -1;46403 -1;46518 -1;33973 -1;36239 -1;45339 -1;45711 -1;41963 \
    -2;42310 -2;46413 -2;46536 -2;46425 -1;46548 -1;47316 -1;47331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14623 B16704.248;27046 B16704.257;29884 B16704.208;38848 B16704.236;41081 B16704.209;33958 B16\
    704.251;36230 B16704.210;41941 B16704.237;42289 B16704.211;38855 B16704.258;41094 B16704.212;4\
    5313 B16704.238;45693 B16704.213;45306 B16704.252;45700 B16704.214;46403 B16704.239;46518 B167\
    04.215;33973 B16704.259;36239 B16704.224;45339 B16704.244;45711 B16704.225;41963 B16704.255;42\
    310 B16704.226;46413 B16704.245;46536 B16704.227;41963 B16704.260;42310 B16704.228;46413 B1670\
    4.246;46536 B16704.229;46425 B16704.256;46548 B16704.230;47316 B16704.247;47331 B16704.231"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14627 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1138183) 67108864, degreeTerms% "14627 1;14\
    633 -1;25732 -1;29865 -1;29872 -1;36224 -1;29876 -1;36225 -1;41087 -1;42282 -1;29883 -1;41\
    082 -1;36229 -1;42290 -1;41099 -1;45694 -1;45701 -1;46519 -1;29881 -1;41079 -1;41093 -1;45\
    695 -1;36232 -1;42295 -1;45704 -1;46522 -1;36236 -1;45710 -1;42308 -1;46535 -1;42307 -1;46\
    539 -1;46545 -1;47332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14633 B16704.199;25732 B16704.200;29865 B16704.201;29872 B16704.202;36224 B16704.203;29876 B16\
    704.204;36225 B16704.205;41087 B16704.206;42282 B16704.207;29883 B16704.208;41082 B16704.209;3\
    6229 B16704.210;42290 B16704.211;41099 B16704.212;45694 B16704.213;45701 B16704.214;46519 B167\
    04.215;29881 B16704.216;41079 B16704.217;41093 B16704.218;45695 B16704.219;36232 B16704.220;42\
    295 B16704.221;45704 B16704.222;46522 B16704.223;36236 B16704.277;45710 B16704.278;42308 B1670\
    4.226;46535 B16704.227;42307 B16704.228;46539 B16704.229;46545 B16704.279;47332 B16704.231"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14627 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1186577) 67108864, degreeTerms% "14627 1;14\
    632 -1;27020 -1;29865 -1;33938 -1;36224 -1;33943 -1;36225 -1;41931 -1;42282 -1;38849 -1;41\
    082 -1;41942 -1;42290 -1;45319 -1;45694 -1;46404 -1;46519 -1;38843 -1;41079 -1;45301 -1;45\
    695 -1;41958 -1;42295 -1;46407 -1;46522 -1;45324 -1;45710 -1;46412 -1;46535 -1;46416 -1;46\
    539 -1;47317 -1;47332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14632 B16704.199;27020 B16704.232;29865 B16704.201;33938 B16704.233;36224 B16704.203;33943 B16\
    704.234;36225 B16704.205;41931 B16704.235;42282 B16704.207;38849 B16704.236;41082 B16704.209;4\
    1942 B16704.280;42290 B16704.211;45319 B16704.238;45694 B16704.213;46404 B16704.239;46519 B167\
    04.215;38843 B16704.240;41079 B16704.217;45301 B16704.281;45695 B16704.219;41958 B16704.242;42\
    295 B16704.221;46407 B16704.243;46522 B16704.223;45324 B16704.282;45710 B16704.278;46412 B1670\
    4.245;46535 B16704.227;46416 B16704.246;46539 B16704.229;47317 B16704.247;47332 B16704.231"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14627 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-117309) 8388608, degreeTerms% "14627 1;1463\
    1 -1;27025 -1;29872 -1;33938 -1;36224 -1;38854 -1;41087 -1;41931 -1;42282 -1;33950 -1;3622\
    9 -1;41942 -1;42290 -1;45326 -1;45701 -1;46404 -1;46519 -1;38837 -1;41093 -1;45301 -1;4569\
    5 -1;45307 -1;45704 -1;46407 -1;46522 -1;41961 -1;42308 -1;46412 -1;46535 -1;46422 -1;4654\
    5 -1;47317 -1;47332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14631 B16704.199;27025 B16704.283;29872 B16704.202;33938 B16704.233;36224 B16704.203;38854 B16\
    704.250;41087 B16704.206;41931 B16704.235;42282 B16704.207;33950 B16704.251;36229 B16704.210;4\
    1942 B16704.280;42290 B16704.211;45326 B16704.252;45701 B16704.214;46404 B16704.239;46519 B167\
    04.215;38837 B16704.253;41093 B16704.218;45301 B16704.281;45695 B16704.219;45307 B16704.284;45\
    704 B16704.222;46407 B16704.243;46522 B16704.223;41961 B16704.255;42308 B16704.226;46412 B1670\
    4.245;46535 B16704.227;46422 B16704.285;46545 B16704.279;47317 B16704.247;47332 B16704.231"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14627 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1317745) 67108864, degreeTerms% "14627 1;14\
    630 -1;27042 -1;29876 -1;33943 -1;36225 -1;38854 -1;41087 -1;41931 -1;42282 -1;38872 -1;41\
    099 -1;45319 -1;45694 -1;45326 -1;45701 -1;46404 -1;46519 -1;33959 -1;36232 -1;41958 -1;42\
    295 -1;45307 -1;45704 -1;46407 -1;46522 -1;41944 -1;42307 -1;46416 -1;46539 -1;46422 -1;46\
    545 -1;47317 -1;47332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14630 B16704.199;27042 B16704.262;29876 B16704.204;33943 B16704.234;36225 B16704.205;38854 B16\
    704.250;41087 B16704.206;41931 B16704.235;42282 B16704.207;38872 B16704.258;41099 B16704.212;4\
    5319 B16704.238;45694 B16704.213;45326 B16704.252;45701 B16704.214;46404 B16704.239;46519 B167\
    04.215;33959 B16704.286;36232 B16704.220;41958 B16704.242;42295 B16704.221;45307 B16704.284;45\
    704 B16704.222;46407 B16704.243;46522 B16704.223;41944 B16704.276;42307 B16704.228;46416 B1670\
    4.246;46539 B16704.229;46422 B16704.285;46545 B16704.279;47317 B16704.247;47332 B16704.231"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14627 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-581453) 33554432, degreeTerms% "14627 1;14\
    629 -1;27045 -1;29883 -1;38849 -1;41082 -1;33950 -1;36229 -1;41942 -1;42290 -1;38872 -1;41\
    099 -1;45319 -1;45694 -1;45326 -1;45701 -1;46404 -1;46519 -1;33952 -1;36236 -1;45324 -1;45\
    710 -1;41961 -1;42308 -1;46412 -1;46535 -1;41944 -1;42307 -1;46416 -1;46539 -1;46422 -1;46\
    545 -1;47317 -1;47332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14629 B16704.199;27045 B16704.257;29883 B16704.208;38849 B16704.236;41082 B16704.209;33950 B16\
    704.251;36229 B16704.210;41942 B16704.280;42290 B16704.211;38872 B16704.258;41099 B16704.212;4\
    5319 B16704.238;45694 B16704.213;45326 B16704.252;45701 B16704.214;46404 B16704.239;46519 B167\
    04.215;33952 B16704.287;36236 B16704.277;45324 B16704.282;45710 B16704.278;41961 B16704.255;42\
    308 B16704.226;46412 B16704.245;46535 B16704.227;41944 B16704.276;42307 B16704.228;46416 B1670\
    4.246;46539 B16704.229;46422 B16704.285;46545 B16704.279;47317 B16704.247;47332 B16704.231"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14627 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1466013) 67108864, degreeTerms% "14627 1;1\
    4628 -1;27027 -1;29881 -1;38843 -1;41079 -1;38837 -1;41093 -1;45301 -1;45695 -1;33959 -1;3\
    6232 -1;41958 -1;42295 -1;45307 -1;45704 -1;46407 -1;46522 -1;33952 -1;36236 -1;45324 -1;4\
    5710 -1;41961 -1;42308 -1;46412 -1;46535 -1;41944 -1;42307 -1;46416 -1;46539 -1;46422 -1;4\
    6545 -1;47317 -1;47332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14628 B16704.199;27027 B16704.288;29881 B16704.216;38843 B16704.240;41079 B16704.217;38837 B16\
    704.253;41093 B16704.218;45301 B16704.281;45695 B16704.219;33959 B16704.286;36232 B16704.220;4\
    1958 B16704.242;42295 B16704.221;45307 B16704.284;45704 B16704.222;46407 B16704.243;46522 B167\
    04.223;33952 B16704.287;36236 B16704.277;45324 B16704.282;45710 B16704.278;41961 B16704.255;42\
    308 B16704.226;46412 B16704.245;46535 B16704.227;41944 B16704.276;42307 B16704.228;46416 B1670\
    4.246;46539 B16704.229;46422 B16704.285;46545 B16704.279;47317 B16704.247;47332 B16704.231"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14634 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-186919) 16777216, degreeTerms% "14634 1;14638 \
    -1;25735 -1;29891 -2;29900 -1;36240 -2;29902 -2;36245 -2;41119 -2;42318 -2;41105 -1;42325 -1;4\
    1109 -2;45713 -2;45721 -2;46558 -2;36250 -1;42332 -2;45725 -1;46565 -2;46573 -1;47333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14638 B16704.199;25735 B16704.200;29891 B16704.201;29900 B16704.202;36240 B16704.203;29902 B16\
    704.204;36245 B16704.205;41119 B16704.206;42318 B16704.207;29891 B16704.208;41105 B16704.209;3\
    6240 B16704.265;42325 B16704.211;41109 B16704.266;45713 B16704.213;45721 B16704.267;46558 B167\
    04.215;29902 B16704.268;41109 B16704.217;41119 B16704.218;45721 B16704.219;36250 B16704.220;42\
    332 B16704.221;45725 B16704.222;46565 B16704.223;36245 B16704.224;45713 B16704.225;42318 B1670\
    4.226;46558 B16704.269;42332 B16704.270;46573 B16704.229;46565 B16704.230;47333 B16704.231"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14634 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-163551) 16777216, degreeTerms% "14634 1;14636 \
    -1;27021 -1;29891 -1;33944 -1;36240 -1;33954 -1;36245 -1;41939 -1;42318 -1;38832 -1;41105 -1;4\
    1966 -1;42325 -1;45296 -2;45713 -2;46435 -2;46558 -2;38850 -1;41109 -1;45320 -1;45721 -1;4197\
    3 -1;42332 -1;46442 -1;46565 -1;46450 -1;46573 -1;47318 -1;47333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14636 B16704.271;27021 B16704.232;29891 B16704.201;33944 B16704.233;36240 B16704.203;33954 B16\
    704.234;36245 B16704.205;41939 B16704.235;42318 B16704.207;38832 B16704.236;41105 B16704.209;4\
    1966 B16704.237;42325 B16704.211;45296 B16704.238;45713 B16704.213;46435 B16704.239;46558 B167\
    04.215;38850 B16704.240;41109 B16704.217;45320 B16704.241;45721 B16704.219;41973 B16704.242;42\
    332 B16704.221;46442 B16704.243;46565 B16704.223;45296 B16704.244;45713 B16704.225;46435 B1670\
    4.272;46558 B16704.269;46450 B16704.246;46573 B16704.229;47318 B16704.247;47333 B16704.231"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14634 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-956079) 67108864, degreeTerms% "14634 1;14637 \
    -1;27048 -1;29900 -1;33944 -2;36240 -2;38873 -2;41119 -2;41939 -2;42318 -2;41966 -1;42325 -1;4\
    5320 -2;45721 -2;46435 -2;46558 -2;45346 -1;45725 -1;46442 -2;46565 -2;47318 -1;47333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14637 B16704.199;27048 B16704.249;29900 B16704.202;33944 B16704.233;36240 B16704.203;38873 B16\
    704.250;41119 B16704.206;41939 B16704.235;42318 B16704.207;33944 B16704.273;36240 B16704.265;4\
    1966 B16704.237;42325 B16704.211;45320 B16704.274;45721 B16704.267;46435 B16704.239;46558 B167\
    04.215;38873 B16704.253;41119 B16704.218;45320 B16704.241;45721 B16704.219;45346 B16704.254;45\
    725 B16704.222;46442 B16704.243;46565 B16704.223;41939 B16704.255;42318 B16704.226;46435 B1670\
    4.272;46558 B16704.269;46442 B16704.256;46565 B16704.230;47318 B16704.247;47333 B16704.231"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14634 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-172961) 16777216, degreeTerms% "14634 1;14635 \
    -1;27050 -1;29902 -1;33954 -1;36245 -1;38873 -1;41119 -1;41939 -1;42318 -1;38850 -1;41109 -1;4\
    5296 -1;45713 -1;45320 -1;45721 -1;46435 -1;46558 -1;33974 -1;36250 -1;41973 -2;42332 -2;4534\
    6 -1;45725 -1;46442 -2;46565 -2;46450 -1;46573 -1;47318 -1;47333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14635 B16704.271;27050 B16704.262;29902 B16704.204;33954 B16704.234;36245 B16704.205;38873 B16\
    704.250;41119 B16704.206;41939 B16704.235;42318 B16704.207;38850 B16704.275;41109 B16704.266;4\
    5296 B16704.238;45713 B16704.213;45320 B16704.274;45721 B16704.267;46435 B16704.239;46558 B167\
    04.215;33974 B16704.263;36250 B16704.220;41973 B16704.242;42332 B16704.221;45346 B16704.254;45\
    725 B16704.222;46442 B16704.243;46565 B16704.223;41973 B16704.276;42332 B16704.270;46450 B1670\
    4.246;46573 B16704.229;46442 B16704.256;46565 B16704.230;47318 B16704.247;47333 B16704.231"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16880


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14634 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-163551) 16777216, degreeTerms% "14634 1;14636 -\
    1;27021 -1;29891 -1;38832 -1;41105 -1;33944 -1;36240 -1;41966 -1;42325 -1;38850 -1;41109 -1;45\
    296 -2;45713 -2;45320 -1;45721 -1;46435 -2;46558 -2;33954 -1;36245 -1;41939 -1;42318 -1;41973 \
    -1;42332 -1;46450 -1;46573 -1;46442 -1;46565 -1;47318 -1;47333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14636 B16704.271;27021 B16704.232;29891 B16704.201;33944 B16704.233;36240 B16704.203;33954 B16\
    704.234;36245 B16704.205;41939 B16704.235;42318 B16704.207;38832 B16704.236;41105 B16704.209;4\
    1966 B16704.237;42325 B16704.211;45296 B16704.238;45713 B16704.213;46435 B16704.239;46558 B167\
    04.215;38850 B16704.240;41109 B16704.217;45320 B16704.241;45721 B16704.219;41973 B16704.242;42\
    332 B16704.221;46442 B16704.243;46565 B16704.223;45296 B16704.244;45713 B16704.225;46435 B1670\
    4.272;46558 B16704.269;46450 B16704.246;46573 B16704.229;47318 B16704.247;47333 B16704.231"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14634 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-172961) 16777216, degreeTerms% "14634 1;14635 -\
    1;27050 -1;29902 -1;38850 -1;41109 -1;38873 -1;41119 -1;45320 -1;45721 -1;33974 -1;36250 -1;41\
    973 -2;42332 -2;45346 -1;45725 -1;46442 -2;46565 -2;33954 -1;36245 -1;45296 -1;45713 -1;41939 \
    -1;42318 -1;46435 -1;46558 -1;46450 -1;46573 -1;47318 -1;47333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14635 B16704.271;27050 B16704.262;29902 B16704.204;33954 B16704.234;36245 B16704.205;38873 B16\
    704.250;41119 B16704.206;41939 B16704.235;42318 B16704.207;38850 B16704.275;41109 B16704.266;4\
    5296 B16704.238;45713 B16704.213;45320 B16704.274;45721 B16704.267;46435 B16704.239;46558 B167\
    04.215;33974 B16704.263;36250 B16704.220;41973 B16704.242;42332 B16704.221;45346 B16704.254;45\
    725 B16704.222;46442 B16704.243;46565 B16704.223;41973 B16704.276;42332 B16704.270;46450 B1670\
    4.246;46573 B16704.229;46442 B16704.256;46565 B16704.230;47318 B16704.247;47333 B16704.231"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14639 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1466343) 33554432, degreeTerms% "14639 1;14643 \
    -1;25736 -1;29892 -1;29901 -2;36241 -2;41120 -1;42319 -1;29896 -2;41106 -2;36244 -2;42327 -2;4\
    1114 -2;45715 -2;45723 -2;46559 -2;36247 -1;45718 -1;42324 -2;46564 -2;46566 -1;47334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14643 B16704.199;25736 B16704.200;29892 B16704.201;29901 B16704.202;36241 B16704.203;29901 B16\
    704.204;36241 B16704.205;41120 B16704.206;42319 B16704.207;29896 B16704.208;41106 B16704.209;3\
    6244 B16704.265;42327 B16704.211;41114 B16704.266;45715 B16704.213;45723 B16704.267;46559 B167\
    04.215;29896 B16704.216;41106 B16704.217;41114 B16704.289;45715 B16704.219;36244 B16704.290;42\
    327 B16704.221;45723 B16704.291;46559 B16704.223;36247 B16704.224;45718 B16704.225;42324 B1670\
    4.226;46564 B16704.269;42324 B16704.228;46564 B16704.292;46566 B16704.230;47334 B16704.231"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14639 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1645507) 33554432, degreeTerms% "14639 1;14642 \
    -1;27022 -1;29892 -1;33945 -2;36241 -2;41940 -1;42319 -1;38834 -2;41106 -2;41968 -2;42327 -2;4\
    5298 -2;45715 -2;46436 -2;46559 -2;45300 -1;45718 -1;46441 -2;46564 -2;47319 -1;47334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14642 B16704.199;27022 B16704.232;29892 B16704.201;33945 B16704.233;36241 B16704.203;33945 B16\
    704.234;36241 B16704.205;41940 B16704.235;42319 B16704.207;38834 B16704.236;41106 B16704.209;4\
    1968 B16704.237;42327 B16704.211;45298 B16704.238;45715 B16704.213;46436 B16704.239;46559 B167\
    04.215;38834 B16704.240;41106 B16704.217;45298 B16704.241;45715 B16704.219;41968 B16704.242;42\
    327 B16704.221;46436 B16704.243;46559 B16704.223;45300 B16704.244;45718 B16704.225;46441 B1670\
    4.272;46564 B16704.269;46441 B16704.293;46564 B16704.292;47319 B16704.247;47334 B16704.231"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14639 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-13463) 524288, degreeTerms% "14639 1;14641 \
    -1;27049 -1;29901 -1;33945 -1;36241 -1;38874 -1;41120 -1;41940 -1;42319 -1;33953 -1;36244 \
    -1;41968 -1;42327 -1;45328 -2;45723 -2;46436 -2;46559 -2;38858 -1;41114 -1;45298 -1;45715 \
    -1;41949 -1;42324 -1;46441 -1;46564 -1;46443 -1;46566 -1;47319 -1;47334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14641 B16704.248;27049 B16704.249;29901 B16704.202;33945 B16704.233;36241 B16704.203;38874 B16\
    704.250;41120 B16704.206;41940 B16704.235;42319 B16704.207;33953 B16704.273;36244 B16704.265;4\
    1968 B16704.237;42327 B16704.211;45328 B16704.274;45723 B16704.267;46436 B16704.239;46559 B167\
    04.215;38858 B16704.294;41114 B16704.289;45298 B16704.241;45715 B16704.219;45328 B16704.284;45\
    723 B16704.291;46436 B16704.243;46559 B16704.223;41949 B16704.255;42324 B16704.226;46441 B1670\
    4.272;46564 B16704.269;46443 B16704.256;46566 B16704.230;47319 B16704.247;47334 B16704.231"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14639 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-13463) 524288, degreeTerms% "14639 1;14641 \
    -1;27049 -1;29901 -1;33945 -1;36241 -1;38874 -1;41120 -1;41940 -1;42319 -1;38858 -1;41114 \
    -1;45298 -1;45715 -1;45328 -2;45723 -2;46436 -2;46559 -2;33953 -1;36244 -1;41968 -1;42327 \
    -1;41949 -1;42324 -1;46441 -1;46564 -1;46443 -1;46566 -1;47319 -1;47334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14641 B16704.248;27049 B16704.249;29901 B16704.202;33945 B16704.233;36241 B16704.203;38874 B16\
    704.250;41120 B16704.206;41940 B16704.235;42319 B16704.207;33953 B16704.273;36244 B16704.265;4\
    1968 B16704.237;42327 B16704.211;45328 B16704.274;45723 B16704.267;46436 B16704.239;46559 B167\
    04.215;38858 B16704.294;41114 B16704.289;45298 B16704.241;45715 B16704.219;45328 B16704.284;45\
    723 B16704.291;46436 B16704.243;46559 B16704.223;41949 B16704.255;42324 B16704.226;46441 B1670\
    4.272;46564 B16704.269;46443 B16704.256;46566 B16704.230;47319 B16704.247;47334 B16704.231"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14639 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2376851) 67108864, degreeTerms% "14639 1;14640 \
    -1;27030 -1;29896 -1;38834 -1;41106 -1;33953 -1;36244 -1;41968 -1;42327 -1;38858 -1;41114 -1;4\
    5298 -1;45715 -1;45328 -1;45723 -1;46436 -1;46559 -1;33956 -1;36247 -1;45300 -1;45718 -1;4194\
    9 -2;42324 -2;46441 -2;46564 -2;46443 -1;46566 -1;47319 -1;47334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14640 B16704.248;27030 B16704.257;29896 B16704.208;38834 B16704.236;41106 B16704.209;33953 B16\
    704.273;36244 B16704.265;41968 B16704.237;42327 B16704.211;38858 B16704.275;41114 B16704.266;4\
    5298 B16704.238;45715 B16704.213;45328 B16704.274;45723 B16704.267;46436 B16704.239;46559 B167\
    04.215;33956 B16704.259;36247 B16704.224;45300 B16704.244;45718 B16704.225;41949 B16704.255;42\
    324 B16704.226;46441 B16704.272;46564 B16704.269;41949 B16704.260;42324 B16704.228;46441 B1670\
    4.293;46564 B16704.292;46443 B16704.256;46566 B16704.230;47319 B16704.247;47334 B16704.231"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14639 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2376851) 67108864, degreeTerms% "14639 1;14640 \
    -1;27030 -1;29896 -1;38834 -1;41106 -1;38858 -1;41114 -1;45298 -1;45715 -1;33953 -1;36244 -1;4\
    1968 -1;42327 -1;45328 -1;45723 -1;46436 -1;46559 -1;33956 -1;36247 -1;45300 -1;45718 -1;4194\
    9 -2;42324 -2;46441 -2;46564 -2;46443 -1;46566 -1;47319 -1;47334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14640 B16704.248;27030 B16704.257;29896 B16704.208;38834 B16704.236;41106 B16704.209;33953 B16\
    704.273;36244 B16704.265;41968 B16704.237;42327 B16704.211;38858 B16704.275;41114 B16704.266;4\
    5298 B16704.238;45715 B16704.213;45328 B16704.274;45723 B16704.267;46436 B16704.239;46559 B167\
    04.215;33956 B16704.259;36247 B16704.224;45300 B16704.244;45718 B16704.225;41949 B16704.255;42\
    324 B16704.226;46441 B16704.272;46564 B16704.269;41949 B16704.260;42324 B16704.228;46441 B1670\
    4.293;46564 B16704.292;46443 B16704.256;46566 B16704.230;47319 B16704.247;47334 B16704.231"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14644 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1047285) 33554432, degreeTerms% "14644 1;14648 \
    -1;25737 -1;29894 -2;36242 -1;29895 -2;36243 -2;41108 -2;42320 -2;41111 -1;45716 -2;46560 -1;2\
    9903 -1;41113 -2;45722 -1;36249 -2;42322 -2;45717 -2;46561 -2;42333 -1;46569 -2;47335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14648 B16704.199;25737 B16704.200;29894 B16704.201;29894 B16704.202;36242 B16704.203;29895 B16\
    704.204;36243 B16704.295;41108 B16704.206;42320 B16704.207;29895 B16704.208;41108 B16704.209;3\
    6243 B16704.265;42320 B16704.211;41111 B16704.212;45716 B16704.213;45716 B16704.214;46560 B167\
    04.215;29903 B16704.216;41113 B16704.217;41113 B16704.218;45722 B16704.219;36249 B16704.220;42\
    322 B16704.221;45717 B16704.222;46561 B16704.296;36249 B16704.224;45717 B16704.225;42322 B1670\
    4.226;46561 B16704.269;42333 B16704.228;46569 B16704.229;46569 B16704.230;47335 B16704.231"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14644 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-440015) 16777216, degreeTerms% "14644 1;14647 -\
    1;27028 -1;29894 -1;33947 -1;36242 -1;33948 -1;36243 -1;41945 -2;42320 -2;38838 -1;41108 -1;45\
    302 -1;45716 -1;46437 -1;46560 -1;38857 -1;41113 -1;45322 -1;45722 -1;41947 -1;42322 -1;46438 \
    -2;46561 -2;45308 -1;45717 -1;46446 -1;46569 -1;47320 -1;47335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14647 B16704.261;27028 B16704.232;29894 B16704.201;33947 B16704.233;36242 B16704.203;33948 B16\
    704.297;36243 B16704.295;41945 B16704.235;42320 B16704.207;38838 B16704.236;41108 B16704.209;4\
    1945 B16704.237;42320 B16704.211;45302 B16704.238;45716 B16704.213;46437 B16704.239;46560 B167\
    04.215;38857 B16704.240;41113 B16704.217;45322 B16704.241;45722 B16704.219;41947 B16704.242;42\
    322 B16704.221;46438 B16704.298;46561 B16704.296;45308 B16704.244;45717 B16704.225;46438 B1670\
    4.272;46561 B16704.269;46446 B16704.246;46569 B16704.229;47320 B16704.247;47335 B16704.231"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14644 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-440015) 16777216, degreeTerms% "14644 1;14647 \
    -1;27028 -1;29894 -1;33947 -1;36242 -1;38838 -1;41108 -1;41945 -2;42320 -2;33948 -1;36243 -1;4\
    5302 -1;45716 -1;46437 -1;46560 -1;38857 -1;41113 -1;45322 -1;45722 -1;45308 -1;45717 -1;4643\
    8 -2;46561 -2;41947 -1;42322 -1;46446 -1;46569 -1;47320 -1;47335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14647 B16704.261;27028 B16704.232;29894 B16704.201;33947 B16704.233;36242 B16704.203;33948 B16\
    704.297;36243 B16704.295;41945 B16704.235;42320 B16704.207;38838 B16704.236;41108 B16704.209;4\
    1945 B16704.237;42320 B16704.211;45302 B16704.238;45716 B16704.213;46437 B16704.239;46560 B167\
    04.215;38857 B16704.240;41113 B16704.217;45322 B16704.241;45722 B16704.219;41947 B16704.242;42\
    322 B16704.221;46438 B16704.298;46561 B16704.296;45308 B16704.244;45717 B16704.225;46438 B1670\
    4.272;46561 B16704.269;46446 B16704.246;46569 B16704.229;47320 B16704.247;47335 B16704.231"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14644 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2041581) 67108864, degreeTerms% "14644 1;1\
    4646 -1;27029 -1;29895 -1;33948 -1;36243 -1;38838 -1;41108 -1;41945 -1;42320 -1;38852 -1;4\
    1111 -1;45302 -2;45716 -2;46437 -1;46560 -1;33961 -1;36249 -1;41947 -1;42322 -1;45308 -1;4\
    5717 -1;46438 -1;46561 -1;41974 -1;42333 -1;46446 -2;46569 -2;47320 -1;47335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14646 B16704.261;27029 B16704.262;29895 B16704.204;33948 B16704.297;36243 B16704.295;38838 B16\
    704.250;41108 B16704.206;41945 B16704.235;42320 B16704.207;38852 B16704.258;41111 B16704.212;4\
    5302 B16704.238;45716 B16704.213;45302 B16704.252;45716 B16704.214;46437 B16704.239;46560 B167\
    04.215;33961 B16704.263;36249 B16704.220;41947 B16704.242;42322 B16704.221;45308 B16704.254;45\
    717 B16704.222;46438 B16704.298;46561 B16704.296;41974 B16704.260;42333 B16704.228;46446 B1670\
    4.246;46569 B16704.229;46446 B16704.256;46569 B16704.230;47320 B16704.247;47335 B16704.231"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14644 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2041581) 67108864, degreeTerms% "14644 1;1\
    4646 -1;27029 -1;29895 -1;38838 -1;41108 -1;33948 -1;36243 -1;41945 -1;42320 -1;38852 -1;4\
    1111 -1;45302 -2;45716 -2;46437 -1;46560 -1;33961 -1;36249 -1;45308 -1;45717 -1;41947 -1;4\
    2322 -1;46438 -1;46561 -1;41974 -1;42333 -1;46446 -2;46569 -2;47320 -1;47335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14646 B16704.261;27029 B16704.262;29895 B16704.204;33948 B16704.297;36243 B16704.295;38838 B16\
    704.250;41108 B16704.206;41945 B16704.235;42320 B16704.207;38852 B16704.258;41111 B16704.212;4\
    5302 B16704.238;45716 B16704.213;45302 B16704.252;45716 B16704.214;46437 B16704.239;46560 B167\
    04.215;33961 B16704.263;36249 B16704.220;41947 B16704.242;42322 B16704.221;45308 B16704.254;45\
    717 B16704.222;46438 B16704.298;46561 B16704.296;41974 B16704.260;42333 B16704.228;46446 B1670\
    4.246;46569 B16704.229;46446 B16704.256;46569 B16704.230;47320 B16704.247;47335 B16704.231"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7071, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14644 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-544069) 33554432, degreeTerms% "14644 1;14645 \
    -1;27051 -1;29903 -1;38857 -2;41113 -2;45322 -1;45722 -1;33961 -2;36249 -2;41947 -2;42322 -2;4\
    5308 -2;45717 -2;46438 -2;46561 -2;41974 -1;42333 -1;46446 -2;46569 -2;47320 -1;47335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14645 B16704.199;27051 B16704.264;29903 B16704.216;38857 B16704.240;41113 B16704.217;38857 B16\
    704.253;41113 B16704.218;45322 B16704.241;45722 B16704.219;33961 B16704.263;36249 B16704.220;4\
    1947 B16704.242;42322 B16704.221;45308 B16704.254;45717 B16704.222;46438 B16704.298;46561 B167\
    04.296;33961 B16704.259;36249 B16704.224;45308 B16704.244;45717 B16704.225;41947 B16704.255;42\
    322 B16704.226;46438 B16704.272;46561 B16704.269;41974 B16704.260;42333 B16704.228;46446 B1670\
    4.246;46569 B16704.229;46446 B16704.256;46569 B16704.230;47320 B16704.247;47335 B16704.231"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07071.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14649 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (573465) 33554432, degreeTerms% "14649 1;14652 -\
    1;26282 -1;29988 -1;29999 -1;36251 -1;33336 -1;36267 -1;41186 -2;42454 -2;33353 -1;41198 -1;36\
    276 -1;42478 -1;45108 -1;45774 -1;45781 -2;46609 -2;37230 -1;41236 -1;41243 -1;45800 -1;46364 \
    -1;46629 -1;41254 -1;46388 -1;42501 -1;46651 -1;46659 -1;47346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14652 B16704.299;26282 B16704.300;29988 B16704.301;29999 B16704.302;36251 B16704.303;33336 B16\
    704.304;36267 B16704.305;41186 B16704.306;42454 B16704.307;33353 B16704.308;41198 B16704.309;3\
    6276 B16704.310;42478 B16704.311;45108 B16704.312;45774 B16704.313;45781 B16704.314;46609 B167\
    04.315;37230 B16704.316;41236 B16704.317;41243 B16704.318;45800 B16704.319;41186 B16704.320;42\
    454 B16704.321;46364 B16704.322;46629 B16704.323;41254 B16704.324;46388 B16704.325;42501 B1670\
    4.326;46651 B16704.327;45781 B16704.328;46609 B16704.329;46659 B16704.330;47346 B16704.331"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14649 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-231737) 33554432, degreeTerms% "14649 1;14653 \
    -1;26303 -1;29988 -2;33367 -2;36251 -2;36267 -1;41236 -2;42454 -2;37245 -1;41198 -2;41263 -2;4\
    2478 -2;45774 -1;46388 -2;46609 -2;45126 -1;45800 -2;46629 -1;45809 -1;46651 -2;47346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "14653 B16704.332;26303 B16704.333;29988 B16704.301;33367 B16704.334;36251 B16704.303;29988 B16\
    704.335;36267 B16704.305;41236 B16704.336;42454 B16704.307;37245 B16704.337;41198 B16704.309;4\
    1263 B16704.338;42478 B16704.311;41198 B16704.339;45774 B16704.313;46388 B16704.340;46609 B167\
    04.315;33367 B16704.341;41236 B16704.317;45126 B16704.342;45800 B16704.319;36251 B16704.343;42\
    454 B16704.321;45800 B16704.344;46629 B16704.323;41263 B16704.345;46388 B16704.325;45809 B1670\
    4.346;46651 B16704.327;42478 B16704.347;46609 B16704.329;46651 B16704.348;47346 B16704.331"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16880
end
end
