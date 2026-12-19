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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows11712
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068

public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P065

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0188 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12032


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2186041) 67108864, degreeTerms% "09904 1;09\
    907 -1;22256 -1;24950 -1;27748 -1;28739 -1;28339 -1;28813 -1;31428 -1;31561 -1;23712 -1;32\
    746 -1;33199 -1;37150 -1;38463 -1;38565 -1;39212 -1;39381 -1;28703 -1;34976 -1;38519 -1;38\
    637 -1;37280 -1;37416 -1;39469 -1;39651 -1;33556 -1;39309 -1;40390 -1;41522 -1;41576 -1;41\
    625 -1;41707 -1;41812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09907 B11904.82;22256 B11904.139;24950 B11904.87;27748 B11904.117;28739 B11904.88;28339 B11904\
    .132;28813 B11904.89;31428 B11904.118;31561 B11904.90;23712 B11904.140;32746 B11904.95;33199 B\
    11904.121;37150 B11904.96;38463 B11904.134;38565 B11904.97;39212 B11904.122;39381 B11904.98;28\
    703 B11904.141;34976 B11904.103;38519 B11904.125;38637 B11904.104;37280 B11904.136;37416 B1190\
    4.146;39469 B11904.126;39651 B11904.106;33556 B11904.142;39309 B11904.111;40390 B11904.129;415\
    22 B11904.112;41576 B11904.138;41625 B11904.113;41707 B11904.130;41812 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1099837) 67108864, degreeTerms% "09904 1;09\
    906 -1;22709 -1;27555 -1;27847 -1;29765 -1;32165 -1;32379 -1;33343 -1;33607 -1;23712 -1;32\
    746 -1;33199 -1;37150 -1;38463 -1;38565 -1;39212 -1;39381 -1;31376 -1;38796 -1;39123 -1;40\
    923 -1;40971 -1;41034 -1;41209 -1;41300 -1;33556 -1;39309 -1;40390 -1;41522 -1;41576 -1;41\
    625 -1;41707 -1;41812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09906 B11904.82;22709 B11904.143;27555 B11904.91;27847 B11904.119;29765 B11904.92;32165 B11904\
    .133;32379 B11904.93;33343 B11904.120;33607 B11904.94;23712 B11904.140;32746 B11904.95;33199 B\
    11904.121;37150 B11904.96;38463 B11904.134;38565 B11904.97;39212 B11904.122;39381 B11904.98;31\
    376 B11904.144;38796 B11904.107;39123 B11904.127;40923 B11904.108;40971 B11904.137;41034 B1190\
    4.109;41209 B11904.128;41300 B11904.110;33556 B11904.142;39309 B11904.111;40390 B11904.129;415\
    22 B11904.112;41576 B11904.138;41625 B11904.113;41707 B11904.130;41812 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-510275) 16777216, degreeTerms% "09904 1;09905 -\
    1;26012 -1;27662 -1;32237 -1;32444 -1;29127 -1;29840 -1;33404 -1;33704 -1;28703 -1;34976 -1;38\
    519 -1;38637 -1;37280 -1;37416 -1;39469 -1;39651 -1;31376 -1;38796 -1;39123 -1;40923 -1;40971 \
    -1;41034 -1;41209 -1;41300 -1;33556 -1;39309 -1;40390 -1;41522 -1;41576 -1;41625 -1;41707 -1;4\
    1812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09905 B11904.82;26012 B11904.145;27662 B11904.99;32237 B11904.123;32444 B11904.100;29127 B1190\
    4.135;29840 B11904.101;33404 B11904.124;33704 B11904.102;28703 B11904.141;34976 B11904.103;385\
    19 B11904.125;38637 B11904.104;37280 B11904.136;37416 B11904.146;39469 B11904.126;39651 B11904\
    .106;31376 B11904.144;38796 B11904.107;39123 B11904.127;40923 B11904.108;40971 B11904.137;4103\
    4 B11904.109;41209 B11904.128;41300 B11904.110;33556 B11904.142;39309 B11904.111;40390 B11904.\
    129;41522 B11904.112;41576 B11904.138;41625 B11904.113;41707 B11904.130;41812 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09911 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (284437) 67108864, degreeTerms% "09911 1;0991\
    7 -1;18316 -1;20252 -1;20291 -1;21206 -1;24951 -1;28740 -1;28806 -1;31562 -1;27558 -1;2976\
    8 -1;32382 -1;33609 -1;32750 -1;37152 -1;38566 -1;39382 -1;27638 -1;32430 -1;29824 -1;3368\
    7 -1;34970 -1;38631 -1;37408 -1;39642 -1;38802 -1;40925 -1;41026 -1;41301 -1;39312 -1;4152\
    3 -1;41618 -1;41813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09917 B11904.82;18316 B11904.83;20252 B11904.84;20291 B11904.85;21206 B11904.86;24951 B11904.8\
    7;28740 B11904.88;28806 B11904.89;31562 B11904.90;27558 B11904.91;29768 B11904.92;32382 B11904\
    .93;33609 B11904.94;32750 B11904.95;37152 B11904.96;38566 B11904.97;39382 B11904.98;27638 B119\
    04.99;32430 B11904.100;29824 B11904.152;33687 B11904.102;34970 B11904.103;38631 B11904.104;374\
    08 B11904.146;39642 B11904.106;38802 B11904.107;40925 B11904.108;41026 B11904.109;41301 B11904\
    .110;39312 B11904.111;41523 B11904.112;41618 B11904.113;41813 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09911 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-343903) 67108864, degreeTerms% "09911 1;09916 -\
    1;19089 -1;20252 -1;21116 -1;21206 -1;27749 -1;28740 -1;31429 -1;31562 -1;27851 -1;29768 -1;33\
    345 -1;33609 -1;33205 -1;37152 -1;39213 -1;39382 -1;32222 -1;32430 -1;33387 -1;33687 -1;38512 \
    -1;38631 -1;39460 -1;39642 -1;39132 -1;40925 -1;41210 -1;41301 -1;40396 -1;41523 -1;41708 -1;4\
    1813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09916 B11904.82;19089 B11904.115;20252 B11904.84;21116 B11904.116;21206 B11904.86;27749 B11904\
    .117;28740 B11904.88;31429 B11904.118;31562 B11904.90;27851 B11904.119;29768 B11904.92;33345 B\
    11904.120;33609 B11904.94;33205 B11904.121;37152 B11904.96;39213 B11904.122;39382 B11904.98;32\
    222 B11904.123;32430 B11904.100;33387 B11904.124;33687 B11904.102;38512 B11904.125;38631 B1190\
    4.104;39460 B11904.126;39642 B11904.106;39132 B11904.127;40925 B11904.108;41210 B11904.128;413\
    01 B11904.110;40396 B11904.129;41523 B11904.112;41708 B11904.130;41813 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09911 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (65385) 4194304, degreeTerms% "09911 1;09915 \
    -1;19541 -1;20291 -1;21116 -1;21206 -1;28332 -1;28806 -1;31429 -1;31562 -1;32167 -1;32382 \
    -1;33345 -1;33609 -1;38464 -1;38566 -1;39213 -1;39382 -1;29112 -1;29824 -1;33387 -1;33687 \
    -1;37263 -1;37408 -1;39460 -1;39642 -1;40963 -1;41026 -1;41210 -1;41301 -1;41569 -1;41618 \
    -1;41708 -1;41813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09915 B11904.82;19541 B11904.131;20291 B11904.85;21116 B11904.116;21206 B11904.86;28332 B11904\
    .132;28806 B11904.89;31429 B11904.118;31562 B11904.90;32167 B11904.133;32382 B11904.93;33345 B\
    11904.120;33609 B11904.94;38464 B11904.134;38566 B11904.97;39213 B11904.122;39382 B11904.98;29\
    112 B11904.135;29824 B11904.152;33387 B11904.124;33687 B11904.102;37263 B11904.136;37408 B1190\
    4.146;39460 B11904.126;39642 B11904.106;40963 B11904.137;41026 B11904.109;41210 B11904.128;413\
    01 B11904.110;41569 B11904.138;41618 B11904.113;41708 B11904.130;41813 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09911 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-195) 16384, degreeTerms% "09911 1;09914 -1;\
    22259 -1;24951 -1;27749 -1;28740 -1;28332 -1;28806 -1;31429 -1;31562 -1;23715 -1;32750 -1;\
    33205 -1;37152 -1;38464 -1;38566 -1;39213 -1;39382 -1;28691 -1;34970 -1;38512 -1;38631 -1;\
    37263 -1;37408 -1;39460 -1;39642 -1;33559 -1;39312 -1;40396 -1;41523 -1;41569 -1;41618 -1;\
    41708 -1;41813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09914 B11904.82;22259 B11904.139;24951 B11904.87;27749 B11904.117;28740 B11904.88;28332 B11904\
    .132;28806 B11904.89;31429 B11904.118;31562 B11904.90;23715 B11904.140;32750 B11904.95;33205 B\
    11904.121;37152 B11904.96;38464 B11904.134;38566 B11904.97;39213 B11904.122;39382 B11904.98;28\
    691 B11904.141;34970 B11904.103;38512 B11904.125;38631 B11904.104;37263 B11904.136;37408 B1190\
    4.146;39460 B11904.126;39642 B11904.106;33559 B11904.142;39312 B11904.111;40396 B11904.129;415\
    23 B11904.112;41569 B11904.138;41618 B11904.113;41708 B11904.130;41813 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09911 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (317653) 67108864, degreeTerms% "09911 1;0991\
    3 -1;22716 -1;27558 -1;27851 -1;29768 -1;32167 -1;32382 -1;33345 -1;33609 -1;23715 -1;3275\
    0 -1;33205 -1;37152 -1;38464 -1;38566 -1;39213 -1;39382 -1;31378 -1;38802 -1;39132 -1;4092\
    5 -1;40963 -1;41026 -1;41210 -1;41301 -1;33559 -1;39312 -1;40396 -1;41523 -1;41569 -1;4161\
    8 -1;41708 -1;41813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09913 B11904.82;22716 B11904.143;27558 B11904.91;27851 B11904.119;29768 B11904.92;32167 B11904\
    .133;32382 B11904.93;33345 B11904.120;33609 B11904.94;23715 B11904.140;32750 B11904.95;33205 B\
    11904.121;37152 B11904.96;38464 B11904.134;38566 B11904.97;39213 B11904.122;39382 B11904.98;31\
    378 B11904.149;38802 B11904.107;39132 B11904.127;40925 B11904.108;40963 B11904.137;41026 B1190\
    4.109;41210 B11904.128;41301 B11904.110;33559 B11904.142;39312 B11904.111;40396 B11904.129;415\
    23 B11904.112;41569 B11904.138;41618 B11904.113;41708 B11904.130;41813 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09911 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1693391) 67108864, degreeTerms% "09911 1;09\
    912 -1;25986 -1;27638 -1;32222 -1;32430 -1;29112 -1;29824 -1;33387 -1;33687 -1;28691 -1;34\
    970 -1;38512 -1;38631 -1;37263 -1;37408 -1;39460 -1;39642 -1;31378 -1;38802 -1;39132 -1;40\
    925 -1;40963 -1;41026 -1;41210 -1;41301 -1;33559 -1;39312 -1;40396 -1;41523 -1;41569 -1;41\
    618 -1;41708 -1;41813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09912 B11904.82;25986 B11904.145;27638 B11904.99;32222 B11904.123;32430 B11904.100;29112 B1190\
    4.135;29824 B11904.152;33387 B11904.124;33687 B11904.102;28691 B11904.141;34970 B11904.103;385\
    12 B11904.125;38631 B11904.104;37263 B11904.136;37408 B11904.146;39460 B11904.126;39642 B11904\
    .106;31378 B11904.149;38802 B11904.107;39132 B11904.127;40925 B11904.108;40963 B11904.137;4102\
    6 B11904.109;41210 B11904.128;41301 B11904.110;33559 B11904.142;39312 B11904.111;40396 B11904.\
    129;41523 B11904.112;41569 B11904.138;41618 B11904.113;41708 B11904.130;41813 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09918 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1163067) 16777216, degreeTerms% "09918 1;09\
    924 -1;18318 -1;20253 -1;20301 -1;21207 -1;24953 -1;28741 -1;28817 -1;31563 -1;27562 -1;29\
    769 -1;32383 -1;33611 -1;32722 -1;37153 -1;38567 -1;39384 -1;27668 -1;32448 -1;29844 -1;33\
    710 -1;34979 -1;38641 -1;37420 -1;39658 -1;38800 -1;40927 -1;41040 -1;41306 -1;39292 -1;41\
    526 -1;41629 -1;41814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09924 B11904.82;18318 B11904.83;20253 B11904.84;20301 B11904.85;21207 B11904.86;24953 B11904.8\
    7;28741 B11904.88;28817 B11904.89;31563 B11904.90;27562 B11904.91;29769 B11904.92;32383 B11904\
    .93;33611 B11904.94;32722 B11904.95;37153 B11904.96;38567 B11904.97;39384 B11904.98;27668 B119\
    04.99;32448 B11904.100;29844 B11904.101;33710 B11904.102;34979 B11904.103;38641 B11904.104;374\
    20 B11904.146;39658 B11904.106;38800 B11904.107;40927 B11904.108;41040 B11904.109;41306 B11904\
    .110;39292 B11904.111;41526 B11904.112;41629 B11904.113;41814 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09918 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4599595) 67108864, degreeTerms% "09918 1;0\
    9923 -1;19066 -1;20253 -1;21110 -1;21207 -1;27733 -1;28741 -1;31430 -1;31563 -1;27826 -1;2\
    9769 -1;33347 -1;33611 -1;33165 -1;37153 -1;39215 -1;39384 -1;32242 -1;32448 -1;33410 -1;3\
    3710 -1;38498 -1;38641 -1;39476 -1;39658 -1;39126 -1;40927 -1;41215 -1;41306 -1;40368 -1;4\
    1526 -1;41709 -1;41814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09923 B11904.82;19066 B11904.115;20253 B11904.84;21110 B11904.150;21207 B11904.86;27733 B11904\
    .154;28741 B11904.88;31430 B11904.118;31563 B11904.90;27826 B11904.119;29769 B11904.92;33347 B\
    11904.120;33611 B11904.94;33165 B11904.121;37153 B11904.96;39215 B11904.122;39384 B11904.98;32\
    242 B11904.123;32448 B11904.100;33410 B11904.124;33710 B11904.102;38498 B11904.155;38641 B1190\
    4.104;39476 B11904.126;39658 B11904.106;39126 B11904.127;40927 B11904.108;41215 B11904.128;413\
    06 B11904.110;40368 B11904.129;41526 B11904.112;41709 B11904.130;41814 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09918 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2594419) 33554432, degreeTerms% "09918 1;0\
    9922 -1;19545 -1;20301 -1;21110 -1;21207 -1;28343 -1;28817 -1;31430 -1;31563 -1;32168 -1;3\
    2383 -1;33347 -1;33611 -1;38465 -1;38567 -1;39215 -1;39384 -1;29130 -1;29844 -1;33410 -1;3\
    3710 -1;37285 -1;37420 -1;39476 -1;39658 -1;40975 -1;41040 -1;41215 -1;41306 -1;41580 -1;4\
    1629 -1;41709 -1;41814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09922 B11904.82;19545 B11904.131;20301 B11904.85;21110 B11904.150;21207 B11904.86;28343 B11904\
    .132;28817 B11904.89;31430 B11904.118;31563 B11904.90;32168 B11904.133;32383 B11904.93;33347 B\
    11904.120;33611 B11904.94;38465 B11904.134;38567 B11904.97;39215 B11904.122;39384 B11904.98;29\
    130 B11904.135;29844 B11904.101;33410 B11904.124;33710 B11904.102;37285 B11904.136;37420 B1190\
    4.146;39476 B11904.126;39658 B11904.106;40975 B11904.148;41040 B11904.109;41215 B11904.128;413\
    06 B11904.110;41580 B11904.138;41629 B11904.113;41709 B11904.130;41814 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09918 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1024483) 16777216, degreeTerms% "09918 1;0\
    9921 -1;22238 -1;24953 -1;27733 -1;28741 -1;28343 -1;28817 -1;31430 -1;31563 -1;23699 -1;3\
    2722 -1;33165 -1;37153 -1;38465 -1;38567 -1;39215 -1;39384 -1;28670 -1;34979 -1;38498 -1;3\
    8641 -1;37285 -1;37420 -1;39476 -1;39658 -1;33532 -1;39292 -1;40368 -1;41526 -1;41580 -1;4\
    1629 -1;41709 -1;41814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09921 B11904.82;22238 B11904.139;24953 B11904.87;27733 B11904.154;28741 B11904.88;28343 B11904\
    .132;28817 B11904.89;31430 B11904.118;31563 B11904.90;23699 B11904.140;32722 B11904.95;33165 B\
    11904.121;37153 B11904.96;38465 B11904.134;38567 B11904.97;39215 B11904.122;39384 B11904.98;28\
    670 B11904.141;34979 B11904.103;38498 B11904.155;38641 B11904.104;37285 B11904.136;37420 B1190\
    4.146;39476 B11904.126;39658 B11904.106;33532 B11904.142;39292 B11904.111;40368 B11904.129;415\
    26 B11904.112;41580 B11904.138;41629 B11904.113;41709 B11904.130;41814 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09918 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5539081) 67108864, degreeTerms% "09918 1;0\
    9920 -1;22713 -1;27562 -1;27826 -1;29769 -1;32168 -1;32383 -1;33347 -1;33611 -1;23699 -1;3\
    2722 -1;33165 -1;37153 -1;38465 -1;38567 -1;39215 -1;39384 -1;31379 -1;38800 -1;39126 -1;4\
    0927 -1;40975 -1;41040 -1;41215 -1;41306 -1;33532 -1;39292 -1;40368 -1;41526 -1;41580 -1;4\
    1629 -1;41709 -1;41814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09920 B11904.82;22713 B11904.143;27562 B11904.91;27826 B11904.119;29769 B11904.92;32168 B11904\
    .133;32383 B11904.93;33347 B11904.120;33611 B11904.94;23699 B11904.140;32722 B11904.95;33165 B\
    11904.121;37153 B11904.96;38465 B11904.134;38567 B11904.97;39215 B11904.122;39384 B11904.98;31\
    379 B11904.144;38800 B11904.107;39126 B11904.127;40927 B11904.108;40975 B11904.148;41040 B1190\
    4.109;41215 B11904.128;41306 B11904.110;33532 B11904.142;39292 B11904.111;40368 B11904.129;415\
    26 B11904.112;41580 B11904.138;41629 B11904.113;41709 B11904.130;41814 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09918 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-665923) 8388608, degreeTerms% "09918 1;09919 -\
    1;26015 -1;27668 -1;32242 -1;32448 -1;29130 -1;29844 -1;33410 -1;33710 -1;28670 -1;34979 -1;38\
    498 -1;38641 -1;37285 -1;37420 -1;39476 -1;39658 -1;31379 -1;38800 -1;39126 -1;40927 -1;40975 \
    -1;41040 -1;41215 -1;41306 -1;33532 -1;39292 -1;40368 -1;41526 -1;41580 -1;41629 -1;41709 -1;4\
    1814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09919 B11904.82;26015 B11904.145;27668 B11904.99;32242 B11904.123;32448 B11904.100;29130 B1190\
    4.135;29844 B11904.101;33410 B11904.124;33710 B11904.102;28670 B11904.141;34979 B11904.103;384\
    98 B11904.155;38641 B11904.104;37285 B11904.136;37420 B11904.146;39476 B11904.126;39658 B11904\
    .106;31379 B11904.144;38800 B11904.107;39126 B11904.127;40927 B11904.108;40975 B11904.148;4104\
    0 B11904.109;41215 B11904.128;41306 B11904.110;33532 B11904.142;39292 B11904.111;40368 B11904.\
    129;41526 B11904.112;41580 B11904.138;41629 B11904.113;41709 B11904.130;41814 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09925 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1233279) 33554432, degreeTerms% "09925 1;0\
    9931 -1;18319 -1;20254 -1;20302 -1;21208 -1;24956 -1;28743 -1;28818 -1;31564 -1;27563 -1;2\
    9771 -1;32384 -1;33612 -1;32752 -1;37155 -1;38568 -1;39385 -1;27664 -1;32447 -1;29843 -1;3\
    3709 -1;34980 -1;38642 -1;37421 -1;39659 -1;38805 -1;40928 -1;41041 -1;41307 -1;39316 -1;4\
    1527 -1;41630 -1;41815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09931 B11904.82;18319 B11904.83;20254 B11904.84;20302 B11904.85;21208 B11904.86;24956 B11904.8\
    7;28743 B11904.88;28818 B11904.89;31564 B11904.90;27563 B11904.91;29771 B11904.92;32384 B11904\
    .93;33612 B11904.94;32752 B11904.95;37155 B11904.96;38568 B11904.97;39385 B11904.98;27664 B119\
    04.99;32447 B11904.100;29843 B11904.101;33709 B11904.102;34980 B11904.103;38642 B11904.104;374\
    21 B11904.146;39659 B11904.106;38805 B11904.107;40928 B11904.108;41041 B11904.109;41307 B11904\
    .110;39316 B11904.111;41527 B11904.112;41630 B11904.113;41815 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12048


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09925 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3601313) 67108864, degreeTerms% "09925 1;09\
    930 -1;19073 -1;20254 -1;21118 -1;21208 -1;27741 -1;28743 -1;31432 -1;31564 -1;27834 -1;29\
    771 -1;33348 -1;33612 -1;33203 -1;37155 -1;39216 -1;39385 -1;32240 -1;32447 -1;33409 -1;33\
    709 -1;38523 -1;38642 -1;39477 -1;39659 -1;39129 -1;40928 -1;41216 -1;41307 -1;40393 -1;41\
    527 -1;41710 -1;41815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09930 B11904.82;19073 B11904.115;20254 B11904.84;21118 B11904.116;21208 B11904.86;27741 B11904\
    .154;28743 B11904.88;31432 B11904.118;31564 B11904.90;27834 B11904.119;29771 B11904.92;33348 B\
    11904.120;33612 B11904.94;33203 B11904.121;37155 B11904.96;39216 B11904.122;39385 B11904.98;32\
    240 B11904.123;32447 B11904.100;33409 B11904.124;33709 B11904.102;38523 B11904.125;38642 B1190\
    4.104;39477 B11904.126;39659 B11904.106;39129 B11904.127;40928 B11904.108;41216 B11904.128;413\
    07 B11904.110;40393 B11904.129;41527 B11904.112;41710 B11904.130;41815 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09925 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2074035) 33554432, degreeTerms% "09925 1;09\
    929 -1;19546 -1;20302 -1;21118 -1;21208 -1;28344 -1;28818 -1;31432 -1;31564 -1;32169 -1;32\
    384 -1;33348 -1;33612 -1;38466 -1;38568 -1;39216 -1;39385 -1;29128 -1;29843 -1;33409 -1;33\
    709 -1;37287 -1;37421 -1;39477 -1;39659 -1;40975 -1;41041 -1;41216 -1;41307 -1;41581 -1;41\
    630 -1;41710 -1;41815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09929 B11904.82;19546 B11904.131;20302 B11904.85;21118 B11904.116;21208 B11904.86;28344 B11904\
    .132;28818 B11904.89;31432 B11904.118;31564 B11904.90;32169 B11904.133;32384 B11904.93;33348 B\
    11904.120;33612 B11904.94;38466 B11904.134;38568 B11904.97;39216 B11904.122;39385 B11904.98;29\
    128 B11904.135;29843 B11904.101;33409 B11904.124;33709 B11904.102;37287 B11904.136;37421 B1190\
    4.146;39477 B11904.126;39659 B11904.106;40975 B11904.137;41041 B11904.109;41216 B11904.128;413\
    07 B11904.110;41581 B11904.138;41630 B11904.113;41710 B11904.130;41815 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09925 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5801141) 67108864, degreeTerms% "09925 1;09\
    928 -1;22260 -1;24956 -1;27741 -1;28743 -1;28344 -1;28818 -1;31432 -1;31564 -1;23716 -1;32\
    752 -1;33203 -1;37155 -1;38466 -1;38568 -1;39216 -1;39385 -1;28696 -1;34980 -1;38523 -1;38\
    642 -1;37287 -1;37421 -1;39477 -1;39659 -1;33560 -1;39316 -1;40393 -1;41527 -1;41581 -1;41\
    630 -1;41710 -1;41815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09928 B11904.82;22260 B11904.139;24956 B11904.87;27741 B11904.154;28743 B11904.88;28344 B11904\
    .132;28818 B11904.89;31432 B11904.118;31564 B11904.90;23716 B11904.140;32752 B11904.95;33203 B\
    11904.121;37155 B11904.96;38466 B11904.134;38568 B11904.97;39216 B11904.122;39385 B11904.98;28\
    696 B11904.141;34980 B11904.103;38523 B11904.125;38642 B11904.104;37287 B11904.136;37421 B1190\
    4.146;39477 B11904.126;39659 B11904.106;33560 B11904.142;39316 B11904.111;40393 B11904.129;415\
    27 B11904.112;41581 B11904.138;41630 B11904.113;41710 B11904.130;41815 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09925 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3211033) 67108864, degreeTerms% "09925 1;09\
    927 -1;22717 -1;27563 -1;27834 -1;29771 -1;32169 -1;32384 -1;33348 -1;33612 -1;23716 -1;32\
    752 -1;33203 -1;37155 -1;38466 -1;38568 -1;39216 -1;39385 -1;31379 -1;38805 -1;39129 -1;40\
    928 -1;40975 -1;41041 -1;41216 -1;41307 -1;33560 -1;39316 -1;40393 -1;41527 -1;41581 -1;41\
    630 -1;41710 -1;41815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09927 B11904.82;22717 B11904.143;27563 B11904.91;27834 B11904.119;29771 B11904.92;32169 B11904\
    .133;32384 B11904.93;33348 B11904.120;33612 B11904.94;23716 B11904.140;32752 B11904.95;33203 B\
    11904.121;37155 B11904.96;38466 B11904.134;38568 B11904.97;39216 B11904.122;39385 B11904.98;31\
    379 B11904.149;38805 B11904.107;39129 B11904.127;40928 B11904.108;40975 B11904.137;41041 B1190\
    4.109;41216 B11904.128;41307 B11904.110;33560 B11904.142;39316 B11904.111;40393 B11904.129;415\
    27 B11904.112;41581 B11904.138;41630 B11904.113;41710 B11904.130;41815 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09925 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3275145) 33554432, degreeTerms% "09925 1;09\
    926 -1;25994 -1;27664 -1;32240 -1;32447 -1;29128 -1;29843 -1;33409 -1;33709 -1;28696 -1;34\
    980 -1;38523 -1;38642 -1;37287 -1;37421 -1;39477 -1;39659 -1;31379 -1;38805 -1;39129 -1;40\
    928 -1;40975 -1;41041 -1;41216 -1;41307 -1;33560 -1;39316 -1;40393 -1;41527 -1;41581 -1;41\
    630 -1;41710 -1;41815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09926 B11904.82;25994 B11904.145;27664 B11904.99;32240 B11904.123;32447 B11904.100;29128 B1190\
    4.135;29843 B11904.101;33409 B11904.124;33709 B11904.102;28696 B11904.141;34980 B11904.103;385\
    23 B11904.125;38642 B11904.104;37287 B11904.136;37421 B11904.146;39477 B11904.126;39659 B11904\
    .106;31379 B11904.149;38805 B11904.107;39129 B11904.127;40928 B11904.108;40975 B11904.137;4104\
    1 B11904.109;41216 B11904.128;41307 B11904.110;33560 B11904.142;39316 B11904.111;40393 B11904.\
    129;41527 B11904.112;41581 B11904.138;41630 B11904.113;41710 B11904.130;41815 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09932 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3525393) 67108864, degreeTerms% "09932 1;09\
    938 -1;18320 -1;20255 -1;20298 -1;21209 -1;24954 -1;28744 -1;28814 -1;31565 -1;27564 -1;29\
    774 -1;32387 -1;33615 -1;32739 -1;37157 -1;38572 -1;39389 -1;27666 -1;32445 -1;29841 -1;33\
    706 -1;34978 -1;38638 -1;37417 -1;39653 -1;38801 -1;40932 -1;41038 -1;41308 -1;39301 -1;41\
    528 -1;41627 -1;41816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09938 B11904.82;18320 B11904.83;20255 B11904.84;20298 B11904.85;21209 B11904.86;24954 B11904.8\
    7;28744 B11904.88;28814 B11904.89;31565 B11904.90;27564 B11904.91;29774 B11904.92;32387 B11904\
    .93;33615 B11904.94;32739 B11904.95;37157 B11904.96;38572 B11904.97;39389 B11904.98;27666 B119\
    04.99;32445 B11904.100;29841 B11904.152;33706 B11904.102;34978 B11904.103;38638 B11904.104;374\
    17 B11904.146;39653 B11904.106;38801 B11904.107;40932 B11904.108;41038 B11904.109;41308 B11904\
    .110;39301 B11904.111;41528 B11904.112;41627 B11904.113;41816 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09932 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3993039) 67108864, degreeTerms% "09932 1;09\
    937 -1;19090 -1;20255 -1;21119 -1;21209 -1;27750 -1;28744 -1;31433 -1;31565 -1;27852 -1;29\
    774 -1;33351 -1;33615 -1;33192 -1;37157 -1;39220 -1;39389 -1;32238 -1;32445 -1;33406 -1;33\
    706 -1;38520 -1;38638 -1;39471 -1;39653 -1;39128 -1;40932 -1;41217 -1;41308 -1;40385 -1;41\
    528 -1;41711 -1;41816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09937 B11904.82;19090 B11904.115;20255 B11904.84;21119 B11904.116;21209 B11904.86;27750 B11904\
    .117;28744 B11904.88;31433 B11904.118;31565 B11904.90;27852 B11904.119;29774 B11904.92;33351 B\
    11904.120;33615 B11904.94;33192 B11904.121;37157 B11904.96;39220 B11904.122;39389 B11904.98;32\
    238 B11904.123;32445 B11904.100;33406 B11904.124;33706 B11904.102;38520 B11904.125;38638 B1190\
    4.104;39471 B11904.126;39653 B11904.106;39128 B11904.127;40932 B11904.108;41217 B11904.128;413\
    08 B11904.110;40385 B11904.129;41528 B11904.112;41711 B11904.130;41816 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09932 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2023901) 67108864, degreeTerms% "09932 1;09\
    936 -1;19511 -1;20298 -1;21119 -1;21209 -1;28340 -1;28814 -1;31433 -1;31565 -1;32172 -1;32\
    387 -1;33351 -1;33615 -1;38468 -1;38572 -1;39220 -1;39389 -1;29088 -1;29841 -1;33406 -1;33\
    706 -1;37281 -1;37417 -1;39471 -1;39653 -1;40973 -1;41038 -1;41217 -1;41308 -1;41578 -1;41\
    627 -1;41711 -1;41816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09936 B11904.82;19511 B11904.131;20298 B11904.85;21119 B11904.116;21209 B11904.86;28340 B11904\
    .132;28814 B11904.89;31433 B11904.118;31565 B11904.90;32172 B11904.133;32387 B11904.93;33351 B\
    11904.120;33615 B11904.94;38468 B11904.134;38572 B11904.97;39220 B11904.122;39389 B11904.98;29\
    088 B11904.135;29841 B11904.152;33406 B11904.124;33706 B11904.102;37281 B11904.136;37417 B1190\
    4.146;39471 B11904.126;39653 B11904.106;40973 B11904.137;41038 B11904.109;41217 B11904.128;413\
    08 B11904.110;41578 B11904.138;41627 B11904.113;41711 B11904.130;41816 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09932 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-562467) 33554432, degreeTerms% "09932 1;09935 -\
    1;22245 -1;24954 -1;27750 -1;28744 -1;28340 -1;28814 -1;31433 -1;31565 -1;23706 -1;32739 -1;33\
    192 -1;37157 -1;38468 -1;38572 -1;39220 -1;39389 -1;28678 -1;34978 -1;38520 -1;38638 -1;37281 \
    -1;37417 -1;39471 -1;39653 -1;33549 -1;39301 -1;40385 -1;41528 -1;41578 -1;41627 -1;41711 -1;4\
    1816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09935 B11904.82;22245 B11904.139;24954 B11904.87;27750 B11904.117;28744 B11904.88;28340 B11904\
    .132;28814 B11904.89;31433 B11904.118;31565 B11904.90;23706 B11904.140;32739 B11904.95;33192 B\
    11904.121;37157 B11904.96;38468 B11904.134;38572 B11904.97;39220 B11904.122;39389 B11904.98;28\
    678 B11904.141;34978 B11904.103;38520 B11904.125;38638 B11904.104;37281 B11904.136;37417 B1190\
    4.146;39471 B11904.126;39653 B11904.106;33549 B11904.142;39301 B11904.111;40385 B11904.129;415\
    28 B11904.112;41578 B11904.138;41627 B11904.113;41711 B11904.130;41816 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09932 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-362861) 8388608, degreeTerms% "09932 1;0993\
    4 -1;22714 -1;27564 -1;27852 -1;29774 -1;32172 -1;32387 -1;33351 -1;33615 -1;23706 -1;3273\
    9 -1;33192 -1;37157 -1;38468 -1;38572 -1;39220 -1;39389 -1;31380 -1;38801 -1;39128 -1;4093\
    2 -1;40973 -1;41038 -1;41217 -1;41308 -1;33549 -1;39301 -1;40385 -1;41528 -1;41578 -1;4162\
    7 -1;41711 -1;41816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09934 B11904.82;22714 B11904.143;27564 B11904.91;27852 B11904.119;29774 B11904.92;32172 B11904\
    .133;32387 B11904.93;33351 B11904.120;33615 B11904.94;23706 B11904.140;32739 B11904.95;33192 B\
    11904.121;37157 B11904.96;38468 B11904.134;38572 B11904.97;39220 B11904.122;39389 B11904.98;31\
    380 B11904.144;38801 B11904.107;39128 B11904.127;40932 B11904.108;40973 B11904.137;41038 B1190\
    4.109;41217 B11904.128;41308 B11904.110;33549 B11904.142;39301 B11904.111;40385 B11904.129;415\
    28 B11904.112;41578 B11904.138;41627 B11904.113;41711 B11904.130;41816 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09932 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4704141) 67108864, degreeTerms% "09932 1;0\
    9933 -1;26014 -1;27666 -1;32238 -1;32445 -1;29088 -1;29841 -1;33406 -1;33706 -1;28678 -1;3\
    4978 -1;38520 -1;38638 -1;37281 -1;37417 -1;39471 -1;39653 -1;31380 -1;38801 -1;39128 -1;4\
    0932 -1;40973 -1;41038 -1;41217 -1;41308 -1;33549 -1;39301 -1;40385 -1;41528 -1;41578 -1;4\
    1627 -1;41711 -1;41816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09933 B11904.82;26014 B11904.145;27666 B11904.99;32238 B11904.123;32445 B11904.100;29088 B1190\
    4.135;29841 B11904.152;33406 B11904.124;33706 B11904.102;28678 B11904.141;34978 B11904.103;385\
    20 B11904.125;38638 B11904.104;37281 B11904.136;37417 B11904.146;39471 B11904.126;39653 B11904\
    .106;31380 B11904.144;38801 B11904.107;39128 B11904.127;40932 B11904.108;40973 B11904.137;4103\
    8 B11904.109;41217 B11904.128;41308 B11904.110;33549 B11904.142;39301 B11904.111;40385 B11904.\
    129;41528 B11904.112;41578 B11904.138;41627 B11904.113;41711 B11904.130;41816 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09939 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-912335) 16777216, degreeTerms% "09939 1;09\
    945 -1;18321 -1;20256 -1;20299 -1;21210 -1;24957 -1;28745 -1;28816 -1;31566 -1;27560 -1;29\
    772 -1;32385 -1;33614 -1;32748 -1;37159 -1;38573 -1;39390 -1;27667 -1;32446 -1;29842 -1;33\
    707 -1;34981 -1;38639 -1;37418 -1;39654 -1;38798 -1;40931 -1;41039 -1;41309 -1;39311 -1;41\
    529 -1;41628 -1;41817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09945 B11904.82;18321 B11904.83;20256 B11904.84;20299 B11904.85;21210 B11904.86;24957 B11904.8\
    7;28745 B11904.88;28816 B11904.89;31566 B11904.90;27560 B11904.91;29772 B11904.92;32385 B11904\
    .93;33614 B11904.94;32748 B11904.95;37159 B11904.96;38573 B11904.97;39390 B11904.98;27667 B119\
    04.99;32446 B11904.100;29842 B11904.101;33707 B11904.102;34981 B11904.103;38639 B11904.104;374\
    18 B11904.146;39654 B11904.106;38798 B11904.107;40931 B11904.108;41039 B11904.109;41309 B11904\
    .110;39311 B11904.111;41529 B11904.112;41628 B11904.113;41817 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09939 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4858641) 67108864, degreeTerms% "09939 1;0\
    9944 -1;19091 -1;20256 -1;21121 -1;21210 -1;27752 -1;28745 -1;31435 -1;31566 -1;27848 -1;2\
    9772 -1;33350 -1;33614 -1;33201 -1;37159 -1;39221 -1;39390 -1;32239 -1;32446 -1;33407 -1;3\
    3707 -1;38521 -1;38639 -1;39472 -1;39654 -1;39125 -1;40931 -1;41218 -1;41309 -1;40392 -1;4\
    1529 -1;41712 -1;41817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09944 B11904.82;19091 B11904.115;20256 B11904.84;21121 B11904.116;21210 B11904.86;27752 B11904\
    .117;28745 B11904.88;31435 B11904.118;31566 B11904.90;27848 B11904.119;29772 B11904.92;33350 B\
    11904.120;33614 B11904.94;33201 B11904.121;37159 B11904.96;39221 B11904.122;39390 B11904.98;32\
    239 B11904.123;32446 B11904.100;33407 B11904.124;33707 B11904.102;38521 B11904.125;38639 B1190\
    4.104;39472 B11904.126;39654 B11904.106;39125 B11904.127;40931 B11904.108;41218 B11904.128;413\
    09 B11904.110;40392 B11904.129;41529 B11904.112;41712 B11904.130;41817 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09939 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2899069) 67108864, degreeTerms% "09939 1;0\
    9943 -1;19519 -1;20299 -1;21121 -1;21210 -1;28342 -1;28816 -1;31435 -1;31566 -1;32170 -1;3\
    2385 -1;33350 -1;33614 -1;38469 -1;38573 -1;39221 -1;39390 -1;29105 -1;29842 -1;33407 -1;3\
    3707 -1;37283 -1;37418 -1;39472 -1;39654 -1;40974 -1;41039 -1;41218 -1;41309 -1;41579 -1;4\
    1628 -1;41712 -1;41817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09943 B11904.82;19519 B11904.131;20299 B11904.85;21121 B11904.116;21210 B11904.86;28342 B11904\
    .132;28816 B11904.89;31435 B11904.118;31566 B11904.90;32170 B11904.133;32385 B11904.93;33350 B\
    11904.120;33614 B11904.94;38469 B11904.134;38573 B11904.97;39221 B11904.122;39390 B11904.98;29\
    105 B11904.135;29842 B11904.101;33407 B11904.124;33707 B11904.102;37283 B11904.136;37418 B1190\
    4.146;39472 B11904.126;39654 B11904.106;40974 B11904.137;41039 B11904.109;41218 B11904.128;413\
    09 B11904.110;41579 B11904.138;41628 B11904.113;41712 B11904.130;41817 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09939 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-43057) 33554432, degreeTerms% "09939 1;09942 -\
    1;22257 -1;24957 -1;27752 -1;28745 -1;28342 -1;28816 -1;31435 -1;31566 -1;23713 -1;32748 -1;33\
    201 -1;37159 -1;38469 -1;38573 -1;39221 -1;39390 -1;28704 -1;34981 -1;38521 -1;38639 -1;37283 \
    -1;37418 -1;39472 -1;39654 -1;33558 -1;39311 -1;40392 -1;41529 -1;41579 -1;41628 -1;41712 -1;4\
    1817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09942 B11904.82;22257 B11904.139;24957 B11904.87;27752 B11904.117;28745 B11904.88;28342 B11904\
    .132;28816 B11904.89;31435 B11904.118;31566 B11904.90;23713 B11904.140;32748 B11904.95;33201 B\
    11904.121;37159 B11904.96;38469 B11904.134;38573 B11904.97;39221 B11904.122;39390 B11904.98;28\
    704 B11904.141;34981 B11904.103;38521 B11904.125;38639 B11904.104;37283 B11904.136;37418 B1190\
    4.146;39472 B11904.126;39654 B11904.106;33558 B11904.142;39311 B11904.111;40392 B11904.129;415\
    29 B11904.112;41579 B11904.138;41628 B11904.113;41712 B11904.130;41817 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09939 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-73749) 2097152, degreeTerms% "09939 1;0994\
    1 -1;22710 -1;27560 -1;27848 -1;29772 -1;32170 -1;32385 -1;33350 -1;33614 -1;23713 -1;3274\
    8 -1;33201 -1;37159 -1;38469 -1;38573 -1;39221 -1;39390 -1;31377 -1;38798 -1;39125 -1;4093\
    1 -1;40974 -1;41039 -1;41218 -1;41309 -1;33558 -1;39311 -1;40392 -1;41529 -1;41579 -1;4162\
    8 -1;41712 -1;41817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09941 B11904.82;22710 B11904.143;27560 B11904.91;27848 B11904.119;29772 B11904.92;32170 B11904\
    .133;32385 B11904.93;33350 B11904.120;33614 B11904.94;23713 B11904.140;32748 B11904.95;33201 B\
    11904.121;37159 B11904.96;38469 B11904.134;38573 B11904.97;39221 B11904.122;39390 B11904.98;31\
    377 B11904.149;38798 B11904.107;39125 B11904.127;40931 B11904.108;40974 B11904.137;41039 B1190\
    4.109;41218 B11904.128;41309 B11904.110;33558 B11904.142;39311 B11904.111;40392 B11904.129;415\
    29 B11904.112;41579 B11904.138;41628 B11904.113;41712 B11904.130;41817 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12064


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09939 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-51273) 2097152, degreeTerms% "09939 1;0994\
    0 -1;26016 -1;27667 -1;32239 -1;32446 -1;29105 -1;29842 -1;33407 -1;33707 -1;28704 -1;3498\
    1 -1;38521 -1;38639 -1;37283 -1;37418 -1;39472 -1;39654 -1;31377 -1;38798 -1;39125 -1;4093\
    1 -1;40974 -1;41039 -1;41218 -1;41309 -1;33558 -1;39311 -1;40392 -1;41529 -1;41579 -1;4162\
    8 -1;41712 -1;41817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09940 B11904.82;26016 B11904.145;27667 B11904.99;32239 B11904.123;32446 B11904.100;29105 B1190\
    4.135;29842 B11904.101;33407 B11904.124;33707 B11904.102;28704 B11904.141;34981 B11904.103;385\
    21 B11904.125;38639 B11904.104;37283 B11904.136;37418 B11904.146;39472 B11904.126;39654 B11904\
    .106;31377 B11904.149;38798 B11904.107;39125 B11904.127;40931 B11904.108;40974 B11904.137;4103\
    9 B11904.109;41218 B11904.128;41309 B11904.110;33558 B11904.142;39311 B11904.111;40392 B11904.\
    129;41529 B11904.112;41579 B11904.138;41628 B11904.113;41712 B11904.130;41817 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09946 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1043351) 33554432, degreeTerms% "09946 1;09\
    952 -1;18322 -1;20257 -1;20290 -1;21211 -1;24958 -1;28747 -1;28805 -1;31568 -1;27582 -1;29\
    792 -1;32396 -1;33626 -1;32768 -1;37169 -1;38574 -1;39391 -1;27635 -1;32427 -1;29820 -1;33\
    685 -1;34969 -1;38630 -1;37406 -1;39641 -1;38823 -1;40933 -1;41025 -1;41310 -1;39330 -1;41\
    530 -1;41617 -1;41818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09952 B11904.82;18322 B11904.83;20257 B11904.84;20290 B11904.85;21211 B11904.86;24958 B11904.8\
    7;28747 B11904.88;28805 B11904.89;31568 B11904.90;27582 B11904.91;29792 B11904.92;32396 B11904\
    .93;33626 B11904.94;32768 B11904.95;37169 B11904.96;38574 B11904.97;39391 B11904.98;27635 B119\
    04.99;32427 B11904.100;29820 B11904.152;33685 B11904.102;34969 B11904.103;38630 B11904.104;374\
    06 B11904.146;39641 B11904.106;38823 B11904.147;40933 B11904.108;41025 B11904.109;41310 B11904\
    .110;39330 B11904.111;41530 B11904.112;41617 B11904.113;41818 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09946 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1274619) 67108864, degreeTerms% "09946 1;09\
    951 -1;19092 -1;20257 -1;21122 -1;21211 -1;27753 -1;28747 -1;31437 -1;31568 -1;27865 -1;29\
    792 -1;33361 -1;33626 -1;33226 -1;37169 -1;39222 -1;39391 -1;32220 -1;32427 -1;33385 -1;33\
    685 -1;38511 -1;38630 -1;39459 -1;39641 -1;39186 -1;40933 -1;41219 -1;41310 -1;40409 -1;41\
    530 -1;41713 -1;41818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09951 B11904.82;19092 B11904.115;20257 B11904.84;21122 B11904.116;21211 B11904.86;27753 B11904\
    .117;28747 B11904.88;31437 B11904.118;31568 B11904.90;27865 B11904.119;29792 B11904.92;33361 B\
    11904.120;33626 B11904.94;33226 B11904.121;37169 B11904.96;39222 B11904.122;39391 B11904.98;32\
    220 B11904.123;32427 B11904.100;33385 B11904.124;33685 B11904.102;38511 B11904.125;38630 B1190\
    4.104;39459 B11904.126;39641 B11904.106;39186 B11904.127;40933 B11904.108;41219 B11904.128;413\
    10 B11904.110;40409 B11904.129;41530 B11904.112;41713 B11904.130;41818 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09946 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-393019) 16777216, degreeTerms% "09946 1;09950 -\
    1;19540 -1;20290 -1;21122 -1;21211 -1;28331 -1;28805 -1;31437 -1;31568 -1;32182 -1;32396 -1;33\
    361 -1;33626 -1;38470 -1;38574 -1;39222 -1;39391 -1;29109 -1;29820 -1;33385 -1;33685 -1;37261 \
    -1;37406 -1;39459 -1;39641 -1;40961 -1;41025 -1;41219 -1;41310 -1;41568 -1;41617 -1;41713 -1;4\
    1818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09950 B11904.82;19540 B11904.131;20290 B11904.85;21122 B11904.116;21211 B11904.86;28331 B11904\
    .132;28805 B11904.89;31437 B11904.118;31568 B11904.90;32182 B11904.133;32396 B11904.93;33361 B\
    11904.120;33626 B11904.94;38470 B11904.134;38574 B11904.97;39222 B11904.122;39391 B11904.98;29\
    109 B11904.135;29820 B11904.152;33385 B11904.124;33685 B11904.102;37261 B11904.136;37406 B1190\
    4.146;39459 B11904.126;39641 B11904.106;40961 B11904.137;41025 B11904.109;41219 B11904.128;413\
    10 B11904.110;41568 B11904.138;41617 B11904.113;41713 B11904.130;41818 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09946 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2690147) 67108864, degreeTerms% "09946 1;09\
    949 -1;22268 -1;24958 -1;27753 -1;28747 -1;28331 -1;28805 -1;31437 -1;31568 -1;23725 -1;32\
    768 -1;33226 -1;37169 -1;38470 -1;38574 -1;39222 -1;39391 -1;28688 -1;34969 -1;38511 -1;38\
    630 -1;37261 -1;37406 -1;39459 -1;39641 -1;33574 -1;39330 -1;40409 -1;41530 -1;41568 -1;41\
    617 -1;41713 -1;41818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09949 B11904.82;22268 B11904.139;24958 B11904.87;27753 B11904.117;28747 B11904.88;28331 B11904\
    .132;28805 B11904.89;31437 B11904.118;31568 B11904.90;23725 B11904.140;32768 B11904.95;33226 B\
    11904.121;37169 B11904.96;38470 B11904.134;38574 B11904.97;39222 B11904.122;39391 B11904.98;28\
    688 B11904.141;34969 B11904.103;38511 B11904.125;38630 B11904.104;37261 B11904.136;37406 B1190\
    4.146;39459 B11904.126;39641 B11904.106;33574 B11904.142;39330 B11904.111;40409 B11904.129;415\
    30 B11904.112;41568 B11904.138;41617 B11904.113;41713 B11904.130;41818 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09946 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2720955) 67108864, degreeTerms% "09946 1;09\
    948 -1;22751 -1;27582 -1;27865 -1;29792 -1;32182 -1;32396 -1;33361 -1;33626 -1;23725 -1;32\
    768 -1;33226 -1;37169 -1;38470 -1;38574 -1;39222 -1;39391 -1;31391 -1;38823 -1;39186 -1;40\
    933 -1;40961 -1;41025 -1;41219 -1;41310 -1;33574 -1;39330 -1;40409 -1;41530 -1;41568 -1;41\
    617 -1;41713 -1;41818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09948 B11904.82;22751 B11904.143;27582 B11904.91;27865 B11904.119;29792 B11904.92;32182 B11904\
    .133;32396 B11904.93;33361 B11904.120;33626 B11904.94;23725 B11904.140;32768 B11904.95;33226 B\
    11904.121;37169 B11904.96;38470 B11904.134;38574 B11904.97;39222 B11904.122;39391 B11904.98;31\
    391 B11904.149;38823 B11904.147;39186 B11904.127;40933 B11904.108;40961 B11904.137;41025 B1190\
    4.109;41219 B11904.128;41310 B11904.110;33574 B11904.142;39330 B11904.111;40409 B11904.129;415\
    30 B11904.112;41568 B11904.138;41617 B11904.113;41713 B11904.130;41818 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09946 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1519873) 67108864, degreeTerms% "09946 1;09\
    947 -1;25982 -1;27635 -1;32220 -1;32427 -1;29109 -1;29820 -1;33385 -1;33685 -1;28688 -1;34\
    969 -1;38511 -1;38630 -1;37261 -1;37406 -1;39459 -1;39641 -1;31391 -1;38823 -1;39186 -1;40\
    933 -1;40961 -1;41025 -1;41219 -1;41310 -1;33574 -1;39330 -1;40409 -1;41530 -1;41568 -1;41\
    617 -1;41713 -1;41818 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09947 B11904.82;25982 B11904.145;27635 B11904.99;32220 B11904.123;32427 B11904.100;29109 B1190\
    4.135;29820 B11904.152;33385 B11904.124;33685 B11904.102;28688 B11904.141;34969 B11904.103;385\
    11 B11904.125;38630 B11904.104;37261 B11904.136;37406 B11904.146;39459 B11904.126;39641 B11904\
    .106;31391 B11904.149;38823 B11904.147;39186 B11904.127;40933 B11904.108;40961 B11904.137;4102\
    5 B11904.109;41219 B11904.128;41310 B11904.110;33574 B11904.142;39330 B11904.111;40409 B11904.\
    129;41530 B11904.112;41568 B11904.138;41617 B11904.113;41713 B11904.130;41818 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09953 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-526529) 8388608, degreeTerms% "09953 1;0995\
    9 -1;18324 -1;20259 -1;20294 -1;21212 -1;24960 -1;28748 -1;28810 -1;31569 -1;27586 -1;2979\
    3 -1;32397 -1;33628 -1;32726 -1;37170 -1;38575 -1;39393 -1;27644 -1;32435 -1;29830 -1;3369\
    3 -1;34973 -1;38635 -1;37413 -1;39649 -1;38811 -1;40935 -1;41032 -1;41315 -1;39295 -1;4153\
    2 -1;41623 -1;41819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09959 B11904.82;18324 B11904.83;20259 B11904.84;20294 B11904.85;21212 B11904.86;24960 B11904.8\
    7;28748 B11904.88;28810 B11904.89;31569 B11904.90;27586 B11904.91;29793 B11904.92;32397 B11904\
    .93;33628 B11904.94;32726 B11904.95;37170 B11904.96;38575 B11904.97;39393 B11904.98;27644 B119\
    04.99;32435 B11904.100;29830 B11904.152;33693 B11904.102;34973 B11904.103;38635 B11904.104;374\
    13 B11904.146;39649 B11904.106;38811 B11904.147;40935 B11904.108;41032 B11904.109;41315 B11904\
    .110;39295 B11904.111;41532 B11904.112;41623 B11904.113;41819 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09953 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-4206751) 33554432, degreeTerms% "09953 1;09\
    958 -1;19067 -1;20259 -1;21111 -1;21212 -1;27734 -1;28748 -1;31438 -1;31569 -1;27830 -1;29\
    793 -1;33356 -1;33628 -1;33171 -1;37170 -1;39224 -1;39393 -1;32227 -1;32435 -1;33393 -1;33\
    693 -1;38503 -1;38635 -1;39467 -1;39649 -1;39159 -1;40935 -1;41224 -1;41315 -1;40372 -1;41\
    532 -1;41714 -1;41819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09958 B11904.82;19067 B11904.115;20259 B11904.84;21111 B11904.150;21212 B11904.86;27734 B11904\
    .154;28748 B11904.88;31438 B11904.118;31569 B11904.90;27830 B11904.119;29793 B11904.92;33356 B\
    11904.151;33628 B11904.94;33171 B11904.121;37170 B11904.96;39224 B11904.122;39393 B11904.98;32\
    227 B11904.123;32435 B11904.100;33393 B11904.124;33693 B11904.102;38503 B11904.155;38635 B1190\
    4.104;39467 B11904.126;39649 B11904.106;39159 B11904.127;40935 B11904.108;41224 B11904.128;413\
    15 B11904.110;40372 B11904.129;41532 B11904.112;41714 B11904.130;41819 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09953 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1331765) 33554432, degreeTerms% "09953 1;09\
    957 -1;19542 -1;20294 -1;21111 -1;21212 -1;28336 -1;28810 -1;31438 -1;31569 -1;32183 -1;32\
    397 -1;33356 -1;33628 -1;38471 -1;38575 -1;39224 -1;39393 -1;29115 -1;29830 -1;33393 -1;33\
    693 -1;37268 -1;37413 -1;39467 -1;39649 -1;40970 -1;41032 -1;41224 -1;41315 -1;41574 -1;41\
    623 -1;41714 -1;41819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09957 B11904.82;19542 B11904.131;20294 B11904.85;21111 B11904.150;21212 B11904.86;28336 B11904\
    .132;28810 B11904.89;31438 B11904.118;31569 B11904.90;32183 B11904.133;32397 B11904.93;33356 B\
    11904.151;33628 B11904.94;38471 B11904.134;38575 B11904.97;39224 B11904.122;39393 B11904.98;29\
    115 B11904.135;29830 B11904.152;33393 B11904.124;33693 B11904.102;37268 B11904.136;37413 B1190\
    4.146;39467 B11904.126;39649 B11904.106;40970 B11904.137;41032 B11904.109;41224 B11904.128;413\
    15 B11904.110;41574 B11904.138;41623 B11904.113;41714 B11904.130;41819 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09953 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2798725) 67108864, degreeTerms% "09953 1;0\
    9956 -1;22241 -1;24960 -1;27734 -1;28748 -1;28336 -1;28810 -1;31438 -1;31569 -1;23702 -1;3\
    2726 -1;33171 -1;37170 -1;38471 -1;38575 -1;39224 -1;39393 -1;28667 -1;34973 -1;38503 -1;3\
    8635 -1;37268 -1;37413 -1;39467 -1;39649 -1;33535 -1;39295 -1;40372 -1;41532 -1;41574 -1;4\
    1623 -1;41714 -1;41819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09956 B11904.82;22241 B11904.139;24960 B11904.87;27734 B11904.154;28748 B11904.88;28336 B11904\
    .132;28810 B11904.89;31438 B11904.118;31569 B11904.90;23702 B11904.140;32726 B11904.95;33171 B\
    11904.121;37170 B11904.96;38471 B11904.134;38575 B11904.97;39224 B11904.122;39393 B11904.98;28\
    667 B11904.141;34973 B11904.103;38503 B11904.155;38635 B11904.104;37268 B11904.136;37413 B1190\
    4.146;39467 B11904.126;39649 B11904.106;33535 B11904.142;39295 B11904.111;40372 B11904.129;415\
    32 B11904.112;41574 B11904.138;41623 B11904.113;41714 B11904.130;41819 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09953 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2190021) 16777216, degreeTerms% "09953 1;0\
    9955 -1;22742 -1;27586 -1;27830 -1;29793 -1;32183 -1;32397 -1;33356 -1;33628 -1;23702 -1;3\
    2726 -1;33171 -1;37170 -1;38471 -1;38575 -1;39224 -1;39393 -1;31395 -1;38811 -1;39159 -1;4\
    0935 -1;40970 -1;41032 -1;41224 -1;41315 -1;33535 -1;39295 -1;40372 -1;41532 -1;41574 -1;4\
    1623 -1;41714 -1;41819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09955 B11904.82;22742 B11904.143;27586 B11904.91;27830 B11904.119;29793 B11904.92;32183 B11904\
    .133;32397 B11904.93;33356 B11904.151;33628 B11904.94;23702 B11904.140;32726 B11904.95;33171 B\
    11904.121;37170 B11904.96;38471 B11904.134;38575 B11904.97;39224 B11904.122;39393 B11904.98;31\
    395 B11904.149;38811 B11904.147;39159 B11904.127;40935 B11904.108;40970 B11904.137;41032 B1190\
    4.109;41224 B11904.128;41315 B11904.110;33535 B11904.142;39295 B11904.111;40372 B11904.129;415\
    32 B11904.112;41574 B11904.138;41623 B11904.113;41714 B11904.130;41819 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09953 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-399419) 4194304, degreeTerms% "09953 1;09954 -\
    1;25989 -1;27644 -1;32227 -1;32435 -1;29115 -1;29830 -1;33393 -1;33693 -1;28667 -1;34973 -1;38\
    503 -1;38635 -1;37268 -1;37413 -1;39467 -1;39649 -1;31395 -1;38811 -1;39159 -1;40935 -1;40970 \
    -1;41032 -1;41224 -1;41315 -1;33535 -1;39295 -1;40372 -1;41532 -1;41574 -1;41623 -1;41714 -1;4\
    1819 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09954 B11904.82;25989 B11904.145;27644 B11904.99;32227 B11904.123;32435 B11904.100;29115 B1190\
    4.135;29830 B11904.152;33393 B11904.124;33693 B11904.102;28667 B11904.141;34973 B11904.103;385\
    03 B11904.155;38635 B11904.104;37268 B11904.136;37413 B11904.146;39467 B11904.126;39649 B11904\
    .106;31395 B11904.149;38811 B11904.147;39159 B11904.127;40935 B11904.108;40970 B11904.137;4103\
    2 B11904.109;41224 B11904.128;41315 B11904.110;33535 B11904.142;39295 B11904.111;40372 B11904.\
    129;41532 B11904.112;41574 B11904.138;41623 B11904.113;41714 B11904.130;41819 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09960 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4211917) 67108864, degreeTerms% "09960 1;0\
    9966 -1;18325 -1;20260 -1;20295 -1;21213 -1;24963 -1;28750 -1;28811 -1;31570 -1;27587 -1;2\
    9795 -1;32398 -1;33629 -1;32770 -1;37172 -1;38576 -1;39394 -1;27640 -1;32433 -1;29828 -1;3\
    3692 -1;34974 -1;38636 -1;37415 -1;39650 -1;38825 -1;40936 -1;41033 -1;41316 -1;39334 -1;4\
    1533 -1;41624 -1;41820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09966 B11904.82;18325 B11904.83;20260 B11904.84;20295 B11904.85;21213 B11904.86;24963 B11904.8\
    7;28750 B11904.88;28811 B11904.89;31570 B11904.90;27587 B11904.91;29795 B11904.92;32398 B11904\
    .93;33629 B11904.94;32770 B11904.95;37172 B11904.96;38576 B11904.97;39394 B11904.98;27640 B119\
    04.99;32433 B11904.100;29828 B11904.152;33692 B11904.102;34974 B11904.103;38636 B11904.104;374\
    15 B11904.146;39650 B11904.106;38825 B11904.107;40936 B11904.108;41033 B11904.109;41316 B11904\
    .110;39334 B11904.111;41533 B11904.112;41624 B11904.113;41820 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09960 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-195323) 4194304, degreeTerms% "09960 1;09965 -\
    1;19074 -1;20260 -1;21123 -1;21213 -1;27742 -1;28750 -1;31440 -1;31570 -1;27838 -1;29795 -1;33\
    362 -1;33629 -1;33223 -1;37172 -1;39225 -1;39394 -1;32225 -1;32433 -1;33392 -1;33692 -1;38516 \
    -1;38636 -1;39468 -1;39650 -1;39177 -1;40936 -1;41225 -1;41316 -1;40404 -1;41533 -1;41715 -1;4\
    1820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09965 B11904.82;19074 B11904.115;20260 B11904.84;21123 B11904.116;21213 B11904.86;27742 B11904\
    .154;28750 B11904.88;31440 B11904.118;31570 B11904.90;27838 B11904.119;29795 B11904.92;33362 B\
    11904.120;33629 B11904.94;33223 B11904.121;37172 B11904.96;39225 B11904.122;39394 B11904.98;32\
    225 B11904.123;32433 B11904.100;33392 B11904.124;33692 B11904.102;38516 B11904.125;38636 B1190\
    4.104;39468 B11904.126;39650 B11904.106;39177 B11904.127;40936 B11904.108;41225 B11904.128;413\
    16 B11904.110;40404 B11904.129;41533 B11904.112;41715 B11904.130;41820 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09960 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-6603835) 67108864, degreeTerms% "09960 1;0\
    9964 -1;19543 -1;20295 -1;21123 -1;21213 -1;28337 -1;28811 -1;31440 -1;31570 -1;32184 -1;3\
    2398 -1;33362 -1;33629 -1;38472 -1;38576 -1;39225 -1;39394 -1;29113 -1;29828 -1;33392 -1;3\
    3692 -1;37270 -1;37415 -1;39468 -1;39650 -1;40969 -1;41033 -1;41225 -1;41316 -1;41575 -1;4\
    1624 -1;41715 -1;41820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09964 B11904.82;19543 B11904.131;20295 B11904.85;21123 B11904.116;21213 B11904.86;28337 B11904\
    .132;28811 B11904.89;31440 B11904.118;31570 B11904.90;32184 B11904.133;32398 B11904.93;33362 B\
    11904.120;33629 B11904.94;38472 B11904.134;38576 B11904.97;39225 B11904.122;39394 B11904.98;29\
    113 B11904.135;29828 B11904.152;33392 B11904.124;33692 B11904.102;37270 B11904.136;37415 B1190\
    4.146;39468 B11904.126;39650 B11904.106;40969 B11904.137;41033 B11904.109;41225 B11904.128;413\
    16 B11904.110;41575 B11904.138;41624 B11904.113;41715 B11904.130;41820 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12080


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09960 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5119773) 67108864, degreeTerms% "09960 1;09\
    963 -1;22269 -1;24963 -1;27742 -1;28750 -1;28337 -1;28811 -1;31440 -1;31570 -1;23726 -1;32\
    770 -1;33223 -1;37172 -1;38472 -1;38576 -1;39225 -1;39394 -1;28689 -1;34974 -1;38516 -1;38\
    636 -1;37270 -1;37415 -1;39468 -1;39650 -1;33575 -1;39334 -1;40404 -1;41533 -1;41575 -1;41\
    624 -1;41715 -1;41820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09963 B11904.82;22269 B11904.139;24963 B11904.87;27742 B11904.154;28750 B11904.88;28337 B11904\
    .132;28811 B11904.89;31440 B11904.118;31570 B11904.90;23726 B11904.140;32770 B11904.95;33223 B\
    11904.121;37172 B11904.96;38472 B11904.134;38576 B11904.97;39225 B11904.122;39394 B11904.98;28\
    689 B11904.141;34974 B11904.103;38516 B11904.125;38636 B11904.104;37270 B11904.136;37415 B1190\
    4.146;39468 B11904.126;39650 B11904.106;33575 B11904.142;39334 B11904.111;40404 B11904.129;415\
    33 B11904.112;41575 B11904.138;41624 B11904.113;41715 B11904.130;41820 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09960 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3772461) 67108864, degreeTerms% "09960 1;09\
    962 -1;22752 -1;27587 -1;27838 -1;29795 -1;32184 -1;32398 -1;33362 -1;33629 -1;23726 -1;32\
    770 -1;33223 -1;37172 -1;38472 -1;38576 -1;39225 -1;39394 -1;31392 -1;38825 -1;39177 -1;40\
    936 -1;40969 -1;41033 -1;41225 -1;41316 -1;33575 -1;39334 -1;40404 -1;41533 -1;41575 -1;41\
    624 -1;41715 -1;41820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09962 B11904.82;22752 B11904.143;27587 B11904.91;27838 B11904.119;29795 B11904.92;32184 B11904\
    .133;32398 B11904.93;33362 B11904.120;33629 B11904.94;23726 B11904.140;32770 B11904.95;33223 B\
    11904.121;37172 B11904.96;38472 B11904.134;38576 B11904.97;39225 B11904.122;39394 B11904.98;31\
    392 B11904.149;38825 B11904.107;39177 B11904.127;40936 B11904.108;40969 B11904.137;41033 B1190\
    4.109;41225 B11904.128;41316 B11904.110;33575 B11904.142;39334 B11904.111;40404 B11904.129;415\
    33 B11904.112;41575 B11904.138;41624 B11904.113;41715 B11904.130;41820 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09960 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3468219) 67108864, degreeTerms% "09960 1;09\
    961 -1;25983 -1;27640 -1;32225 -1;32433 -1;29113 -1;29828 -1;33392 -1;33692 -1;28689 -1;34\
    974 -1;38516 -1;38636 -1;37270 -1;37415 -1;39468 -1;39650 -1;31392 -1;38825 -1;39177 -1;40\
    936 -1;40969 -1;41033 -1;41225 -1;41316 -1;33575 -1;39334 -1;40404 -1;41533 -1;41575 -1;41\
    624 -1;41715 -1;41820 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09961 B11904.82;25983 B11904.145;27640 B11904.99;32225 B11904.123;32433 B11904.100;29113 B1190\
    4.135;29828 B11904.152;33392 B11904.124;33692 B11904.102;28689 B11904.141;34974 B11904.103;385\
    16 B11904.125;38636 B11904.104;37270 B11904.136;37415 B11904.146;39468 B11904.126;39650 B11904\
    .106;31392 B11904.149;38825 B11904.107;39177 B11904.127;40936 B11904.108;40969 B11904.137;4103\
    3 B11904.109;41225 B11904.128;41316 B11904.110;33575 B11904.142;39334 B11904.111;40404 B11904.\
    129;41533 B11904.112;41575 B11904.138;41624 B11904.113;41715 B11904.130;41820 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09967 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5290079) 67108864, degreeTerms% "09967 1;09\
    973 -1;18326 -1;20262 -1;20292 -1;21214 -1;24961 -1;28751 -1;28807 -1;31571 -1;27588 -1;29\
    798 -1;32400 -1;33632 -1;32743 -1;37174 -1;38580 -1;39398 -1;27642 -1;32431 -1;29825 -1;33\
    689 -1;34972 -1;38632 -1;37409 -1;39644 -1;38818 -1;40937 -1;41030 -1;41317 -1;39304 -1;41\
    534 -1;41621 -1;41821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09973 B11904.82;18326 B11904.83;20262 B11904.84;20292 B11904.85;21214 B11904.86;24961 B11904.8\
    7;28751 B11904.88;28807 B11904.89;31571 B11904.90;27588 B11904.91;29798 B11904.92;32400 B11904\
    .93;33632 B11904.94;32743 B11904.95;37174 B11904.96;38580 B11904.97;39398 B11904.98;27642 B119\
    04.99;32431 B11904.100;29825 B11904.152;33689 B11904.102;34972 B11904.103;38632 B11904.104;374\
    09 B11904.146;39644 B11904.106;38818 B11904.147;40937 B11904.153;41030 B11904.109;41317 B11904\
    .110;39304 B11904.111;41534 B11904.112;41621 B11904.113;41821 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09967 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-7234719) 67108864, degreeTerms% "09967 1;09\
    972 -1;19093 -1;20262 -1;21124 -1;21214 -1;27751 -1;28751 -1;31441 -1;31571 -1;27866 -1;29\
    798 -1;33365 -1;33632 -1;33198 -1;37174 -1;39229 -1;39398 -1;32223 -1;32431 -1;33389 -1;33\
    689 -1;38513 -1;38632 -1;39462 -1;39644 -1;39172 -1;40937 -1;41226 -1;41317 -1;40389 -1;41\
    534 -1;41716 -1;41821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09972 B11904.82;19093 B11904.115;20262 B11904.84;21124 B11904.116;21214 B11904.86;27751 B11904\
    .154;28751 B11904.88;31441 B11904.118;31571 B11904.90;27866 B11904.119;29798 B11904.92;33365 B\
    11904.120;33632 B11904.94;33198 B11904.121;37174 B11904.96;39229 B11904.122;39398 B11904.98;32\
    223 B11904.123;32431 B11904.100;33389 B11904.124;33689 B11904.102;38513 B11904.125;38632 B1190\
    4.104;39462 B11904.126;39644 B11904.106;39172 B11904.127;40937 B11904.153;41226 B11904.128;413\
    17 B11904.110;40389 B11904.129;41534 B11904.112;41716 B11904.130;41821 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09967 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5031759) 67108864, degreeTerms% "09967 1;09\
    971 -1;19510 -1;20292 -1;21124 -1;21214 -1;28333 -1;28807 -1;31441 -1;31571 -1;32187 -1;32\
    400 -1;33365 -1;33632 -1;38474 -1;38580 -1;39229 -1;39398 -1;29085 -1;29825 -1;33389 -1;33\
    689 -1;37264 -1;37409 -1;39462 -1;39644 -1;40965 -1;41030 -1;41226 -1;41317 -1;41572 -1;41\
    621 -1;41716 -1;41821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09971 B11904.82;19510 B11904.131;20292 B11904.85;21124 B11904.116;21214 B11904.86;28333 B11904\
    .132;28807 B11904.89;31441 B11904.118;31571 B11904.90;32187 B11904.133;32400 B11904.93;33365 B\
    11904.120;33632 B11904.94;38474 B11904.134;38580 B11904.97;39229 B11904.122;39398 B11904.98;29\
    085 B11904.135;29825 B11904.152;33389 B11904.124;33689 B11904.102;37264 B11904.136;37409 B1190\
    4.146;39462 B11904.126;39644 B11904.106;40965 B11904.137;41030 B11904.109;41226 B11904.128;413\
    17 B11904.110;41572 B11904.138;41621 B11904.113;41716 B11904.130;41821 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09967 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3796223) 67108864, degreeTerms% "09967 1;09\
    970 -1;22248 -1;24961 -1;27751 -1;28751 -1;28333 -1;28807 -1;31441 -1;31571 -1;23710 -1;32\
    743 -1;33198 -1;37174 -1;38474 -1;38580 -1;39229 -1;39398 -1;28675 -1;34972 -1;38513 -1;38\
    632 -1;37264 -1;37409 -1;39462 -1;39644 -1;33552 -1;39304 -1;40389 -1;41534 -1;41572 -1;41\
    621 -1;41716 -1;41821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09970 B11904.82;22248 B11904.139;24961 B11904.87;27751 B11904.154;28751 B11904.88;28333 B11904\
    .132;28807 B11904.89;31441 B11904.118;31571 B11904.90;23710 B11904.140;32743 B11904.95;33198 B\
    11904.121;37174 B11904.96;38474 B11904.134;38580 B11904.97;39229 B11904.122;39398 B11904.98;28\
    675 B11904.141;34972 B11904.103;38513 B11904.125;38632 B11904.104;37264 B11904.136;37409 B1190\
    4.146;39462 B11904.126;39644 B11904.106;33552 B11904.142;39304 B11904.111;40389 B11904.129;415\
    34 B11904.112;41572 B11904.138;41621 B11904.113;41716 B11904.130;41821 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09967 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-10863887) 67108864, degreeTerms% "09967 1;0\
    9969 -1;22746 -1;27588 -1;27866 -1;29798 -1;32187 -1;32400 -1;33365 -1;33632 -1;23710 -1;3\
    2743 -1;33198 -1;37174 -1;38474 -1;38580 -1;39229 -1;39398 -1;31396 -1;38818 -1;39172 -1;4\
    0937 -1;40965 -1;41030 -1;41226 -1;41317 -1;33552 -1;39304 -1;40389 -1;41534 -1;41572 -1;4\
    1621 -1;41716 -1;41821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09969 B11904.82;22746 B11904.143;27588 B11904.91;27866 B11904.119;29798 B11904.92;32187 B11904\
    .133;32400 B11904.93;33365 B11904.120;33632 B11904.94;23710 B11904.140;32743 B11904.95;33198 B\
    11904.121;37174 B11904.96;38474 B11904.134;38580 B11904.97;39229 B11904.122;39398 B11904.98;31\
    396 B11904.149;38818 B11904.147;39172 B11904.127;40937 B11904.153;40965 B11904.137;41030 B1190\
    4.109;41226 B11904.128;41317 B11904.110;33552 B11904.142;39304 B11904.111;40389 B11904.129;415\
    34 B11904.112;41572 B11904.138;41621 B11904.113;41716 B11904.130;41821 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09967 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-10234937) 67108864, degreeTerms% "09967 1;0\
    9968 -1;25988 -1;27642 -1;32223 -1;32431 -1;29085 -1;29825 -1;33389 -1;33689 -1;28675 -1;3\
    4972 -1;38513 -1;38632 -1;37264 -1;37409 -1;39462 -1;39644 -1;31396 -1;38818 -1;39172 -1;4\
    0937 -1;40965 -1;41030 -1;41226 -1;41317 -1;33552 -1;39304 -1;40389 -1;41534 -1;41572 -1;4\
    1621 -1;41716 -1;41821 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09968 B11904.82;25988 B11904.145;27642 B11904.99;32223 B11904.123;32431 B11904.100;29085 B1190\
    4.135;29825 B11904.152;33389 B11904.124;33689 B11904.102;28675 B11904.141;34972 B11904.103;385\
    13 B11904.125;38632 B11904.104;37264 B11904.136;37409 B11904.146;39462 B11904.126;39644 B11904\
    .106;31396 B11904.149;38818 B11904.147;39172 B11904.127;40937 B11904.153;40965 B11904.137;4103\
    0 B11904.109;41226 B11904.128;41317 B11904.110;33552 B11904.142;39304 B11904.111;40389 B11904.\
    129;41534 B11904.112;41572 B11904.138;41621 B11904.113;41716 B11904.130;41821 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09974 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-6335829) 67108864, degreeTerms% "09974 1;09\
    980 -1;18327 -1;20263 -1;20293 -1;21215 -1;24964 -1;28752 -1;28809 -1;31572 -1;27584 -1;29\
    796 -1;32399 -1;33631 -1;32761 -1;37176 -1;38581 -1;39399 -1;27643 -1;32432 -1;29827 -1;33\
    690 -1;34975 -1;38633 -1;37411 -1;39645 -1;38818 -1;40937 -1;41031 -1;41318 -1;39325 -1;41\
    535 -1;41622 -1;41822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09980 B11904.82;18327 B11904.83;20263 B11904.84;20293 B11904.85;21215 B11904.86;24964 B11904.8\
    7;28752 B11904.88;28809 B11904.89;31572 B11904.90;27584 B11904.91;29796 B11904.92;32399 B11904\
    .93;33631 B11904.94;32761 B11904.95;37176 B11904.96;38581 B11904.97;39399 B11904.98;27643 B119\
    04.99;32432 B11904.100;29827 B11904.152;33690 B11904.102;34975 B11904.103;38633 B11904.104;374\
    11 B11904.146;39645 B11904.106;38818 B11904.107;40937 B11904.108;41031 B11904.109;41318 B11904\
    .110;39325 B11904.111;41535 B11904.112;41622 B11904.113;41822 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09974 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-5778899) 33554432, degreeTerms% "09974 1;0\
    9979 -1;19094 -1;20263 -1;21126 -1;21215 -1;27755 -1;28752 -1;31443 -1;31572 -1;27856 -1;2\
    9796 -1;33364 -1;33631 -1;33216 -1;37176 -1;39230 -1;39399 -1;32224 -1;32432 -1;33390 -1;3\
    3690 -1;38514 -1;38633 -1;39463 -1;39645 -1;39151 -1;40937 -1;41227 -1;41318 -1;40401 -1;4\
    1535 -1;41717 -1;41822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09979 B11904.82;19094 B11904.115;20263 B11904.84;21126 B11904.116;21215 B11904.86;27755 B11904\
    .117;28752 B11904.88;31443 B11904.118;31572 B11904.90;27856 B11904.119;29796 B11904.92;33364 B\
    11904.120;33631 B11904.94;33216 B11904.121;37176 B11904.96;39230 B11904.122;39399 B11904.98;32\
    224 B11904.123;32432 B11904.100;33390 B11904.124;33690 B11904.102;38514 B11904.125;38633 B1190\
    4.104;39463 B11904.126;39645 B11904.106;39151 B11904.127;40937 B11904.108;41227 B11904.128;413\
    18 B11904.110;40401 B11904.129;41535 B11904.112;41717 B11904.130;41822 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09974 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4077249) 67108864, degreeTerms% "09974 1;0\
    9978 -1;19518 -1;20293 -1;21126 -1;21215 -1;28335 -1;28809 -1;31443 -1;31572 -1;32185 -1;3\
    2399 -1;33364 -1;33631 -1;38475 -1;38581 -1;39230 -1;39399 -1;29102 -1;29827 -1;33390 -1;3\
    3690 -1;37266 -1;37411 -1;39463 -1;39645 -1;40966 -1;41031 -1;41227 -1;41318 -1;41573 -1;4\
    1622 -1;41717 -1;41822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09978 B11904.82;19518 B11904.131;20293 B11904.85;21126 B11904.116;21215 B11904.86;28335 B11904\
    .132;28809 B11904.89;31443 B11904.118;31572 B11904.90;32185 B11904.133;32399 B11904.93;33364 B\
    11904.120;33631 B11904.94;38475 B11904.134;38581 B11904.97;39230 B11904.122;39399 B11904.98;29\
    102 B11904.135;29827 B11904.152;33390 B11904.124;33690 B11904.102;37266 B11904.136;37411 B1190\
    4.146;39463 B11904.126;39645 B11904.106;40966 B11904.137;41031 B11904.109;41227 B11904.128;413\
    18 B11904.110;41573 B11904.138;41622 B11904.113;41717 B11904.130;41822 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09974 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (954691) 67108864, degreeTerms% "09974 1;09977 -\
    1;22263 -1;24964 -1;27755 -1;28752 -1;28335 -1;28809 -1;31443 -1;31572 -1;23720 -1;32761 -1;33\
    216 -1;37176 -1;38475 -1;38581 -1;39230 -1;39399 -1;28692 -1;34975 -1;38514 -1;38633 -1;37266 \
    -1;37411 -1;39463 -1;39645 -1;33570 -1;39325 -1;40401 -1;41535 -1;41573 -1;41622 -1;41717 -1;4\
    1822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09977 B11904.82;22263 B11904.139;24964 B11904.87;27755 B11904.117;28752 B11904.88;28335 B11904\
    .132;28809 B11904.89;31443 B11904.118;31572 B11904.90;23720 B11904.140;32761 B11904.95;33216 B\
    11904.121;37176 B11904.96;38475 B11904.134;38581 B11904.97;39230 B11904.122;39399 B11904.98;28\
    692 B11904.141;34975 B11904.103;38514 B11904.125;38633 B11904.104;37266 B11904.136;37411 B1190\
    4.146;39463 B11904.126;39645 B11904.106;33570 B11904.142;39325 B11904.111;40401 B11904.129;415\
    35 B11904.112;41573 B11904.138;41622 B11904.113;41717 B11904.130;41822 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09974 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3667315) 33554432, degreeTerms% "09974 1;0\
    9976 -1;22724 -1;27584 -1;27856 -1;29796 -1;32185 -1;32399 -1;33364 -1;33631 -1;23720 -1;3\
    2761 -1;33216 -1;37176 -1;38475 -1;38581 -1;39230 -1;39399 -1;31384 -1;38818 -1;39151 -1;4\
    0937 -1;40966 -1;41031 -1;41227 -1;41318 -1;33570 -1;39325 -1;40401 -1;41535 -1;41573 -1;4\
    1622 -1;41717 -1;41822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09976 B11904.82;22724 B11904.143;27584 B11904.91;27856 B11904.119;29796 B11904.92;32185 B11904\
    .133;32399 B11904.93;33364 B11904.120;33631 B11904.94;23720 B11904.140;32761 B11904.95;33216 B\
    11904.121;37176 B11904.96;38475 B11904.134;38581 B11904.97;39230 B11904.122;39399 B11904.98;31\
    384 B11904.149;38818 B11904.107;39151 B11904.127;40937 B11904.108;40966 B11904.137;41031 B1190\
    4.109;41227 B11904.128;41318 B11904.110;33570 B11904.142;39325 B11904.111;40401 B11904.129;415\
    35 B11904.112;41573 B11904.138;41622 B11904.113;41717 B11904.130;41822 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09974 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-327361) 8388608, degreeTerms% "09974 1;09975 -\
    1;25990 -1;27643 -1;32224 -1;32432 -1;29102 -1;29827 -1;33390 -1;33690 -1;28692 -1;34975 -1;38\
    514 -1;38633 -1;37266 -1;37411 -1;39463 -1;39645 -1;31384 -1;38818 -1;39151 -1;40937 -1;40966 \
    -1;41031 -1;41227 -1;41318 -1;33570 -1;39325 -1;40401 -1;41535 -1;41573 -1;41622 -1;41717 -1;4\
    1822 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09975 B11904.82;25990 B11904.145;27643 B11904.99;32224 B11904.123;32432 B11904.100;29102 B1190\
    4.135;29827 B11904.152;33390 B11904.124;33690 B11904.102;28692 B11904.141;34975 B11904.103;385\
    14 B11904.125;38633 B11904.104;37266 B11904.136;37411 B11904.146;39463 B11904.126;39645 B11904\
    .106;31384 B11904.149;38818 B11904.107;39151 B11904.127;40937 B11904.108;40966 B11904.137;4103\
    1 B11904.109;41227 B11904.128;41318 B11904.110;33570 B11904.142;39325 B11904.111;40401 B11904.\
    129;41535 B11904.112;41573 B11904.138;41622 B11904.113;41717 B11904.130;41822 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09981 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1314079) 67108864, degreeTerms% "09981 1;0\
    9987 -1;18333 -1;20264 -1;20311 -1;21216 -1;24971 -1;28754 -1;28835 -1;31574 -1;27604 -1;2\
    9799 -1;32402 -1;33641 -1;32719 -1;37177 -1;38582 -1;39408 -1;27689 -1;32463 -1;29856 -1;3\
    3737 -1;34994 -1;38655 -1;37436 -1;39693 -1;38807 -1;40942 -1;41067 -1;41345 -1;39290 -1;4\
    1536 -1;41631 -1;41823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09987 B11904.82;18333 B11904.83;20264 B11904.84;20311 B11904.85;21216 B11904.86;24971 B11904.8\
    7;28754 B11904.88;28835 B11904.89;31574 B11904.90;27604 B11904.91;29799 B11904.92;32402 B11904\
    .93;33641 B11904.94;32719 B11904.95;37177 B11904.96;38582 B11904.97;39408 B11904.98;27689 B119\
    04.99;32463 B11904.100;29856 B11904.101;33737 B11904.102;34994 B11904.103;38655 B11904.104;374\
    36 B11904.146;39693 B11904.106;38807 B11904.147;40942 B11904.108;41067 B11904.109;41345 B11904\
    .110;39290 B11904.111;41536 B11904.112;41631 B11904.156;41823 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12080
end
end

/- ENReplay.Batches.Degree.B0189 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12096


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09981 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (208489) 67108864, degreeTerms% "09981 1;0998\
    6 -1;19062 -1;20264 -1;21106 -1;21216 -1;27726 -1;28754 -1;31445 -1;31574 -1;27823 -1;2979\
    9 -1;33353 -1;33641 -1;33161 -1;37177 -1;39239 -1;39408 -1;32262 -1;32463 -1;33437 -1;3373\
    7 -1;38494 -1;38655 -1;39511 -1;39693 -1;39153 -1;40942 -1;41254 -1;41345 -1;40365 -1;4153\
    6 -1;41718 -1;41823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09986 B12096.0;19062 B12096.1;20264 B12096.2;21106 B12096.3;21216 B12096.4;27726 B12096.5;2875\
    4 B12096.6;31445 B12096.7;31574 B12096.8;27823 B12096.9;29799 B12096.10;33353 B12096.11;33641 \
    B12096.12;33161 B12096.13;37177 B12096.14;39239 B12096.15;39408 B12096.16;32262 B12096.17;3246\
    3 B12096.18;33437 B12096.19;33737 B12096.20;38494 B12096.21;38655 B12096.22;39511 B12096.23;39\
    693 B12096.24;39153 B12096.25;40942 B12096.26;41254 B12096.27;41345 B12096.28;40365 B12096.29;\
    41536 B12096.30;41718 B12096.31;41823 B12096.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09981 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-729583) 67108864, degreeTerms% "09981 1;09985 -\
    1;19547 -1;20311 -1;21106 -1;21216 -1;28361 -1;28835 -1;31445 -1;31574 -1;32189 -1;32402 -1;33\
    353 -1;33641 -1;38476 -1;38582 -1;39239 -1;39408 -1;29136 -1;29856 -1;33437 -1;33737 -1;37310 \
    -1;37436 -1;39511 -1;39693 -1;40990 -1;41067 -1;41254 -1;41345 -1;41582 -1;41631 -1;41718 -1;4\
    1823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09985 B12096.0;19547 B12096.33;20311 B12096.34;21106 B12096.3;21216 B12096.4;28361 B12096\
      .35;28835 B12096.36;31445 B12096.7;31574 B12096.8;32189 B12096.37;32402 B12096.38;33353 \
      B12096.11;33641 B12096.12;38476 B12096.39;38582 B12096.40;39239 B12096.15;39408 B12096.1\
      6;29136 B12096.41;29856 B12096.42;33437 B12096.19;33737 B12096.20;37310 B12096.43;37436 \
      B12096.44;39511 B12096.23;39693 B12096.24;40990 B12096.45;41067 B12096.46;41254 B12096.2\
      7;41345 B12096.28;41582 B12096.47;41631 B12096.48;41718 B12096.31;41823 B12096.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09981 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1840403) 67108864, degreeTerms% "09981 1;09\
    984 -1;22235 -1;24971 -1;27726 -1;28754 -1;28361 -1;28835 -1;31445 -1;31574 -1;23697 -1;32\
    719 -1;33161 -1;37177 -1;38476 -1;38582 -1;39239 -1;39408 -1;28664 -1;34994 -1;38494 -1;38\
    655 -1;37310 -1;37436 -1;39511 -1;39693 -1;33529 -1;39290 -1;40365 -1;41536 -1;41582 -1;41\
    631 -1;41718 -1;41823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09984 B12096.0;22235 B12096.49;24971 B12096.50;27726 B12096.5;28754 B12096.6;28361 B12096\
      .35;28835 B12096.36;31445 B12096.7;31574 B12096.8;23697 B12096.51;32719 B12096.52;33161 \
      B12096.13;37177 B12096.14;38476 B12096.39;38582 B12096.40;39239 B12096.15;39408 B12096.1\
      6;28664 B12096.53;34994 B12096.54;38494 B12096.21;38655 B12096.22;37310 B12096.43;37436 \
      B12096.44;39511 B12096.23;39693 B12096.24;33529 B12096.55;39290 B12096.56;40365 B12096.2\
      9;41536 B12096.30;41582 B12096.47;41631 B12096.48;41718 B12096.31;41823 B12096.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09981 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (230981) 33554432, degreeTerms% "09981 1;0998\
    3 -1;22739 -1;27604 -1;27823 -1;29799 -1;32189 -1;32402 -1;33353 -1;33641 -1;23697 -1;3271\
    9 -1;33161 -1;37177 -1;38476 -1;38582 -1;39239 -1;39408 -1;31398 -1;38807 -1;39153 -1;4094\
    2 -1;40990 -1;41067 -1;41254 -1;41345 -1;33529 -1;39290 -1;40365 -1;41536 -1;41582 -1;4163\
    1 -1;41718 -1;41823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09983 B12096.0;22739 B12096.57;27604 B12096.58;27823 B12096.9;29799 B12096.10;32189 B12096.37;\
    32402 B12096.38;33353 B12096.11;33641 B12096.12;23697 B12096.51;32719 B12096.52;33161 B12096.1\
    3;37177 B12096.14;38476 B12096.39;38582 B12096.40;39239 B12096.15;39408 B12096.16;31398 B12096\
    .59;38807 B12096.60;39153 B12096.25;40942 B12096.26;40990 B12096.45;41067 B12096.46;41254 B120\
    96.27;41345 B12096.28;33529 B12096.55;39290 B12096.56;40365 B12096.29;41536 B12096.30;41582 B1\
    2096.47;41631 B12096.48;41718 B12096.31;41823 B12096.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09981 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-938517) 33554432, degreeTerms% "09981 1;09982 -\
    1;26024 -1;27689 -1;32262 -1;32463 -1;29136 -1;29856 -1;33437 -1;33737 -1;28664 -1;34994 -1;38\
    494 -1;38655 -1;37310 -1;37436 -1;39511 -1;39693 -1;31398 -1;38807 -1;39153 -1;40942 -1;40990 \
    -1;41067 -1;41254 -1;41345 -1;33529 -1;39290 -1;40365 -1;41536 -1;41582 -1;41631 -1;41718 -1;4\
    1823 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09982 B12096.0;26024 B12096.61;27689 B12096.62;32262 B12096.17;32463 B12096.18;29136 B120\
      96.41;29856 B12096.42;33437 B12096.19;33737 B12096.20;28664 B12096.53;34994 B12096.54;38\
      494 B12096.21;38655 B12096.22;37310 B12096.43;37436 B12096.44;39511 B12096.23;39693 B120\
      96.24;31398 B12096.59;38807 B12096.60;39153 B12096.25;40942 B12096.26;40990 B12096.45;41\
      067 B12096.46;41254 B12096.27;41345 B12096.28;33529 B12096.55;39290 B12096.56;40365 B120\
      96.29;41536 B12096.30;41582 B12096.47;41631 B12096.48;41718 B12096.31;41823 B12096.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09988 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1931251) 67108864, degreeTerms% "09988 1;09\
    994 -1;18334 -1;20265 -1;20312 -1;21218 -1;24974 -1;28756 -1;28836 -1;31576 -1;27605 -1;29\
    801 -1;32403 -1;33642 -1;32728 -1;37179 -1;38583 -1;39409 -1;27679 -1;32461 -1;29855 -1;33\
    735 -1;34996 -1;38656 -1;37438 -1;39694 -1;38815 -1;40943 -1;41068 -1;41346 -1;39299 -1;41\
    537 -1;41632 -1;41824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09994 B12096.0;18334 B12096.63;20265 B12096.2;20312 B12096.34;21218 B12096.4;24974 B12096\
      .50;28756 B12096.6;28836 B12096.36;31576 B12096.8;27605 B12096.58;29801 B12096.10;32403 \
      B12096.38;33642 B12096.12;32728 B12096.52;37179 B12096.14;38583 B12096.40;39409 B12096.1\
      6;27679 B12096.62;32461 B12096.18;29855 B12096.42;33735 B12096.20;34996 B12096.54;38656 \
      B12096.22;37438 B12096.44;39694 B12096.24;38815 B12096.60;40943 B12096.26;41068 B12096.4\
      6;41346 B12096.28;39299 B12096.56;41537 B12096.30;41632 B12096.48;41824 B12096.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09988 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-29413) 16777216, degreeTerms% "09988 1;0999\
    3 -1;19063 -1;20265 -1;21108 -1;21218 -1;27728 -1;28756 -1;31447 -1;31576 -1;27824 -1;2980\
    1 -1;33354 -1;33642 -1;33169 -1;37179 -1;39240 -1;39409 -1;32257 -1;32461 -1;33435 -1;3373\
    5 -1;38500 -1;38656 -1;39512 -1;39694 -1;39156 -1;40943 -1;41255 -1;41346 -1;40370 -1;4153\
    7 -1;41719 -1;41824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09993 B12096.0;19063 B12096.1;20265 B12096.2;21108 B12096.3;21218 B12096.4;27728 B12096.5;2875\
    6 B12096.6;31447 B12096.7;31576 B12096.8;27824 B12096.9;29801 B12096.10;33354 B12096.11;33642 \
    B12096.12;33169 B12096.13;37179 B12096.14;39240 B12096.15;39409 B12096.16;32257 B12096.17;3246\
    1 B12096.18;33435 B12096.19;33735 B12096.20;38500 B12096.21;38656 B12096.22;39512 B12096.23;39\
    694 B12096.24;39156 B12096.25;40943 B12096.26;41255 B12096.27;41346 B12096.28;40370 B12096.29;\
    41537 B12096.30;41719 B12096.31;41824 B12096.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09988 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4146815) 67108864, degreeTerms% "09988 1;09\
    992 -1;19548 -1;20312 -1;21108 -1;21218 -1;28362 -1;28836 -1;31447 -1;31576 -1;32190 -1;32\
    403 -1;33354 -1;33642 -1;38477 -1;38583 -1;39240 -1;39409 -1;29133 -1;29855 -1;33435 -1;33\
    735 -1;37312 -1;37438 -1;39512 -1;39694 -1;40991 -1;41068 -1;41255 -1;41346 -1;41583 -1;41\
    632 -1;41719 -1;41824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09992 B12096.0;19548 B12096.33;20312 B12096.34;21108 B12096.3;21218 B12096.4;28362 B12096\
      .35;28836 B12096.36;31447 B12096.7;31576 B12096.8;32190 B12096.37;32403 B12096.38;33354 \
      B12096.11;33642 B12096.12;38477 B12096.39;38583 B12096.40;39240 B12096.15;39409 B12096.1\
      6;29133 B12096.41;29855 B12096.42;33435 B12096.19;33735 B12096.20;37312 B12096.43;37438 \
      B12096.44;39512 B12096.23;39694 B12096.24;40991 B12096.64;41068 B12096.46;41255 B12096.2\
      7;41346 B12096.28;41583 B12096.47;41632 B12096.48;41719 B12096.31;41824 B12096.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09988 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1186609) 67108864, degreeTerms% "09988 1;09\
    991 -1;22242 -1;24974 -1;27728 -1;28756 -1;28362 -1;28836 -1;31447 -1;31576 -1;23703 -1;32\
    728 -1;33169 -1;37179 -1;38477 -1;38583 -1;39240 -1;39409 -1;28668 -1;34996 -1;38500 -1;38\
    656 -1;37312 -1;37438 -1;39512 -1;39694 -1;33536 -1;39299 -1;40370 -1;41537 -1;41583 -1;41\
    632 -1;41719 -1;41824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09991 B12096.0;22242 B12096.49;24974 B12096.50;27728 B12096.5;28756 B12096.6;28362 B12096\
      .35;28836 B12096.36;31447 B12096.7;31576 B12096.8;23703 B12096.51;32728 B12096.52;33169 \
      B12096.13;37179 B12096.14;38477 B12096.39;38583 B12096.40;39240 B12096.15;39409 B12096.1\
      6;28668 B12096.53;34996 B12096.54;38500 B12096.21;38656 B12096.22;37312 B12096.43;37438 \
      B12096.44;39512 B12096.23;39694 B12096.24;33536 B12096.55;39299 B12096.56;40370 B12096.2\
      9;41537 B12096.30;41583 B12096.47;41632 B12096.48;41719 B12096.31;41824 B12096.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09988 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-468395) 16777216, degreeTerms% "09988 1;09990 -\
    1;22743 -1;27605 -1;27824 -1;29801 -1;32190 -1;32403 -1;33354 -1;33642 -1;23703 -1;32728 -1;33\
    169 -1;37179 -1;38477 -1;38583 -1;39240 -1;39409 -1;31400 -1;38815 -1;39156 -1;40943 -1;40991 \
    -1;41068 -1;41255 -1;41346 -1;33536 -1;39299 -1;40370 -1;41537 -1;41583 -1;41632 -1;41719 -1;4\
    1824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09990 B12096.0;22743 B12096.57;27605 B12096.58;27824 B12096.9;29801 B12096.10;32190 B12096.37;\
    32403 B12096.38;33354 B12096.11;33642 B12096.12;23703 B12096.51;32728 B12096.52;33169 B12096.1\
    3;37179 B12096.14;38477 B12096.39;38583 B12096.40;39240 B12096.15;39409 B12096.16;31400 B12096\
    .59;38815 B12096.60;39156 B12096.25;40943 B12096.26;40991 B12096.64;41068 B12096.46;41255 B120\
    96.27;41346 B12096.28;33536 B12096.55;39299 B12096.56;40370 B12096.29;41537 B12096.30;41583 B1\
    2096.47;41632 B12096.48;41719 B12096.31;41824 B12096.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09988 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-34841) 8388608, degreeTerms% "09988 1;0998\
    9 -1;25997 -1;27679 -1;32257 -1;32461 -1;29133 -1;29855 -1;33435 -1;33735 -1;28668 -1;3499\
    6 -1;38500 -1;38656 -1;37312 -1;37438 -1;39512 -1;39694 -1;31400 -1;38815 -1;39156 -1;4094\
    3 -1;40991 -1;41068 -1;41255 -1;41346 -1;33536 -1;39299 -1;40370 -1;41537 -1;41583 -1;4163\
    2 -1;41719 -1;41824 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09989 B12096.0;25997 B12096.61;27679 B12096.62;32257 B12096.17;32461 B12096.18;29133 B120\
      96.41;29855 B12096.42;33435 B12096.19;33735 B12096.20;28668 B12096.53;34996 B12096.54;38\
      500 B12096.21;38656 B12096.22;37312 B12096.43;37438 B12096.44;39512 B12096.23;39694 B120\
      96.24;31400 B12096.59;38815 B12096.60;39156 B12096.25;40943 B12096.26;40991 B12096.64;41\
      068 B12096.46;41255 B12096.27;41346 B12096.28;33536 B12096.55;39299 B12096.56;40370 B120\
      96.29;41537 B12096.30;41583 B12096.47;41632 B12096.48;41719 B12096.31;41824 B12096.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09995 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-570015) 67108864, degreeTerms% "09995 1;10\
    001 -1;18335 -1;20266 -1;20305 -1;21219 -1;24972 -1;28757 -1;28823 -1;31577 -1;27606 -1;29\
    804 -1;32405 -1;33645 -1;32721 -1;37181 -1;38587 -1;39413 -1;27686 -1;32453 -1;29850 -1;33\
    723 -1;34991 -1;38646 -1;37426 -1;39673 -1;38808 -1;40947 -1;41062 -1;41347 -1;39291 -1;41\
    538 -1;41633 -1;41825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10001 B12096.0;18335 B12096.63;20266 B12096.2;20305 B12096.34;21219 B12096.4;24972 B12096\
      .50;28757 B12096.6;28823 B12096.36;31577 B12096.8;27606 B12096.58;29804 B12096.10;32405 \
      B12096.38;33645 B12096.12;32721 B12096.52;37181 B12096.14;38587 B12096.40;39413 B12096.1\
      6;27686 B12096.62;32453 B12096.18;29850 B12096.65;33723 B12096.20;34991 B12096.54;38646 \
      B12096.22;37426 B12096.44;39673 B12096.24;38808 B12096.60;40947 B12096.26;41062 B12096.4\
      6;41347 B12096.28;39291 B12096.56;41538 B12096.30;41633 B12096.66;41825 B12096.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09995 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-853825) 33554432, degreeTerms% "09995 1;10\
    000 -1;19068 -1;20266 -1;21112 -1;21219 -1;27731 -1;28757 -1;31448 -1;31577 -1;27831 -1;29\
    804 -1;33359 -1;33645 -1;33164 -1;37181 -1;39244 -1;39413 -1;32248 -1;32453 -1;33423 -1;33\
    723 -1;38497 -1;38646 -1;39491 -1;39673 -1;39155 -1;40947 -1;41256 -1;41347 -1;40367 -1;41\
    538 -1;41720 -1;41825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10000 B12096.0;19068 B12096.1;20266 B12096.2;21112 B12096.3;21219 B12096.4;27731 B12096.5;2875\
    7 B12096.6;31448 B12096.7;31577 B12096.8;27831 B12096.9;29804 B12096.10;33359 B12096.11;33645 \
    B12096.12;33164 B12096.13;37181 B12096.14;39244 B12096.15;39413 B12096.16;32248 B12096.17;3245\
    3 B12096.18;33423 B12096.19;33723 B12096.20;38497 B12096.21;38646 B12096.22;39491 B12096.23;39\
    673 B12096.24;39155 B12096.25;40947 B12096.26;41256 B12096.27;41347 B12096.28;40367 B12096.29;\
    41538 B12096.30;41720 B12096.31;41825 B12096.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09995 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1843245) 33554432, degreeTerms% "09995 1;0\
    9999 -1;19512 -1;20305 -1;21112 -1;21219 -1;28349 -1;28823 -1;31448 -1;31577 -1;32193 -1;3\
    2405 -1;33359 -1;33645 -1;38479 -1;38587 -1;39244 -1;39413 -1;29091 -1;29850 -1;33423 -1;3\
    3723 -1;37292 -1;37426 -1;39491 -1;39673 -1;40985 -1;41062 -1;41256 -1;41347 -1;41584 -1;4\
    1633 -1;41720 -1;41825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09999 B12096.0;19512 B12096.33;20305 B12096.34;21112 B12096.3;21219 B12096.4;28349 B12096\
      .35;28823 B12096.36;31448 B12096.7;31577 B12096.8;32193 B12096.37;32405 B12096.38;33359 \
      B12096.11;33645 B12096.12;38479 B12096.39;38587 B12096.40;39244 B12096.15;39413 B12096.1\
      6;29091 B12096.41;29850 B12096.65;33423 B12096.19;33723 B12096.20;37292 B12096.43;37426 \
      B12096.44;39491 B12096.23;39673 B12096.24;40985 B12096.64;41062 B12096.46;41256 B12096.2\
      7;41347 B12096.28;41584 B12096.67;41633 B12096.66;41720 B12096.31;41825 B12096.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09995 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (12665) 4194304, degreeTerms% "09995 1;0999\
    8 -1;22236 -1;24972 -1;27731 -1;28757 -1;28349 -1;28823 -1;31448 -1;31577 -1;23698 -1;3272\
    1 -1;33164 -1;37181 -1;38479 -1;38587 -1;39244 -1;39413 -1;28665 -1;34991 -1;38497 -1;3864\
    6 -1;37292 -1;37426 -1;39491 -1;39673 -1;33531 -1;39291 -1;40367 -1;41538 -1;41584 -1;4163\
    3 -1;41720 -1;41825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09998 B12096.0;22236 B12096.49;24972 B12096.50;27731 B12096.5;28757 B12096.6;28349 B12096\
      .35;28823 B12096.36;31448 B12096.7;31577 B12096.8;23698 B12096.51;32721 B12096.52;33164 \
      B12096.13;37181 B12096.14;38479 B12096.39;38587 B12096.40;39244 B12096.15;39413 B12096.1\
      6;28665 B12096.53;34991 B12096.54;38497 B12096.21;38646 B12096.22;37292 B12096.43;37426 \
      B12096.44;39491 B12096.23;39673 B12096.24;33531 B12096.55;39291 B12096.56;40367 B12096.2\
      9;41538 B12096.30;41584 B12096.67;41633 B12096.66;41720 B12096.31;41825 B12096.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09995 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-511229) 16777216, degreeTerms% "09995 1;09\
    997 -1;22740 -1;27606 -1;27831 -1;29804 -1;32193 -1;32405 -1;33359 -1;33645 -1;23698 -1;32\
    721 -1;33164 -1;37181 -1;38479 -1;38587 -1;39244 -1;39413 -1;31399 -1;38808 -1;39155 -1;40\
    947 -1;40985 -1;41062 -1;41256 -1;41347 -1;33531 -1;39291 -1;40367 -1;41538 -1;41584 -1;41\
    633 -1;41720 -1;41825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09997 B12096.0;22740 B12096.57;27606 B12096.58;27831 B12096.9;29804 B12096.10;32193 B12096.37;\
    32405 B12096.38;33359 B12096.11;33645 B12096.12;23698 B12096.51;32721 B12096.52;33164 B12096.1\
    3;37181 B12096.14;38479 B12096.39;38587 B12096.40;39244 B12096.15;39413 B12096.16;31399 B12096\
    .59;38808 B12096.60;39155 B12096.25;40947 B12096.26;40985 B12096.64;41062 B12096.46;41256 B120\
    96.27;41347 B12096.28;33531 B12096.55;39291 B12096.56;40367 B12096.29;41538 B12096.30;41584 B1\
    2096.67;41633 B12096.66;41720 B12096.31;41825 B12096.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12112


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09995 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-234109) 67108864, degreeTerms% "09995 1;09996 -\
    1;26022 -1;27686 -1;32248 -1;32453 -1;29091 -1;29850 -1;33423 -1;33723 -1;28665 -1;34991 -1;38\
    497 -1;38646 -1;37292 -1;37426 -1;39491 -1;39673 -1;31399 -1;38808 -1;39155 -1;40947 -1;40985 \
    -1;41062 -1;41256 -1;41347 -1;33531 -1;39291 -1;40367 -1;41538 -1;41584 -1;41633 -1;41720 -1;4\
    1825 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09996 B12096.0;26022 B12096.61;27686 B12096.62;32248 B12096.17;32453 B12096.18;29091 B120\
      96.41;29850 B12096.65;33423 B12096.19;33723 B12096.20;28665 B12096.53;34991 B12096.54;38\
      497 B12096.21;38646 B12096.22;37292 B12096.43;37426 B12096.44;39491 B12096.23;39673 B120\
      96.24;31399 B12096.59;38808 B12096.60;39155 B12096.25;40947 B12096.26;40985 B12096.64;41\
      062 B12096.46;41256 B12096.27;41347 B12096.28;33531 B12096.55;39291 B12096.56;40367 B120\
      96.29;41538 B12096.30;41584 B12096.67;41633 B12096.66;41720 B12096.31;41825 B12096.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10002 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2163735) 67108864, degreeTerms% "10002 1;10\
    008 -1;18336 -1;20267 -1;20309 -1;21221 -1;24975 -1;28758 -1;28832 -1;31579 -1;27597 -1;29\
    802 -1;32404 -1;33644 -1;32724 -1;37183 -1;38588 -1;39414 -1;27688 -1;32457 -1;29853 -1;33\
    728 -1;34998 -1;38650 -1;37431 -1;39679 -1;38810 -1;40946 -1;41065 -1;41348 -1;39294 -1;41\
    539 -1;41634 -1;41826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10008 B12096.0;18336 B12096.63;20267 B12096.2;20309 B12096.34;21221 B12096.4;24975 B12096\
      .50;28758 B12096.6;28832 B12096.36;31579 B12096.8;27597 B12096.58;29802 B12096.10;32404 \
      B12096.38;33644 B12096.12;32724 B12096.52;37183 B12096.14;38588 B12096.40;39414 B12096.1\
      6;27688 B12096.62;32457 B12096.18;29853 B12096.42;33728 B12096.20;34998 B12096.54;38650 \
      B12096.22;37431 B12096.44;39679 B12096.24;38810 B12096.60;40946 B12096.26;41065 B12096.4\
      6;41348 B12096.28;39294 B12096.56;41539 B12096.30;41634 B12096.48;41826 B12096.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10002 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3833967) 67108864, degreeTerms% "10002 1;10\
    007 -1;19069 -1;20267 -1;21113 -1;21221 -1;27735 -1;28758 -1;31450 -1;31579 -1;27827 -1;29\
    802 -1;33357 -1;33644 -1;33167 -1;37183 -1;39245 -1;39414 -1;32253 -1;32457 -1;33428 -1;33\
    728 -1;38499 -1;38650 -1;39497 -1;39679 -1;39145 -1;40946 -1;41257 -1;41348 -1;40369 -1;41\
    539 -1;41721 -1;41826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10007 B12096.0;19069 B12096.1;20267 B12096.2;21113 B12096.3;21221 B12096.4;27735 B12096.5;2875\
    8 B12096.6;31450 B12096.7;31579 B12096.8;27827 B12096.9;29802 B12096.10;33357 B12096.11;33644 \
    B12096.12;33167 B12096.13;37183 B12096.14;39245 B12096.15;39414 B12096.16;32253 B12096.17;3245\
    7 B12096.18;33428 B12096.19;33728 B12096.20;38499 B12096.21;38650 B12096.22;39497 B12096.23;39\
    679 B12096.24;39145 B12096.25;40946 B12096.26;41257 B12096.27;41348 B12096.28;40369 B12096.29;\
    41539 B12096.30;41721 B12096.31;41826 B12096.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10002 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2259265) 33554432, degreeTerms% "10002 1;10\
    006 -1;19520 -1;20309 -1;21113 -1;21221 -1;28358 -1;28832 -1;31450 -1;31579 -1;32191 -1;32\
    404 -1;33357 -1;33644 -1;38480 -1;38588 -1;39245 -1;39414 -1;29108 -1;29853 -1;33428 -1;33\
    728 -1;37303 -1;37431 -1;39497 -1;39679 -1;40989 -1;41065 -1;41257 -1;41348 -1;41585 -1;41\
    634 -1;41721 -1;41826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10006 B12096.0;19520 B12096.33;20309 B12096.34;21113 B12096.3;21221 B12096.4;28358 B12096\
      .35;28832 B12096.36;31450 B12096.7;31579 B12096.8;32191 B12096.37;32404 B12096.38;33357 \
      B12096.11;33644 B12096.12;38480 B12096.39;38588 B12096.40;39245 B12096.15;39414 B12096.1\
      6;29108 B12096.41;29853 B12096.42;33428 B12096.19;33728 B12096.20;37303 B12096.43;37431 \
      B12096.44;39497 B12096.23;39679 B12096.24;40989 B12096.64;41065 B12096.46;41257 B12096.2\
      7;41348 B12096.28;41585 B12096.47;41634 B12096.48;41721 B12096.31;41826 B12096.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10002 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-315293) 33554432, degreeTerms% "10002 1;10005 -\
    1;22239 -1;24975 -1;27735 -1;28758 -1;28358 -1;28832 -1;31450 -1;31579 -1;23700 -1;32724 -1;33\
    167 -1;37183 -1;38480 -1;38588 -1;39245 -1;39414 -1;28671 -1;34998 -1;38499 -1;38650 -1;37303 \
    -1;37431 -1;39497 -1;39679 -1;33534 -1;39294 -1;40369 -1;41539 -1;41585 -1;41634 -1;41721 -1;4\
    1826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10005 B12096.0;22239 B12096.49;24975 B12096.50;27735 B12096.5;28758 B12096.6;28358 B12096\
      .35;28832 B12096.36;31450 B12096.7;31579 B12096.8;23700 B12096.51;32724 B12096.52;33167 \
      B12096.13;37183 B12096.14;38480 B12096.39;38588 B12096.40;39245 B12096.15;39414 B12096.1\
      6;28671 B12096.53;34998 B12096.54;38499 B12096.21;38650 B12096.22;37303 B12096.43;37431 \
      B12096.44;39497 B12096.23;39679 B12096.24;33534 B12096.55;39294 B12096.56;40369 B12096.2\
      9;41539 B12096.30;41585 B12096.47;41634 B12096.48;41721 B12096.31;41826 B12096.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10002 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-131223) 2097152, degreeTerms% "10002 1;1000\
    4 -1;22721 -1;27597 -1;27827 -1;29802 -1;32191 -1;32404 -1;33357 -1;33644 -1;23700 -1;3272\
    4 -1;33167 -1;37183 -1;38480 -1;38588 -1;39245 -1;39414 -1;31388 -1;38810 -1;39145 -1;4094\
    6 -1;40989 -1;41065 -1;41257 -1;41348 -1;33534 -1;39294 -1;40369 -1;41539 -1;41585 -1;4163\
    4 -1;41721 -1;41826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10004 B12096.0;22721 B12096.57;27597 B12096.58;27827 B12096.9;29802 B12096.10;32191 B12096.37;\
    32404 B12096.38;33357 B12096.11;33644 B12096.12;23700 B12096.51;32724 B12096.52;33167 B12096.1\
    3;37183 B12096.14;38480 B12096.39;38588 B12096.40;39245 B12096.15;39414 B12096.16;31388 B12096\
    .68;38810 B12096.60;39145 B12096.25;40946 B12096.26;40989 B12096.64;41065 B12096.46;41257 B120\
    96.27;41348 B12096.28;33534 B12096.55;39294 B12096.56;40369 B12096.29;41539 B12096.30;41585 B1\
    2096.47;41634 B12096.48;41721 B12096.31;41826 B12096.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10002 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-6090177) 67108864, degreeTerms% "10002 1;10\
    003 -1;26025 -1;27688 -1;32253 -1;32457 -1;29108 -1;29853 -1;33428 -1;33728 -1;28671 -1;34\
    998 -1;38499 -1;38650 -1;37303 -1;37431 -1;39497 -1;39679 -1;31388 -1;38810 -1;39145 -1;40\
    946 -1;40989 -1;41065 -1;41257 -1;41348 -1;33534 -1;39294 -1;40369 -1;41539 -1;41585 -1;41\
    634 -1;41721 -1;41826 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10003 B12096.0;26025 B12096.61;27688 B12096.62;32253 B12096.17;32457 B12096.18;29108 B120\
      96.41;29853 B12096.42;33428 B12096.19;33728 B12096.20;28671 B12096.53;34998 B12096.54;38\
      499 B12096.21;38650 B12096.22;37303 B12096.43;37431 B12096.44;39497 B12096.23;39679 B120\
      96.24;31388 B12096.68;38810 B12096.60;39145 B12096.25;40946 B12096.26;40989 B12096.64;41\
      065 B12096.46;41257 B12096.27;41348 B12096.28;33534 B12096.55;39294 B12096.56;40369 B120\
      96.29;41539 B12096.30;41585 B12096.47;41634 B12096.48;41721 B12096.31;41826 B12096.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10009 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-473185) 33554432, degreeTerms% "10009 1;10015 -\
    1;18337 -1;20268 -1;20313 -1;21222 -1;24983 -1;28765 -1;28838 -1;31581 -1;27607 -1;29810 -1;32\
    407 -1;33647 -1;32773 -1;37190 -1;38589 -1;39415 -1;27675 -1;32459 -1;29854 -1;33734 -1;34999 \
    -1;38659 -1;37439 -1;39695 -1;38830 -1;40948 -1;41069 -1;41349 -1;39344 -1;41540 -1;41635 -1;4\
    1827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10015 B12096.0;18337 B12096.63;20268 B12096.2;20313 B12096.34;21222 B12096.4;24983 B12096\
      .50;28765 B12096.6;28838 B12096.36;31581 B12096.8;27607 B12096.58;29810 B12096.10;32407 \
      B12096.38;33647 B12096.12;32773 B12096.52;37190 B12096.14;38589 B12096.40;39415 B12096.1\
      6;27675 B12096.62;32459 B12096.18;29854 B12096.42;33734 B12096.20;34999 B12096.54;38659 \
      B12096.22;37439 B12096.44;39695 B12096.24;38830 B12096.69;40948 B12096.26;41069 B12096.4\
      6;41349 B12096.28;39344 B12096.56;41540 B12096.30;41635 B12096.48;41827 B12096.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10009 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-376533) 33554432, degreeTerms% "10009 1;10014 -\
    1;19070 -1;20268 -1;21122 -1;21222 -1;27736 -1;28765 -1;31458 -1;31581 -1;27832 -1;29810 -1;33\
    361 -1;33647 -1;33221 -1;37190 -1;39246 -1;39415 -1;32255 -1;32459 -1;33434 -1;33734 -1;38528 \
    -1;38659 -1;39513 -1;39695 -1;39174 -1;40948 -1;41258 -1;41349 -1;40402 -1;41540 -1;41722 -1;4\
    1827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10014 B12096.0;19070 B12096.1;20268 B12096.2;21122 B12096.3;21222 B12096.4;27736 B12096.5;2876\
    5 B12096.6;31458 B12096.7;31581 B12096.8;27832 B12096.9;29810 B12096.10;33361 B12096.11;33647 \
    B12096.12;33221 B12096.13;37190 B12096.14;39246 B12096.15;39415 B12096.16;32255 B12096.17;3245\
    9 B12096.18;33434 B12096.19;33734 B12096.20;38528 B12096.21;38659 B12096.22;39513 B12096.23;39\
    695 B12096.24;39174 B12096.25;40948 B12096.26;41258 B12096.27;41349 B12096.28;40402 B12096.29;\
    41540 B12096.30;41722 B12096.31;41827 B12096.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10009 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-308541) 16777216, degreeTerms% "10009 1;10013 -\
    1;19549 -1;20313 -1;21122 -1;21222 -1;28364 -1;28838 -1;31458 -1;31581 -1;32195 -1;32407 -1;33\
    361 -1;33647 -1;38481 -1;38589 -1;39246 -1;39415 -1;29131 -1;29854 -1;33434 -1;33734 -1;37315 \
    -1;37439 -1;39513 -1;39695 -1;40990 -1;41069 -1;41258 -1;41349 -1;41586 -1;41635 -1;41722 -1;4\
    1827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10013 B12096.0;19549 B12096.33;20313 B12096.34;21122 B12096.3;21222 B12096.4;28364 B12096\
      .35;28838 B12096.36;31458 B12096.7;31581 B12096.8;32195 B12096.37;32407 B12096.38;33361 \
      B12096.11;33647 B12096.12;38481 B12096.39;38589 B12096.40;39246 B12096.15;39415 B12096.1\
      6;29131 B12096.41;29854 B12096.42;33434 B12096.19;33734 B12096.20;37315 B12096.43;37439 \
      B12096.44;39513 B12096.23;39695 B12096.24;40990 B12096.64;41069 B12096.46;41258 B12096.2\
      7;41349 B12096.28;41586 B12096.47;41635 B12096.48;41722 B12096.31;41827 B12096.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10009 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1294317) 67108864, degreeTerms% "10009 1;1\
    0012 -1;22270 -1;24983 -1;27736 -1;28765 -1;28364 -1;28838 -1;31458 -1;31581 -1;23727 -1;3\
    2773 -1;33221 -1;37190 -1;38481 -1;38589 -1;39246 -1;39415 -1;28694 -1;34999 -1;38528 -1;3\
    8659 -1;37315 -1;37439 -1;39513 -1;39695 -1;33578 -1;39344 -1;40402 -1;41540 -1;41586 -1;4\
    1635 -1;41722 -1;41827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10012 B12096.0;22270 B12096.49;24983 B12096.50;27736 B12096.5;28765 B12096.6;28364 B12096\
      .35;28838 B12096.36;31458 B12096.7;31581 B12096.8;23727 B12096.51;32773 B12096.52;33221 \
      B12096.13;37190 B12096.14;38481 B12096.39;38589 B12096.40;39246 B12096.15;39415 B12096.1\
      6;28694 B12096.53;34999 B12096.54;38528 B12096.21;38659 B12096.22;37315 B12096.43;37439 \
      B12096.44;39513 B12096.23;39695 B12096.24;33578 B12096.55;39344 B12096.56;40402 B12096.2\
      9;41540 B12096.30;41586 B12096.47;41635 B12096.48;41722 B12096.31;41827 B12096.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10009 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-103187) 8388608, degreeTerms% "10009 1;10011 -\
    1;22753 -1;27607 -1;27832 -1;29810 -1;32195 -1;32407 -1;33361 -1;33647 -1;23727 -1;32773 -1;33\
    221 -1;37190 -1;38481 -1;38589 -1;39246 -1;39415 -1;31398 -1;38830 -1;39174 -1;40948 -1;40990 \
    -1;41069 -1;41258 -1;41349 -1;33578 -1;39344 -1;40402 -1;41540 -1;41586 -1;41635 -1;41722 -1;4\
    1827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10011 B12096.0;22753 B12096.57;27607 B12096.58;27832 B12096.9;29810 B12096.10;32195 B12096.37;\
    32407 B12096.38;33361 B12096.11;33647 B12096.12;23727 B12096.51;32773 B12096.52;33221 B12096.1\
    3;37190 B12096.14;38481 B12096.39;38589 B12096.40;39246 B12096.15;39415 B12096.16;31398 B12096\
    .68;38830 B12096.69;39174 B12096.25;40948 B12096.26;40990 B12096.64;41069 B12096.46;41258 B120\
    96.27;41349 B12096.28;33578 B12096.55;39344 B12096.56;40402 B12096.29;41540 B12096.30;41586 B1\
    2096.47;41635 B12096.48;41722 B12096.31;41827 B12096.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10009 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-71889) 4194304, degreeTerms% "10009 1;1001\
    0 -1;25991 -1;27675 -1;32255 -1;32459 -1;29131 -1;29854 -1;33434 -1;33734 -1;28694 -1;3499\
    9 -1;38528 -1;38659 -1;37315 -1;37439 -1;39513 -1;39695 -1;31398 -1;38830 -1;39174 -1;4094\
    8 -1;40990 -1;41069 -1;41258 -1;41349 -1;33578 -1;39344 -1;40402 -1;41540 -1;41586 -1;4163\
    5 -1;41722 -1;41827 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10010 B12096.0;25991 B12096.61;27675 B12096.62;32255 B12096.17;32459 B12096.18;29131 B120\
      96.41;29854 B12096.42;33434 B12096.19;33734 B12096.20;28694 B12096.53;34999 B12096.54;38\
      528 B12096.21;38659 B12096.22;37315 B12096.43;37439 B12096.44;39513 B12096.23;39695 B120\
      96.24;31398 B12096.68;38830 B12096.69;39174 B12096.25;40948 B12096.26;40990 B12096.64;41\
      069 B12096.46;41258 B12096.27;41349 B12096.28;33578 B12096.55;39344 B12096.56;40402 B120\
      96.29;41540 B12096.30;41586 B12096.47;41635 B12096.48;41722 B12096.31;41827 B12096.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10016 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2261093) 67108864, degreeTerms% "10016 1;1\
    0022 -1;18338 -1;20270 -1;20306 -1;21223 -1;24978 -1;28766 -1;28824 -1;31582 -1;27608 -1;2\
    9813 -1;32409 -1;33650 -1;32745 -1;37192 -1;38593 -1;39419 -1;27677 -1;32452 -1;29848 -1;3\
    3722 -1;34992 -1;38647 -1;37428 -1;39674 -1;38822 -1;40951 -1;41063 -1;41350 -1;39308 -1;4\
    1541 -1;41634 -1;41828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10022 B12096.0;18338 B12096.63;20270 B12096.2;20306 B12096.34;21223 B12096.4;24978 B12096\
      .50;28766 B12096.6;28824 B12096.36;31582 B12096.8;27608 B12096.58;29813 B12096.10;32409 \
      B12096.38;33650 B12096.12;32745 B12096.52;37192 B12096.14;38593 B12096.40;39419 B12096.1\
      6;27677 B12096.62;32452 B12096.18;29848 B12096.65;33722 B12096.20;34992 B12096.54;38647 \
      B12096.22;37428 B12096.44;39674 B12096.24;38822 B12096.60;40951 B12096.26;41063 B12096.4\
      6;41350 B12096.28;39308 B12096.56;41541 B12096.30;41634 B12096.66;41828 B12096.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10016 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1796497) 67108864, degreeTerms% "10016 1;1\
    0021 -1;19075 -1;20270 -1;21124 -1;21223 -1;27739 -1;28766 -1;31459 -1;31582 -1;27839 -1;2\
    9813 -1;33365 -1;33650 -1;33196 -1;37192 -1;39250 -1;39419 -1;32246 -1;32452 -1;33422 -1;3\
    3722 -1;38522 -1;38647 -1;39492 -1;39674 -1;39169 -1;40951 -1;41259 -1;41350 -1;40387 -1;4\
    1541 -1;41723 -1;41828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10021 B12096.0;19075 B12096.1;20270 B12096.2;21124 B12096.3;21223 B12096.4;27739 B12096.5;2876\
    6 B12096.6;31459 B12096.7;31582 B12096.8;27839 B12096.9;29813 B12096.10;33365 B12096.11;33650 \
    B12096.12;33196 B12096.13;37192 B12096.14;39250 B12096.15;39419 B12096.16;32246 B12096.17;3245\
    2 B12096.18;33422 B12096.19;33722 B12096.20;38522 B12096.21;38647 B12096.22;39492 B12096.23;39\
    674 B12096.24;39169 B12096.25;40951 B12096.26;41259 B12096.27;41350 B12096.28;40387 B12096.29;\
    41541 B12096.30;41723 B12096.31;41828 B12096.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10016 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-769293) 16777216, degreeTerms% "10016 1;10\
    020 -1;19513 -1;20306 -1;21124 -1;21223 -1;28350 -1;28824 -1;31459 -1;31582 -1;32198 -1;32\
    409 -1;33365 -1;33650 -1;38483 -1;38593 -1;39250 -1;39419 -1;29089 -1;29848 -1;33422 -1;33\
    722 -1;37294 -1;37428 -1;39492 -1;39674 -1;40984 -1;41063 -1;41259 -1;41350 -1;41585 -1;41\
    634 -1;41723 -1;41828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10020 B12096.0;19513 B12096.33;20306 B12096.34;21124 B12096.3;21223 B12096.4;28350 B12096\
      .35;28824 B12096.36;31459 B12096.7;31582 B12096.8;32198 B12096.37;32409 B12096.38;33365 \
      B12096.11;33650 B12096.12;38483 B12096.39;38593 B12096.40;39250 B12096.15;39419 B12096.1\
      6;29089 B12096.41;29848 B12096.65;33422 B12096.19;33722 B12096.20;37294 B12096.43;37428 \
      B12096.44;39492 B12096.23;39674 B12096.24;40984 B12096.64;41063 B12096.46;41259 B12096.2\
      7;41350 B12096.28;41585 B12096.67;41634 B12096.66;41723 B12096.31;41828 B12096.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12128


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10016 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1813947) 67108864, degreeTerms% "10016 1;10\
    019 -1;22249 -1;24978 -1;27739 -1;28766 -1;28350 -1;28824 -1;31459 -1;31582 -1;23711 -1;32\
    745 -1;33196 -1;37192 -1;38483 -1;38593 -1;39250 -1;39419 -1;28676 -1;34992 -1;38522 -1;38\
    647 -1;37294 -1;37428 -1;39492 -1;39674 -1;33553 -1;39308 -1;40387 -1;41541 -1;41585 -1;41\
    634 -1;41723 -1;41828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10019 B12096.0;22249 B12096.49;24978 B12096.50;27739 B12096.5;28766 B12096.6;28350 B12096\
      .35;28824 B12096.36;31459 B12096.7;31582 B12096.8;23711 B12096.51;32745 B12096.52;33196 \
      B12096.13;37192 B12096.14;38483 B12096.39;38593 B12096.40;39250 B12096.15;39419 B12096.1\
      6;28676 B12096.53;34992 B12096.54;38522 B12096.21;38647 B12096.22;37294 B12096.43;37428 \
      B12096.44;39492 B12096.23;39674 B12096.24;33553 B12096.55;39308 B12096.56;40387 B12096.2\
      9;41541 B12096.30;41585 B12096.67;41634 B12096.66;41723 B12096.31;41828 B12096.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10016 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-828441) 33554432, degreeTerms% "10016 1;10018 -\
    1;22747 -1;27608 -1;27839 -1;29813 -1;32198 -1;32409 -1;33365 -1;33650 -1;23711 -1;32745 -1;33\
    196 -1;37192 -1;38483 -1;38593 -1;39250 -1;39419 -1;31401 -1;38822 -1;39169 -1;40951 -1;40984 \
    -1;41063 -1;41259 -1;41350 -1;33553 -1;39308 -1;40387 -1;41541 -1;41585 -1;41634 -1;41723 -1;4\
    1828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10018 B12096.0;22747 B12096.57;27608 B12096.58;27839 B12096.9;29813 B12096.10;32198 B12096.37;\
    32409 B12096.38;33365 B12096.11;33650 B12096.12;23711 B12096.51;32745 B12096.52;33196 B12096.1\
    3;37192 B12096.14;38483 B12096.39;38593 B12096.40;39250 B12096.15;39419 B12096.16;31401 B12096\
    .68;38822 B12096.60;39169 B12096.25;40951 B12096.26;40984 B12096.64;41063 B12096.46;41259 B120\
    96.27;41350 B12096.28;33553 B12096.55;39308 B12096.56;40387 B12096.29;41541 B12096.30;41585 B1\
    2096.67;41634 B12096.66;41723 B12096.31;41828 B12096.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10016 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-170895) 33554432, degreeTerms% "10016 1;10017 -\
    1;25996 -1;27677 -1;32246 -1;32452 -1;29089 -1;29848 -1;33422 -1;33722 -1;28676 -1;34992 -1;38\
    522 -1;38647 -1;37294 -1;37428 -1;39492 -1;39674 -1;31401 -1;38822 -1;39169 -1;40951 -1;40984 \
    -1;41063 -1;41259 -1;41350 -1;33553 -1;39308 -1;40387 -1;41541 -1;41585 -1;41634 -1;41723 -1;4\
    1828 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10017 B12096.0;25996 B12096.61;27677 B12096.62;32246 B12096.17;32452 B12096.18;29089 B120\
      96.41;29848 B12096.65;33422 B12096.19;33722 B12096.20;28676 B12096.53;34992 B12096.54;38\
      522 B12096.21;38647 B12096.22;37294 B12096.43;37428 B12096.44;39492 B12096.23;39674 B120\
      96.24;31401 B12096.68;38822 B12096.60;39169 B12096.25;40951 B12096.26;40984 B12096.64;41\
      063 B12096.46;41259 B12096.27;41350 B12096.28;33553 B12096.55;39308 B12096.56;40387 B120\
      96.29;41541 B12096.30;41585 B12096.67;41634 B12096.66;41723 B12096.31;41828 B12096.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10023 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3660949) 33554432, degreeTerms% "10023 1;10\
    029 -1;18339 -1;20271 -1;20310 -1;21224 -1;24984 -1;28767 -1;28833 -1;31583 -1;27598 -1;29\
    811 -1;32408 -1;33649 -1;32763 -1;37194 -1;38594 -1;39420 -1;27678 -1;32456 -1;29852 -1;33\
    727 -1;35001 -1;38651 -1;37432 -1;39680 -1;38821 -1;40950 -1;41066 -1;41351 -1;39329 -1;41\
    542 -1;41636 -1;41829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10029 B12096.0;18339 B12096.63;20271 B12096.2;20310 B12096.34;21224 B12096.4;24984 B12096\
      .50;28767 B12096.6;28833 B12096.36;31583 B12096.8;27598 B12096.58;29811 B12096.10;32408 \
      B12096.38;33649 B12096.12;32763 B12096.52;37194 B12096.14;38594 B12096.40;39420 B12096.1\
      6;27678 B12096.62;32456 B12096.18;29852 B12096.42;33727 B12096.20;35001 B12096.54;38651 \
      B12096.22;37432 B12096.44;39680 B12096.24;38821 B12096.69;40950 B12096.26;41066 B12096.4\
      6;41351 B12096.28;39329 B12096.56;41542 B12096.30;41636 B12096.66;41829 B12096.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10023 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2091021) 33554432, degreeTerms% "10023 1;10\
    028 -1;19076 -1;20271 -1;21125 -1;21224 -1;27743 -1;28767 -1;31461 -1;31583 -1;27835 -1;29\
    811 -1;33363 -1;33649 -1;33214 -1;37194 -1;39251 -1;39420 -1;32251 -1;32456 -1;33427 -1;33\
    727 -1;38526 -1;38651 -1;39498 -1;39680 -1;39148 -1;40950 -1;41260 -1;41351 -1;40399 -1;41\
    542 -1;41724 -1;41829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10028 B12096.0;19076 B12096.1;20271 B12096.2;21125 B12096.3;21224 B12096.4;27743 B12096.5;2876\
    7 B12096.6;31461 B12096.7;31583 B12096.8;27835 B12096.9;29811 B12096.10;33363 B12096.11;33649 \
    B12096.12;33214 B12096.13;37194 B12096.14;39251 B12096.15;39420 B12096.16;32251 B12096.17;3245\
    6 B12096.18;33427 B12096.19;33727 B12096.20;38526 B12096.21;38651 B12096.22;39498 B12096.23;39\
    680 B12096.24;39148 B12096.25;40950 B12096.26;41260 B12096.27;41351 B12096.28;40399 B12096.29;\
    41542 B12096.30;41724 B12096.31;41829 B12096.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10023 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3961649) 67108864, degreeTerms% "10023 1;10\
    027 -1;19521 -1;20310 -1;21125 -1;21224 -1;28359 -1;28833 -1;31461 -1;31583 -1;32196 -1;32\
    408 -1;33363 -1;33649 -1;38484 -1;38594 -1;39251 -1;39420 -1;29106 -1;29852 -1;33427 -1;33\
    727 -1;37305 -1;37432 -1;39498 -1;39680 -1;40988 -1;41066 -1;41260 -1;41351 -1;41587 -1;41\
    636 -1;41724 -1;41829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10027 B12096.0;19521 B12096.33;20310 B12096.34;21125 B12096.3;21224 B12096.4;28359 B12096\
      .35;28833 B12096.36;31461 B12096.7;31583 B12096.8;32196 B12096.37;32408 B12096.38;33363 \
      B12096.11;33649 B12096.12;38484 B12096.39;38594 B12096.40;39251 B12096.15;39420 B12096.1\
      6;29106 B12096.41;29852 B12096.42;33427 B12096.19;33727 B12096.20;37305 B12096.43;37432 \
      B12096.44;39498 B12096.23;39680 B12096.24;40988 B12096.64;41066 B12096.46;41260 B12096.2\
      7;41351 B12096.28;41587 B12096.67;41636 B12096.66;41724 B12096.31;41829 B12096.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10023 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3808453) 67108864, degreeTerms% "10023 1;10\
    026 -1;22264 -1;24984 -1;27743 -1;28767 -1;28359 -1;28833 -1;31461 -1;31583 -1;23721 -1;32\
    763 -1;33214 -1;37194 -1;38484 -1;38594 -1;39251 -1;39420 -1;28697 -1;35001 -1;38526 -1;38\
    651 -1;37305 -1;37432 -1;39498 -1;39680 -1;33571 -1;39329 -1;40399 -1;41542 -1;41587 -1;41\
    636 -1;41724 -1;41829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10026 B12096.0;22264 B12096.49;24984 B12096.50;27743 B12096.5;28767 B12096.6;28359 B12096\
      .35;28833 B12096.36;31461 B12096.7;31583 B12096.8;23721 B12096.51;32763 B12096.52;33214 \
      B12096.13;37194 B12096.14;38484 B12096.39;38594 B12096.40;39251 B12096.15;39420 B12096.1\
      6;28697 B12096.53;35001 B12096.54;38526 B12096.21;38651 B12096.22;37305 B12096.43;37432 \
      B12096.44;39498 B12096.23;39680 B12096.24;33571 B12096.55;39329 B12096.56;40399 B12096.2\
      9;41542 B12096.30;41587 B12096.67;41636 B12096.66;41724 B12096.31;41829 B12096.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10023 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3547873) 67108864, degreeTerms% "10023 1;10\
    025 -1;22725 -1;27598 -1;27835 -1;29811 -1;32196 -1;32408 -1;33363 -1;33649 -1;23721 -1;32\
    763 -1;33214 -1;37194 -1;38484 -1;38594 -1;39251 -1;39420 -1;31385 -1;38821 -1;39148 -1;40\
    950 -1;40988 -1;41066 -1;41260 -1;41351 -1;33571 -1;39329 -1;40399 -1;41542 -1;41587 -1;41\
    636 -1;41724 -1;41829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10025 B12096.0;22725 B12096.57;27598 B12096.58;27835 B12096.9;29811 B12096.10;32196 B12096.37;\
    32408 B12096.38;33363 B12096.11;33649 B12096.12;23721 B12096.51;32763 B12096.52;33214 B12096.1\
    3;37194 B12096.14;38484 B12096.39;38594 B12096.40;39251 B12096.15;39420 B12096.16;31385 B12096\
    .68;38821 B12096.69;39148 B12096.25;40950 B12096.26;40988 B12096.64;41066 B12096.46;41260 B120\
    96.27;41351 B12096.28;33571 B12096.55;39329 B12096.56;40399 B12096.29;41542 B12096.30;41587 B1\
    2096.67;41636 B12096.66;41724 B12096.31;41829 B12096.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10023 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3186659) 67108864, degreeTerms% "10023 1;10\
    024 -1;25998 -1;27678 -1;32251 -1;32456 -1;29106 -1;29852 -1;33427 -1;33727 -1;28697 -1;35\
    001 -1;38526 -1;38651 -1;37305 -1;37432 -1;39498 -1;39680 -1;31385 -1;38821 -1;39148 -1;40\
    950 -1;40988 -1;41066 -1;41260 -1;41351 -1;33571 -1;39329 -1;40399 -1;41542 -1;41587 -1;41\
    636 -1;41724 -1;41829 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10024 B12096.0;25998 B12096.61;27678 B12096.62;32251 B12096.17;32456 B12096.18;29106 B120\
      96.41;29852 B12096.42;33427 B12096.19;33727 B12096.20;28697 B12096.53;35001 B12096.54;38\
      526 B12096.21;38651 B12096.22;37305 B12096.43;37432 B12096.44;39498 B12096.23;39680 B120\
      96.24;31385 B12096.68;38821 B12096.69;39148 B12096.25;40950 B12096.26;40988 B12096.64;41\
      066 B12096.46;41260 B12096.27;41351 B12096.28;33571 B12096.55;39329 B12096.56;40399 B120\
      96.29;41542 B12096.30;41587 B12096.67;41636 B12096.66;41724 B12096.31;41829 B12096.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10030 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1398271) 67108864, degreeTerms% "10030 1;10\
    036 -1;18340 -1;20272 -1;20303 -1;21225 -1;24976 -1;28769 -1;28820 -1;31585 -1;27609 -1;29\
    819 -1;32415 -1;33659 -1;32738 -1;37199 -1;38607 -1;39433 -1;27684 -1;32450 -1;29845 -1;33\
    719 -1;34990 -1;38643 -1;37422 -1;39668 -1;38816 -1;40952 -1;41060 -1;41352 -1;39300 -1;41\
    543 -1;41631 -1;41830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10036 B12096.0;18340 B12096.63;20272 B12096.2;20303 B12096.34;21225 B12096.4;24976 B12096\
      .50;28769 B12096.6;28820 B12096.36;31585 B12096.8;27609 B12096.58;29819 B12096.10;32415 \
      B12096.38;33659 B12096.12;32738 B12096.52;37199 B12096.14;38607 B12096.40;39433 B12096.1\
      6;27684 B12096.62;32450 B12096.18;29845 B12096.65;33719 B12096.20;34990 B12096.54;38643 \
      B12096.22;37422 B12096.44;39668 B12096.24;38816 B12096.60;40952 B12096.70;41060 B12096.4\
      6;41352 B12096.28;39300 B12096.56;41543 B12096.30;41631 B12096.66;41830 B12096.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10030 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3896857) 67108864, degreeTerms% "10030 1;1\
    0035 -1;19095 -1;20272 -1;21127 -1;21225 -1;27748 -1;28769 -1;31463 -1;31585 -1;27867 -1;2\
    9819 -1;33371 -1;33659 -1;33191 -1;37199 -1;39264 -1;39433 -1;32244 -1;32450 -1;33419 -1;3\
    3719 -1;38519 -1;38643 -1;39486 -1;39668 -1;39168 -1;40952 -1;41261 -1;41352 -1;40384 -1;4\
    1543 -1;41725 -1;41830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10035 B12096.0;19095 B12096.1;20272 B12096.2;21127 B12096.71;21225 B12096.4;27748 B12096.5;287\
    69 B12096.6;31463 B12096.7;31585 B12096.8;27867 B12096.9;29819 B12096.10;33371 B12096.72;3365\
    9 B12096.12;33191 B12096.13;37199 B12096.14;39264 B12096.15;39433 B12096.16;32244 B12096.17;32\
    450 B12096.18;33419 B12096.19;33719 B12096.20;38519 B12096.21;38643 B12096.22;39486 B12096.23;\
    39668 B12096.24;39168 B12096.25;40952 B12096.70;41261 B12096.27;41352 B12096.28;40384 B12096.2\
    9;41543 B12096.30;41725 B12096.31;41830 B12096.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10030 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-475615) 16777216, degreeTerms% "10030 1;10\
    034 -1;19505 -1;20303 -1;21127 -1;21225 -1;28346 -1;28820 -1;31463 -1;31585 -1;32207 -1;32\
    415 -1;33371 -1;33659 -1;38488 -1;38607 -1;39264 -1;39433 -1;29082 -1;29845 -1;33419 -1;33\
    719 -1;37288 -1;37422 -1;39486 -1;39668 -1;40980 -1;41060 -1;41261 -1;41352 -1;41582 -1;41\
    631 -1;41725 -1;41830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10034 B12096.0;19505 B12096.33;20303 B12096.34;21127 B12096.71;21225 B12096.4;28346 B12096.35;\
    28820 B12096.36;31463 B12096.7;31585 B12096.8;32207 B12096.37;32415 B12096.38;33371 B12096.72;\
    33659 B12096.12;38488 B12096.39;38607 B12096.40;39264 B12096.15;39433 B12096.16;29082 B12096.4\
    1;29845 B12096.65;33419 B12096.19;33719 B12096.20;37288 B12096.43;37422 B12096.44;39486 B12096\
    .23;39668 B12096.24;40980 B12096.64;41060 B12096.46;41261 B12096.27;41352 B12096.28;41582 B120\
    96.67;41631 B12096.66;41725 B12096.31;41830 B12096.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10030 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-239009) 33554432, degreeTerms% "10030 1;10\
    033 -1;22243 -1;24976 -1;27748 -1;28769 -1;28346 -1;28820 -1;31463 -1;31585 -1;23704 -1;32\
    738 -1;33191 -1;37199 -1;38488 -1;38607 -1;39264 -1;39433 -1;28673 -1;34990 -1;38519 -1;38\
    643 -1;37288 -1;37422 -1;39486 -1;39668 -1;33548 -1;39300 -1;40384 -1;41543 -1;41582 -1;41\
    631 -1;41725 -1;41830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10033 B12096.0;22243 B12096.49;24976 B12096.50;27748 B12096.5;28769 B12096.6;28346 B12096\
      .35;28820 B12096.36;31463 B12096.7;31585 B12096.8;23704 B12096.51;32738 B12096.52;33191 \
      B12096.13;37199 B12096.14;38488 B12096.39;38607 B12096.40;39264 B12096.15;39433 B12096.1\
      6;28673 B12096.53;34990 B12096.54;38519 B12096.21;38643 B12096.22;37288 B12096.43;37422 \
      B12096.44;39486 B12096.23;39668 B12096.24;33548 B12096.55;39300 B12096.56;40384 B12096.2\
      9;41543 B12096.30;41582 B12096.67;41631 B12096.66;41725 B12096.31;41830 B12096.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10030 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3916319) 67108864, degreeTerms% "10030 1;1\
    0032 -1;22744 -1;27609 -1;27867 -1;29819 -1;32207 -1;32415 -1;33371 -1;33659 -1;23704 -1;3\
    2738 -1;33191 -1;37199 -1;38488 -1;38607 -1;39264 -1;39433 -1;31403 -1;38816 -1;39168 -1;4\
    0952 -1;40980 -1;41060 -1;41261 -1;41352 -1;33548 -1;39300 -1;40384 -1;41543 -1;41582 -1;4\
    1631 -1;41725 -1;41830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10032 B12096.0;22744 B12096.57;27609 B12096.58;27867 B12096.9;29819 B12096.10;32207 B12096.37;\
    32415 B12096.38;33371 B12096.72;33659 B12096.12;23704 B12096.51;32738 B12096.52;33191 B12096.1\
    3;37199 B12096.14;38488 B12096.39;38607 B12096.40;39264 B12096.15;39433 B12096.16;31403 B12096\
    .59;38816 B12096.60;39168 B12096.25;40952 B12096.70;40980 B12096.64;41060 B12096.46;41261 B120\
    96.27;41352 B12096.28;33548 B12096.55;39300 B12096.56;40384 B12096.29;41543 B12096.30;41582 B1\
    2096.67;41631 B12096.66;41725 B12096.31;41830 B12096.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10030 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3188355) 67108864, degreeTerms% "10030 1;1\
    0031 -1;26021 -1;27684 -1;32244 -1;32450 -1;29082 -1;29845 -1;33419 -1;33719 -1;28673 -1;3\
    4990 -1;38519 -1;38643 -1;37288 -1;37422 -1;39486 -1;39668 -1;31403 -1;38816 -1;39168 -1;4\
    0952 -1;40980 -1;41060 -1;41261 -1;41352 -1;33548 -1;39300 -1;40384 -1;41543 -1;41582 -1;4\
    1631 -1;41725 -1;41830 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10031 B12096.0;26021 B12096.61;27684 B12096.62;32244 B12096.17;32450 B12096.18;29082 B120\
      96.41;29845 B12096.65;33419 B12096.19;33719 B12096.20;28673 B12096.53;34990 B12096.54;38\
      519 B12096.21;38643 B12096.22;37288 B12096.43;37422 B12096.44;39486 B12096.23;39668 B120\
      96.24;31403 B12096.59;38816 B12096.60;39168 B12096.25;40952 B12096.70;40980 B12096.64;41\
      060 B12096.46;41261 B12096.27;41352 B12096.28;33548 B12096.55;39300 B12096.56;40384 B120\
      96.29;41543 B12096.30;41582 B12096.67;41631 B12096.66;41725 B12096.31;41830 B12096.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10037 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-4790741) 67108864, degreeTerms% "10037 1;1\
    0043 -1;18341 -1;20273 -1;20304 -1;21227 -1;24979 -1;28770 -1;28822 -1;31587 -1;27599 -1;2\
    9816 -1;32413 -1;33657 -1;32741 -1;37201 -1;38608 -1;39434 -1;27685 -1;32451 -1;29847 -1;3\
    3720 -1;34993 -1;38644 -1;37424 -1;39669 -1;38817 -1;40953 -1;41061 -1;41353 -1;39303 -1;4\
    1544 -1;41632 -1;41831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10043 B12096.0;18341 B12096.63;20273 B12096.2;20304 B12096.34;21227 B12096.4;24979 B12096\
      .50;28770 B12096.6;28822 B12096.36;31587 B12096.8;27599 B12096.58;29816 B12096.10;32413 \
      B12096.38;33657 B12096.12;32741 B12096.52;37201 B12096.14;38608 B12096.40;39434 B12096.1\
      6;27685 B12096.62;32451 B12096.18;29847 B12096.65;33720 B12096.20;34993 B12096.54;38644 \
      B12096.22;37424 B12096.44;39669 B12096.24;38817 B12096.60;40953 B12096.26;41061 B12096.4\
      6;41353 B12096.28;39303 B12096.56;41544 B12096.30;41632 B12096.66;41831 B12096.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12144


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10037 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3508773) 67108864, degreeTerms% "10037 1;10\
    042 -1;19096 -1;20273 -1;21128 -1;21227 -1;27752 -1;28770 -1;31465 -1;31587 -1;27857 -1;29\
    816 -1;33369 -1;33657 -1;33194 -1;37201 -1;39265 -1;39434 -1;32245 -1;32451 -1;33420 -1;33\
    720 -1;38521 -1;38644 -1;39487 -1;39669 -1;39147 -1;40953 -1;41262 -1;41353 -1;40386 -1;41\
    544 -1;41726 -1;41831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10042 B12096.0;19096 B12096.1;20273 B12096.2;21128 B12096.3;21227 B12096.4;27752 B12096.5;2877\
    0 B12096.6;31465 B12096.7;31587 B12096.8;27857 B12096.9;29816 B12096.10;33369 B12096.11;33657 \
    B12096.12;33194 B12096.13;37201 B12096.14;39265 B12096.15;39434 B12096.16;32245 B12096.17;3245\
    1 B12096.18;33420 B12096.19;33720 B12096.20;38521 B12096.21;38644 B12096.22;39487 B12096.23;39\
    669 B12096.24;39147 B12096.25;40953 B12096.26;41262 B12096.27;41353 B12096.28;40386 B12096.29;\
    41544 B12096.30;41726 B12096.31;41831 B12096.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10037 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2620899) 67108864, degreeTerms% "10037 1;10\
    041 -1;19506 -1;20304 -1;21128 -1;21227 -1;28348 -1;28822 -1;31465 -1;31587 -1;32202 -1;32\
    413 -1;33369 -1;33657 -1;38489 -1;38608 -1;39265 -1;39434 -1;29084 -1;29847 -1;33420 -1;33\
    720 -1;37290 -1;37424 -1;39487 -1;39669 -1;40981 -1;41061 -1;41262 -1;41353 -1;41583 -1;41\
    632 -1;41726 -1;41831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10041 B12096.0;19506 B12096.33;20304 B12096.34;21128 B12096.3;21227 B12096.4;28348 B12096\
      .35;28822 B12096.36;31465 B12096.7;31587 B12096.8;32202 B12096.37;32413 B12096.38;33369 \
      B12096.11;33657 B12096.12;38489 B12096.39;38608 B12096.40;39265 B12096.15;39434 B12096.1\
      6;29084 B12096.41;29847 B12096.65;33420 B12096.19;33720 B12096.20;37290 B12096.43;37424 \
      B12096.44;39487 B12096.23;39669 B12096.24;40981 B12096.64;41061 B12096.46;41262 B12096.2\
      7;41353 B12096.28;41583 B12096.67;41632 B12096.66;41726 B12096.31;41831 B12096.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10037 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-898161) 33554432, degreeTerms% "10037 1;10040 -\
    1;22246 -1;24979 -1;27752 -1;28770 -1;28348 -1;28822 -1;31465 -1;31587 -1;23707 -1;32741 -1;33\
    194 -1;37201 -1;38489 -1;38608 -1;39265 -1;39434 -1;28679 -1;34993 -1;38521 -1;38644 -1;37290 \
    -1;37424 -1;39487 -1;39669 -1;33551 -1;39303 -1;40386 -1;41544 -1;41583 -1;41632 -1;41726 -1;4\
    1831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10040 B12096.0;22246 B12096.49;24979 B12096.50;27752 B12096.5;28770 B12096.6;28348 B12096\
      .35;28822 B12096.36;31465 B12096.7;31587 B12096.8;23707 B12096.51;32741 B12096.52;33194 \
      B12096.13;37201 B12096.14;38489 B12096.39;38608 B12096.40;39265 B12096.15;39434 B12096.1\
      6;28679 B12096.53;34993 B12096.54;38521 B12096.21;38644 B12096.22;37290 B12096.43;37424 \
      B12096.44;39487 B12096.23;39669 B12096.24;33551 B12096.55;39303 B12096.56;40386 B12096.2\
      9;41544 B12096.30;41583 B12096.67;41632 B12096.66;41726 B12096.31;41831 B12096.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10037 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-225671) 4194304, degreeTerms% "10037 1;1003\
    9 -1;22722 -1;27599 -1;27857 -1;29816 -1;32202 -1;32413 -1;33369 -1;33657 -1;23707 -1;3274\
    1 -1;33194 -1;37201 -1;38489 -1;38608 -1;39265 -1;39434 -1;31389 -1;38817 -1;39147 -1;4095\
    3 -1;40981 -1;41061 -1;41262 -1;41353 -1;33551 -1;39303 -1;40386 -1;41544 -1;41583 -1;4163\
    2 -1;41726 -1;41831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10039 B12096.0;22722 B12096.57;27599 B12096.58;27857 B12096.9;29816 B12096.10;32202 B12096.37;\
    32413 B12096.38;33369 B12096.11;33657 B12096.12;23707 B12096.51;32741 B12096.52;33194 B12096.1\
    3;37201 B12096.14;38489 B12096.39;38608 B12096.40;39265 B12096.15;39434 B12096.16;31389 B12096\
    .68;38817 B12096.60;39147 B12096.25;40953 B12096.26;40981 B12096.64;41061 B12096.46;41262 B120\
    96.27;41353 B12096.28;33551 B12096.55;39303 B12096.56;40386 B12096.29;41544 B12096.30;41583 B1\
    2096.67;41632 B12096.66;41726 B12096.31;41831 B12096.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10037 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-672963) 33554432, degreeTerms% "10037 1;10038 -\
    1;26023 -1;27685 -1;32245 -1;32451 -1;29084 -1;29847 -1;33420 -1;33720 -1;28679 -1;34993 -1;38\
    521 -1;38644 -1;37290 -1;37424 -1;39487 -1;39669 -1;31389 -1;38817 -1;39147 -1;40953 -1;40981 \
    -1;41061 -1;41262 -1;41353 -1;33551 -1;39303 -1;40386 -1;41544 -1;41583 -1;41632 -1;41726 -1;4\
    1831 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10038 B12096.0;26023 B12096.61;27685 B12096.62;32245 B12096.17;32451 B12096.18;29084 B120\
      96.41;29847 B12096.65;33420 B12096.19;33720 B12096.20;28679 B12096.53;34993 B12096.54;38\
      521 B12096.21;38644 B12096.22;37290 B12096.43;37424 B12096.44;39487 B12096.23;39669 B120\
      96.24;31389 B12096.68;38817 B12096.60;39147 B12096.25;40953 B12096.26;40981 B12096.64;41\
      061 B12096.46;41262 B12096.27;41353 B12096.28;33551 B12096.55;39303 B12096.56;40386 B120\
      96.29;41544 B12096.30;41583 B12096.67;41632 B12096.66;41726 B12096.31;41831 B12096.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10044 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1376111) 67108864, degreeTerms% "10044 1;10\
    050 -1;18342 -1;20274 -1;20307 -1;21228 -1;24985 -1;28772 -1;28831 -1;31589 -1;27595 -1;29\
    814 -1;32411 -1;33656 -1;32759 -1;37204 -1;38609 -1;39435 -1;27687 -1;32455 -1;29851 -1;33\
    725 -1;35002 -1;38648 -1;37429 -1;39675 -1;38816 -1;40952 -1;41064 -1;41354 -1;39324 -1;41\
    545 -1;41635 -1;41832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10050 B12096.0;18342 B12096.63;20274 B12096.2;20307 B12096.34;21228 B12096.4;24985 B12096\
      .50;28772 B12096.6;28831 B12096.36;31589 B12096.8;27595 B12096.58;29814 B12096.10;32411 \
      B12096.38;33656 B12096.12;32759 B12096.52;37204 B12096.14;38609 B12096.40;39435 B12096.1\
      6;27687 B12096.62;32455 B12096.18;29851 B12096.42;33725 B12096.20;35002 B12096.54;38648 \
      B12096.22;37429 B12096.44;39675 B12096.24;38816 B12096.69;40952 B12096.26;41064 B12096.4\
      6;41354 B12096.28;39324 B12096.56;41545 B12096.30;41635 B12096.66;41832 B12096.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10044 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3207695) 67108864, degreeTerms% "10044 1;10\
    049 -1;19097 -1;20274 -1;21129 -1;21228 -1;27756 -1;28772 -1;31470 -1;31589 -1;27853 -1;29\
    814 -1;33367 -1;33656 -1;33212 -1;37204 -1;39266 -1;39435 -1;32250 -1;32455 -1;33425 -1;33\
    725 -1;38525 -1;38648 -1;39493 -1;39675 -1;39144 -1;40952 -1;41263 -1;41354 -1;40398 -1;41\
    545 -1;41727 -1;41832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10049 B12096.0;19097 B12096.1;20274 B12096.2;21129 B12096.3;21228 B12096.4;27756 B12096.73;287\
    72 B12096.6;31470 B12096.7;31589 B12096.8;27853 B12096.9;29814 B12096.10;33367 B12096.11;3365\
    6 B12096.12;33212 B12096.13;37204 B12096.14;39266 B12096.15;39435 B12096.16;32250 B12096.17;32\
    455 B12096.18;33425 B12096.19;33725 B12096.20;38525 B12096.74;38648 B12096.22;39493 B12096.23;\
    39675 B12096.24;39144 B12096.25;40952 B12096.26;41263 B12096.27;41354 B12096.28;40398 B12096.2\
    9;41545 B12096.30;41727 B12096.31;41832 B12096.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10044 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3231449) 67108864, degreeTerms% "10044 1;10\
    048 -1;19514 -1;20307 -1;21129 -1;21228 -1;28357 -1;28831 -1;31470 -1;31589 -1;32200 -1;32\
    411 -1;33367 -1;33656 -1;38492 -1;38609 -1;39266 -1;39435 -1;29101 -1;29851 -1;33425 -1;33\
    725 -1;37301 -1;37429 -1;39493 -1;39675 -1;40986 -1;41064 -1;41263 -1;41354 -1;41586 -1;41\
    635 -1;41727 -1;41832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10048 B12096.0;19514 B12096.33;20307 B12096.34;21129 B12096.3;21228 B12096.4;28357 B12096\
      .35;28831 B12096.36;31470 B12096.7;31589 B12096.8;32200 B12096.37;32411 B12096.38;33367 \
      B12096.11;33656 B12096.12;38492 B12096.39;38609 B12096.40;39266 B12096.15;39435 B12096.1\
      6;29101 B12096.41;29851 B12096.42;33425 B12096.19;33725 B12096.20;37301 B12096.43;37429 \
      B12096.44;39493 B12096.23;39675 B12096.24;40986 B12096.64;41064 B12096.46;41263 B12096.2\
      7;41354 B12096.28;41586 B12096.67;41635 B12096.66;41727 B12096.31;41832 B12096.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10044 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2069657) 67108864, degreeTerms% "10044 1;10\
    047 -1;22261 -1;24985 -1;27756 -1;28772 -1;28357 -1;28831 -1;31470 -1;31589 -1;23717 -1;32\
    759 -1;33212 -1;37204 -1;38492 -1;38609 -1;39266 -1;39435 -1;28706 -1;35002 -1;38525 -1;38\
    648 -1;37301 -1;37429 -1;39493 -1;39675 -1;33569 -1;39324 -1;40398 -1;41545 -1;41586 -1;41\
    635 -1;41727 -1;41832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10047 B12096.0;22261 B12096.49;24985 B12096.50;27756 B12096.73;28772 B12096.6;28357 B12096.35;\
    28831 B12096.36;31470 B12096.7;31589 B12096.8;23717 B12096.51;32759 B12096.52;33212 B12096.13;\
    37204 B12096.14;38492 B12096.39;38609 B12096.40;39266 B12096.15;39435 B12096.16;28706 B12096.5\
    3;35002 B12096.54;38525 B12096.74;38648 B12096.22;37301 B12096.43;37429 B12096.44;39493 B12096\
    .23;39675 B12096.24;33569 B12096.55;39324 B12096.56;40398 B12096.29;41545 B12096.30;41586 B120\
    96.67;41635 B12096.66;41727 B12096.31;41832 B12096.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10044 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-421493) 33554432, degreeTerms% "10044 1;10046 -\
    1;22718 -1;27595 -1;27853 -1;29814 -1;32200 -1;32411 -1;33367 -1;33656 -1;23717 -1;32759 -1;33\
    212 -1;37204 -1;38492 -1;38609 -1;39266 -1;39435 -1;31382 -1;38816 -1;39144 -1;40952 -1;40986 \
    -1;41064 -1;41263 -1;41354 -1;33569 -1;39324 -1;40398 -1;41545 -1;41586 -1;41635 -1;41727 -1;4\
    1832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10046 B12096.0;22718 B12096.57;27595 B12096.58;27853 B12096.9;29814 B12096.10;32200 B12096.37;\
    32411 B12096.38;33367 B12096.11;33656 B12096.12;23717 B12096.51;32759 B12096.52;33212 B12096.1\
    3;37204 B12096.14;38492 B12096.39;38609 B12096.40;39266 B12096.15;39435 B12096.16;31382 B12096\
    .68;38816 B12096.69;39144 B12096.25;40952 B12096.26;40986 B12096.64;41064 B12096.46;41263 B120\
    96.27;41354 B12096.28;33569 B12096.55;39324 B12096.56;40398 B12096.29;41545 B12096.30;41586 B1\
    2096.67;41635 B12096.66;41727 B12096.31;41832 B12096.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10044 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-70073) 4194304, degreeTerms% "10044 1;1004\
    5 -1;26026 -1;27687 -1;32250 -1;32455 -1;29101 -1;29851 -1;33425 -1;33725 -1;28706 -1;3500\
    2 -1;38525 -1;38648 -1;37301 -1;37429 -1;39493 -1;39675 -1;31382 -1;38816 -1;39144 -1;4095\
    2 -1;40986 -1;41064 -1;41263 -1;41354 -1;33569 -1;39324 -1;40398 -1;41545 -1;41586 -1;4163\
    5 -1;41727 -1;41832 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10045 B12096.0;26026 B12096.61;27687 B12096.62;32250 B12096.17;32455 B12096.18;29101 B120\
      96.41;29851 B12096.42;33425 B12096.19;33725 B12096.20;28706 B12096.53;35002 B12096.54;38\
      525 B12096.74;38648 B12096.22;37301 B12096.43;37429 B12096.44;39493 B12096.23;39675 B120\
      96.24;31382 B12096.68;38816 B12096.69;39144 B12096.25;40952 B12096.26;40986 B12096.64;41\
      064 B12096.46;41263 B12096.27;41354 B12096.28;33569 B12096.55;39324 B12096.56;40398 B120\
      96.29;41545 B12096.30;41586 B12096.67;41635 B12096.66;41727 B12096.31;41832 B12096.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10051 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-501897) 33554432, degreeTerms% "10051 1;10\
    057 -1;18343 -1;20314 -1;20323 -1;21229 -1;25024 -1;28841 -1;28853 -1;31592 -1;27690 -1;29\
    858 -1;32466 -1;33740 -1;35104 -1;37440 -1;38661 -1;39696 -1;27701 -1;32476 -1;29866 -1;33\
    753 -1;35117 -1;38671 -1;37461 -1;39723 -1;40900 -1;41070 -1;41083 -1;41412 -1;41469 -1;41\
    742 -1;41755 -1;41873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10057 B12096.75;18343 B12096.76;20314 B12096.77;20323 B12096.78;21229 B12096.79;25024 B12096.8\
    0;28841 B12096.81;28853 B12096.82;31592 B12096.83;27690 B12096.84;29858 B12096.85;32466 B12096\
    .86;33740 B12096.87;35104 B12096.88;37440 B12096.89;38661 B12096.90;39696 B12096.91;27701 B120\
    96.92;32476 B12096.93;29866 B12096.94;33753 B12096.95;35117 B12096.96;38671 B12096.97;37461 B1\
    2096.98;39723 B12096.99;40900 B12096.100;41070 B12096.101;41083 B12096.102;41412 B12096.103;41\
    469 B12096.104;41742 B12096.105;41755 B12096.106;41873 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10051 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-945747) 67108864, degreeTerms% "10051 1;10\
    056 -1;19550 -1;20314 -1;21131 -1;21229 -1;28367 -1;28841 -1;31473 -1;31592 -1;29137 -1;29\
    858 -1;33440 -1;33740 -1;37316 -1;37440 -1;39514 -1;39696 -1;32276 -1;32476 -1;33452 -1;33\
    753 -1;38544 -1;38671 -1;39527 -1;39723 -1;40992 -1;41070 -1;41355 -1;41412 -1;41637 -1;41\
    742 -1;41833 -1;41873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10056 B12096.75;19550 B12096.108;20314 B12096.77;21131 B12096.109;21229 B12096.79;28367 B12096\
    .110;28841 B12096.81;31473 B12096.111;31592 B12096.83;29137 B12096.112;29858 B12096.85;33440 B\
    12096.113;33740 B12096.87;37316 B12096.114;37440 B12096.89;39514 B12096.115;39696 B12096.91;32\
    276 B12096.116;32476 B12096.93;33452 B12096.117;33753 B12096.95;38544 B12096.118;38671 B12096.\
    97;39527 B12096.119;39723 B12096.99;40992 B12096.120;41070 B12096.101;41355 B12096.121;41412 B\
    12096.103;41637 B12096.122;41742 B12096.105;41833 B12096.123;41873 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10051 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-70595) 4194304, degreeTerms% "10051 1;1005\
    5 -1;19584 -1;20323 -1;21131 -1;21229 -1;28378 -1;28853 -1;31473 -1;31592 -1;32265 -1;3246\
    6 -1;33440 -1;33740 -1;38532 -1;38661 -1;39514 -1;39696 -1;29182 -1;29866 -1;33452 -1;3375\
    3 -1;37349 -1;37461 -1;39527 -1;39723 -1;41004 -1;41083 -1;41355 -1;41412 -1;41650 -1;4175\
    5 -1;41833 -1;41873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10055 B12096.75;19584 B12096.124;20323 B12096.78;21131 B12096.109;21229 B12096.79;28378 B12096\
    .125;28853 B12096.82;31473 B12096.111;31592 B12096.83;32265 B12096.126;32466 B12096.86;33440 B\
    12096.113;33740 B12096.87;38532 B12096.127;38661 B12096.90;39514 B12096.115;39696 B12096.91;29\
    182 B12096.128;29866 B12096.94;33452 B12096.117;33753 B12096.95;37349 B12096.129;37461 B12096.\
    98;39527 B12096.119;39723 B12096.99;41004 B12096.130;41083 B12096.102;41355 B12096.121;41412 B\
    12096.103;41650 B12096.131;41755 B12096.106;41833 B12096.123;41873 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10051 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-526211) 33554432, degreeTerms% "10051 1;10\
    054 -1;24256 -1;25024 -1;28367 -1;28841 -1;28378 -1;28853 -1;31473 -1;31592 -1;32764 -1;35\
    104 -1;37316 -1;37440 -1;38532 -1;38661 -1;39514 -1;39696 -1;32771 -1;35117 -1;38544 -1;38\
    671 -1;37349 -1;37461 -1;39527 -1;39723 -1;41174 -1;41469 -1;41637 -1;41742 -1;41650 -1;41\
    755 -1;41833 -1;41873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10054 B12096.75;24256 B12096.132;25024 B12096.80;28367 B12096.110;28841 B12096.81;28378 B12096\
    .125;28853 B12096.82;31473 B12096.111;31592 B12096.83;32764 B12096.133;35104 B12096.88;37316 B\
    12096.114;37440 B12096.89;38532 B12096.127;38661 B12096.90;39514 B12096.115;39696 B12096.91;32\
    771 B12096.134;35117 B12096.96;38544 B12096.118;38671 B12096.97;37349 B12096.129;37461 B12096.\
    98;39527 B12096.119;39723 B12096.99;41174 B12096.135;41469 B12096.104;41637 B12096.122;41742 B\
    12096.105;41650 B12096.131;41755 B12096.106;41833 B12096.123;41873 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10051 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-521781) 33554432, degreeTerms% "10051 1;10\
    053 -1;26569 -1;27690 -1;29137 -1;29858 -1;32265 -1;32466 -1;33440 -1;33740 -1;32764 -1;35\
    104 -1;37316 -1;37440 -1;38532 -1;38661 -1;39514 -1;39696 -1;38826 -1;40900 -1;40992 -1;41\
    070 -1;41004 -1;41083 -1;41355 -1;41412 -1;41174 -1;41469 -1;41637 -1;41742 -1;41650 -1;41\
    755 -1;41833 -1;41873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10053 B12096.75;26569 B12096.136;27690 B12096.84;29137 B12096.112;29858 B12096.85;32265 B12096\
    .126;32466 B12096.86;33440 B12096.113;33740 B12096.87;32764 B12096.133;35104 B12096.88;37316 B\
    12096.114;37440 B12096.89;38532 B12096.127;38661 B12096.90;39514 B12096.115;39696 B12096.91;38\
    826 B12096.137;40900 B12096.100;40992 B12096.120;41070 B12096.101;41004 B12096.130;41083 B1209\
    6.102;41355 B12096.121;41412 B12096.103;41174 B12096.135;41469 B12096.104;41637 B12096.122;417\
    42 B12096.105;41650 B12096.131;41755 B12096.106;41833 B12096.123;41873 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12144
end
end

/- ENReplay.Batches.Degree.B0190 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12160


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10051 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-700555) 67108864, degreeTerms% "10051 1;10052 -\
    1;26582 -1;27701 -1;32276 -1;32476 -1;29182 -1;29866 -1;33452 -1;33753 -1;32771 -1;35117 -1;38\
    544 -1;38671 -1;37349 -1;37461 -1;39527 -1;39723 -1;38826 -1;40900 -1;40992 -1;41070 -1;41004 \
    -1;41083 -1;41355 -1;41412 -1;41174 -1;41469 -1;41637 -1;41742 -1;41650 -1;41755 -1;41833 -1;4\
    1873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10052 B12096.75;26582 B12096.138;27701 B12096.92;32276 B12096.116;32476 B12096.93;29182 B12096\
    .128;29866 B12096.94;33452 B12096.117;33753 B12096.95;32771 B12096.134;35117 B12096.96;38544 B\
    12096.118;38671 B12096.97;37349 B12096.129;37461 B12096.98;39527 B12096.119;39723 B12096.99;38\
    826 B12096.137;40900 B12096.100;40992 B12096.120;41070 B12096.101;41004 B12096.130;41083 B1209\
    6.102;41355 B12096.121;41412 B12096.103;41174 B12096.135;41469 B12096.104;41637 B12096.122;417\
    42 B12096.105;41650 B12096.131;41755 B12096.106;41833 B12096.123;41873 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10058 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-469675) 33554432, degreeTerms% "10058 1;10062 -\
    1;18344 -1;20315 -2;21230 -1;25025 -1;28842 -2;31593 -1;27692 -2;29859 -2;32467 -2;33741 -2;35\
    106 -2;37442 -2;38662 -2;39698 -2;40901 -1;41072 -2;41413 -1;41470 -1;41743 -2;41874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10062 B12096.139;18344 B12096.76;20315 B12096.77;20315 B12096.78;21230 B12096.79;25025 B12096.\
    80;28842 B12096.81;28842 B12096.82;31593 B12096.83;27692 B12096.84;29859 B12096.85;32467 B1209\
    6.86;33741 B12096.87;35106 B12096.88;37442 B12096.140;38662 B12096.90;39698 B12096.91;27692 B1\
    2096.92;32467 B12096.93;29859 B12096.94;33741 B12096.95;35106 B12096.96;38662 B12096.97;37442 \
    B12096.98;39698 B12096.99;40901 B12096.100;41072 B12096.101;41072 B12096.102;41413 B12096.103;\
    41470 B12096.104;41743 B12096.105;41743 B12096.106;41874 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10058 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (243879) 67108864, degreeTerms% "10058 1;1006\
    1 -1;19554 -1;20315 -1;21132 -1;21230 -1;28368 -1;28842 -1;31474 -1;31593 -1;29142 -1;2985\
    9 -1;33441 -2;33741 -2;37319 -1;37442 -1;39515 -2;39698 -2;32266 -1;32467 -1;38533 -1;3866\
    2 -1;40993 -1;41072 -1;41356 -1;41413 -1;41638 -1;41743 -1;41834 -1;41874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10061 B12096.139;19554 B12096.108;20315 B12096.77;21132 B12096.109;21230 B12096.79;28368 B1209\
    6.110;28842 B12096.81;31474 B12096.111;31593 B12096.83;29142 B12096.112;29859 B12096.85;33441 \
    B12096.113;33741 B12096.87;37319 B12096.114;37442 B12096.140;39515 B12096.115;39698 B12096.91;\
    32266 B12096.116;32467 B12096.93;33441 B12096.117;33741 B12096.95;38533 B12096.118;38662 B1209\
    6.97;39515 B12096.119;39698 B12096.99;40993 B12096.120;41072 B12096.101;41356 B12096.121;4141\
    3 B12096.103;41638 B12096.122;41743 B12096.105;41834 B12096.123;41874 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10058 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (243879) 67108864, degreeTerms% "10058 1;1006\
    1 -1;19554 -1;20315 -1;21132 -1;21230 -1;28368 -1;28842 -1;31474 -1;31593 -1;32266 -1;3246\
    7 -1;33441 -2;33741 -2;38533 -1;38662 -1;39515 -2;39698 -2;29142 -1;29859 -1;37319 -1;3744\
    2 -1;40993 -1;41072 -1;41356 -1;41413 -1;41638 -1;41743 -1;41834 -1;41874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10061 B12096.139;19554 B12096.108;20315 B12096.77;21132 B12096.109;21230 B12096.79;28368 B1209\
    6.110;28842 B12096.81;31474 B12096.111;31593 B12096.83;29142 B12096.112;29859 B12096.85;33441 \
    B12096.113;33741 B12096.87;37319 B12096.114;37442 B12096.140;39515 B12096.115;39698 B12096.91;\
    32266 B12096.116;32467 B12096.93;33441 B12096.117;33741 B12096.95;38533 B12096.118;38662 B1209\
    6.97;39515 B12096.119;39698 B12096.99;40993 B12096.120;41072 B12096.101;41356 B12096.121;4141\
    3 B12096.103;41638 B12096.122;41743 B12096.105;41834 B12096.123;41874 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10058 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-159067) 33554432, degreeTerms% "10058 1;10060 -\
    1;24257 -1;25025 -1;28368 -2;28842 -2;31474 -1;31593 -1;32766 -2;35106 -2;37319 -2;37442 -2;38\
    533 -2;38662 -2;39515 -2;39698 -2;41175 -1;41470 -1;41638 -2;41743 -2;41834 -1;41874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10060 B12096.139;24257 B12096.132;25025 B12096.80;28368 B12096.110;28842 B12096.81;28368 B1209\
    6.125;28842 B12096.82;31474 B12096.111;31593 B12096.83;32766 B12096.133;35106 B12096.88;37319 \
    B12096.114;37442 B12096.140;38533 B12096.127;38662 B12096.90;39515 B12096.115;39698 B12096.91;\
    32766 B12096.134;35106 B12096.96;38533 B12096.118;38662 B12096.97;37319 B12096.129;37442 B1209\
    6.98;39515 B12096.119;39698 B12096.99;41175 B12096.135;41470 B12096.104;41638 B12096.122;4174\
    3 B12096.105;41638 B12096.131;41743 B12096.106;41834 B12096.123;41874 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10058 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (225281) 67108864, degreeTerms% "10058 1;1005\
    9 -1;26571 -1;27692 -1;29142 -1;29859 -1;32266 -1;32467 -1;33441 -1;33741 -1;32766 -1;3510\
    6 -1;37319 -1;37442 -1;38533 -1;38662 -1;39515 -1;39698 -1;38827 -1;40901 -1;40993 -2;4107\
    2 -2;41356 -1;41413 -1;41175 -1;41470 -1;41638 -2;41743 -2;41834 -1;41874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10059 B12096.139;26571 B12096.136;27692 B12096.84;29142 B12096.112;29859 B12096.85;32266 B1209\
    6.126;32467 B12096.86;33441 B12096.113;33741 B12096.87;32766 B12096.133;35106 B12096.88;37319 \
    B12096.114;37442 B12096.140;38533 B12096.127;38662 B12096.90;39515 B12096.115;39698 B12096.91;\
    38827 B12096.137;40901 B12096.100;40993 B12096.120;41072 B12096.101;40993 B12096.130;41072 B12\
    096.102;41356 B12096.121;41413 B12096.103;41175 B12096.135;41470 B12096.104;41638 B12096.122;4\
    1743 B12096.105;41638 B12096.131;41743 B12096.106;41834 B12096.123;41874 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10058 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (225281) 67108864, degreeTerms% "10058 1;1005\
    9 -1;26571 -1;27692 -1;32266 -1;32467 -1;29142 -1;29859 -1;33441 -1;33741 -1;32766 -1;3510\
    6 -1;38533 -1;38662 -1;37319 -1;37442 -1;39515 -1;39698 -1;38827 -1;40901 -1;40993 -2;4107\
    2 -2;41356 -1;41413 -1;41175 -1;41470 -1;41638 -2;41743 -2;41834 -1;41874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10059 B12096.139;26571 B12096.136;27692 B12096.84;29142 B12096.112;29859 B12096.85;32266 B1209\
    6.126;32467 B12096.86;33441 B12096.113;33741 B12096.87;32766 B12096.133;35106 B12096.88;37319 \
    B12096.114;37442 B12096.140;38533 B12096.127;38662 B12096.90;39515 B12096.115;39698 B12096.91;\
    38827 B12096.137;40901 B12096.100;40993 B12096.120;41072 B12096.101;40993 B12096.130;41072 B12\
    096.102;41356 B12096.121;41413 B12096.103;41175 B12096.135;41470 B12096.104;41638 B12096.122;4\
    1743 B12096.105;41638 B12096.131;41743 B12096.106;41834 B12096.123;41874 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10063 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-141341) 16777216, degreeTerms% "10063 1;10069 -\
    1;18345 -1;20316 -1;20324 -1;21231 -1;25018 -1;28843 -1;28854 -1;31594 -1;27693 -1;29860 -1;32\
    469 -1;33744 -1;35089 -1;37441 -1;38663 -1;39699 -1;27702 -1;32478 -1;29869 -1;33756 -1;35091 \
    -1;38673 -1;37452 -1;39724 -1;40903 -1;41074 -1;41084 -1;41414 -1;41464 -1;41744 -1;41756 -1;4\
    1875 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10069 B12096.75;18345 B12096.76;20316 B12096.77;20324 B12096.78;21231 B12096.79;25018 B12096.8\
    0;28843 B12096.81;28854 B12096.82;31594 B12096.83;27693 B12096.84;29860 B12096.141;32469 B1209\
    6.86;33744 B12096.87;35089 B12096.88;37441 B12096.89;38663 B12096.90;39699 B12096.91;27702 B12\
    096.92;32478 B12096.93;29869 B12096.94;33756 B12096.95;35091 B12096.96;38673 B12096.97;37452 B\
    12096.142;39724 B12096.99;40903 B12096.143;41074 B12096.101;41084 B12096.144;41414 B12096.103;\
    41464 B12096.145;41744 B12096.105;41756 B12096.106;41875 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10063 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-857777) 67108864, degreeTerms% "10063 1;10068 -\
    1;19555 -1;20316 -1;21133 -1;21231 -1;28369 -1;28843 -1;31475 -1;31594 -1;29143 -1;29860 -1;33\
    443 -1;33744 -1;37317 -1;37441 -1;39516 -1;39699 -1;32278 -1;32478 -1;33454 -1;33756 -1;38545 \
    -1;38673 -1;39528 -1;39724 -1;40995 -1;41074 -1;41357 -1;41414 -1;41639 -1;41744 -1;41835 -1;4\
    1875 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10068 B12096.75;19555 B12096.108;20316 B12096.77;21133 B12096.109;21231 B12096.79;28369 B12096\
    .110;28843 B12096.81;31475 B12096.111;31594 B12096.83;29143 B12096.112;29860 B12096.141;33443 \
    B12096.113;33744 B12096.87;37317 B12096.114;37441 B12096.89;39516 B12096.115;39699 B12096.91;3\
    2278 B12096.116;32478 B12096.93;33454 B12096.117;33756 B12096.95;38545 B12096.118;38673 B12096\
    .97;39528 B12096.119;39724 B12096.99;40995 B12096.120;41074 B12096.101;41357 B12096.121;41414 \
    B12096.103;41639 B12096.122;41744 B12096.105;41835 B12096.123;41875 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10063 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3303) 524288, degreeTerms% "10063 1;10067 -1;19\
    585 -1;20324 -1;21133 -1;21231 -1;28379 -1;28854 -1;31475 -1;31594 -1;32268 -1;32469 -1;33443 \
    -1;33744 -1;38534 -1;38663 -1;39516 -1;39699 -1;29183 -1;29869 -1;33454 -1;33756 -1;37330 -1;3\
    7452 -1;39528 -1;39724 -1;41006 -1;41084 -1;41357 -1;41414 -1;41651 -1;41756 -1;41835 -1;4187\
    5 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10067 B12096.75;19585 B12096.124;20324 B12096.78;21133 B12096.109;21231 B12096.79;28379 B12096\
    .125;28854 B12096.82;31475 B12096.111;31594 B12096.83;32268 B12096.126;32469 B12096.86;33443 B\
    12096.113;33744 B12096.87;38534 B12096.127;38663 B12096.90;39516 B12096.115;39699 B12096.91;29\
    183 B12096.128;29869 B12096.94;33454 B12096.117;33756 B12096.95;37330 B12096.129;37452 B12096.\
    142;39528 B12096.119;39724 B12096.99;41006 B12096.130;41084 B12096.144;41357 B12096.121;41414 \
    B12096.103;41651 B12096.131;41756 B12096.106;41835 B12096.123;41875 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10063 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-939753) 67108864, degreeTerms% "10063 1;10\
    066 -1;24240 -1;25018 -1;28369 -1;28843 -1;28379 -1;28854 -1;31475 -1;31594 -1;32715 -1;35\
    089 -1;37317 -1;37441 -1;38534 -1;38663 -1;39516 -1;39699 -1;32717 -1;35091 -1;38545 -1;38\
    673 -1;37330 -1;37452 -1;39528 -1;39724 -1;41147 -1;41464 -1;41639 -1;41744 -1;41651 -1;41\
    756 -1;41835 -1;41875 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10066 B12096.75;24240 B12096.132;25018 B12096.80;28369 B12096.110;28843 B12096.81;28379 B12096\
    .125;28854 B12096.82;31475 B12096.111;31594 B12096.83;32715 B12096.133;35089 B12096.88;37317 B\
    12096.114;37441 B12096.89;38534 B12096.127;38663 B12096.90;39516 B12096.115;39699 B12096.91;32\
    717 B12096.134;35091 B12096.96;38545 B12096.118;38673 B12096.97;37330 B12096.129;37452 B12096.\
    142;39528 B12096.119;39724 B12096.99;41147 B12096.135;41464 B12096.145;41639 B12096.122;41744 \
    B12096.105;41651 B12096.131;41756 B12096.106;41835 B12096.123;41875 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10063 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-974571) 67108864, degreeTerms% "10063 1;10\
    065 -1;26570 -1;27693 -1;29143 -1;29860 -1;32268 -1;32469 -1;33443 -1;33744 -1;32715 -1;35\
    089 -1;37317 -1;37441 -1;38534 -1;38663 -1;39516 -1;39699 -1;38824 -1;40903 -1;40995 -1;41\
    074 -1;41006 -1;41084 -1;41357 -1;41414 -1;41147 -1;41464 -1;41639 -1;41744 -1;41651 -1;41\
    756 -1;41835 -1;41875 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10065 B12096.75;26570 B12096.136;27693 B12096.84;29143 B12096.112;29860 B12096.141;32268 B1209\
    6.126;32469 B12096.86;33443 B12096.113;33744 B12096.87;32715 B12096.133;35089 B12096.88;37317 \
    B12096.114;37441 B12096.89;38534 B12096.127;38663 B12096.90;39516 B12096.115;39699 B12096.91;3\
    8824 B12096.137;40903 B12096.143;40995 B12096.120;41074 B12096.101;41006 B12096.130;41084 B120\
    96.144;41357 B12096.121;41414 B12096.103;41147 B12096.135;41464 B12096.145;41639 B12096.122;41\
    744 B12096.105;41651 B12096.131;41756 B12096.106;41835 B12096.123;41875 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10063 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-162283) 16777216, degreeTerms% "10063 1;10\
    064 -1;26577 -1;27702 -1;32278 -1;32478 -1;29183 -1;29869 -1;33454 -1;33756 -1;32717 -1;35\
    091 -1;38545 -1;38673 -1;37330 -1;37452 -1;39528 -1;39724 -1;38824 -1;40903 -1;40995 -1;41\
    074 -1;41006 -1;41084 -1;41357 -1;41414 -1;41147 -1;41464 -1;41639 -1;41744 -1;41651 -1;41\
    756 -1;41835 -1;41875 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10064 B12096.75;26577 B12096.138;27702 B12096.92;32278 B12096.116;32478 B12096.93;29183 B12096\
    .128;29869 B12096.94;33454 B12096.117;33756 B12096.95;32717 B12096.134;35091 B12096.96;38545 B\
    12096.118;38673 B12096.97;37330 B12096.129;37452 B12096.142;39528 B12096.119;39724 B12096.99;3\
    8824 B12096.137;40903 B12096.143;40995 B12096.120;41074 B12096.101;41006 B12096.130;41084 B120\
    96.144;41357 B12096.121;41414 B12096.103;41147 B12096.135;41464 B12096.145;41639 B12096.122;41\
    744 B12096.105;41651 B12096.131;41756 B12096.106;41835 B12096.123;41875 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10070 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1145255) 67108864, degreeTerms% "10070 1;1\
    0076 -1;18346 -1;20317 -1;20326 -1;21232 -1;25026 -1;28845 -1;28857 -1;31595 -1;27691 -1;2\
    9859 -1;32468 -1;33743 -1;35097 -1;37442 -1;38664 -1;39700 -1;27704 -1;32479 -1;29870 -1;3\
    3757 -1;35112 -1;38675 -1;37463 -1;39726 -1;40902 -1;41073 -1;41085 -1;41415 -1;41471 -1;4\
    1745 -1;41758 -1;41876 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10076 B12096.75;18346 B12096.76;20317 B12096.77;20326 B12096.78;21232 B12096.79;25026 B12096.8\
    0;28845 B12096.81;28857 B12096.82;31595 B12096.83;27691 B12096.84;29859 B12096.141;32468 B1209\
    6.86;33743 B12096.87;35097 B12096.88;37442 B12096.89;38664 B12096.90;39700 B12096.91;27704 B12\
    096.92;32479 B12096.93;29870 B12096.94;33757 B12096.95;35112 B12096.96;38675 B12096.97;37463 B\
    12096.98;39726 B12096.99;40902 B12096.146;41073 B12096.101;41085 B12096.102;41415 B12096.103;4\
    1471 B12096.145;41745 B12096.105;41758 B12096.106;41876 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10070 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-689375) 67108864, degreeTerms% "10070 1;10\
    075 -1;19556 -1;20317 -1;21134 -1;21232 -1;28370 -1;28845 -1;31476 -1;31595 -1;29141 -1;29\
    859 -1;33442 -1;33743 -1;37318 -1;37442 -1;39517 -1;39700 -1;32279 -1;32479 -1;33455 -1;33\
    757 -1;38547 -1;38675 -1;39530 -1;39726 -1;40994 -1;41073 -1;41358 -1;41415 -1;41640 -1;41\
    745 -1;41836 -1;41876 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10075 B12096.75;19556 B12096.108;20317 B12096.77;21134 B12096.109;21232 B12096.79;28370 B12096\
    .110;28845 B12096.81;31476 B12096.111;31595 B12096.83;29141 B12096.112;29859 B12096.141;33442 \
    B12096.113;33743 B12096.87;37318 B12096.114;37442 B12096.89;39517 B12096.115;39700 B12096.91;3\
    2279 B12096.116;32479 B12096.93;33455 B12096.117;33757 B12096.95;38547 B12096.118;38675 B12096\
    .97;39530 B12096.119;39726 B12096.99;40994 B12096.120;41073 B12096.101;41358 B12096.121;41415 \
    B12096.103;41640 B12096.122;41745 B12096.105;41836 B12096.123;41876 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10070 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-825817) 33554432, degreeTerms% "10070 1;10\
    074 -1;19587 -1;20326 -1;21134 -1;21232 -1;28381 -1;28857 -1;31476 -1;31595 -1;32267 -1;32\
    468 -1;33442 -1;33743 -1;38535 -1;38664 -1;39517 -1;39700 -1;29184 -1;29870 -1;33455 -1;33\
    757 -1;37350 -1;37463 -1;39530 -1;39726 -1;41007 -1;41085 -1;41358 -1;41415 -1;41653 -1;41\
    758 -1;41836 -1;41876 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10074 B12096.75;19587 B12096.124;20326 B12096.78;21134 B12096.109;21232 B12096.79;28381 B12096\
    .125;28857 B12096.82;31476 B12096.111;31595 B12096.83;32267 B12096.126;32468 B12096.86;33442 B\
    12096.113;33743 B12096.87;38535 B12096.127;38664 B12096.90;39517 B12096.115;39700 B12096.91;29\
    184 B12096.128;29870 B12096.94;33455 B12096.117;33757 B12096.95;37350 B12096.129;37463 B12096.\
    98;39530 B12096.119;39726 B12096.99;41007 B12096.130;41085 B12096.102;41358 B12096.121;41415 B\
    12096.103;41653 B12096.131;41758 B12096.106;41836 B12096.123;41876 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12176


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10070 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-151763) 8388608, degreeTerms% "10070 1;1007\
    3 -1;24258 -1;25026 -1;28370 -1;28845 -1;28381 -1;28857 -1;31476 -1;31595 -1;32749 -1;3509\
    7 -1;37318 -1;37442 -1;38535 -1;38664 -1;39517 -1;39700 -1;32769 -1;35112 -1;38547 -1;3867\
    5 -1;37350 -1;37463 -1;39530 -1;39726 -1;41168 -1;41471 -1;41640 -1;41745 -1;41653 -1;4175\
    8 -1;41836 -1;41876 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10073 B12096.75;24258 B12096.132;25026 B12096.80;28370 B12096.110;28845 B12096.81;28381 B12096\
    .125;28857 B12096.82;31476 B12096.111;31595 B12096.83;32749 B12096.133;35097 B12096.88;37318 B\
    12096.114;37442 B12096.89;38535 B12096.127;38664 B12096.90;39517 B12096.115;39700 B12096.91;32\
    769 B12096.134;35112 B12096.96;38547 B12096.118;38675 B12096.97;37350 B12096.129;37463 B12096.\
    98;39530 B12096.119;39726 B12096.99;41168 B12096.135;41471 B12096.145;41640 B12096.122;41745 B\
    12096.105;41653 B12096.131;41758 B12096.106;41836 B12096.123;41876 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10070 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1329757) 67108864, degreeTerms% "10070 1;10\
    072 -1;26545 -1;27691 -1;29141 -1;29859 -1;32267 -1;32468 -1;33442 -1;33743 -1;32749 -1;35\
    097 -1;37318 -1;37442 -1;38535 -1;38664 -1;39517 -1;39700 -1;38803 -1;40902 -1;40994 -1;41\
    073 -1;41007 -1;41085 -1;41358 -1;41415 -1;41168 -1;41471 -1;41640 -1;41745 -1;41653 -1;41\
    758 -1;41836 -1;41876 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10072 B12096.75;26545 B12096.136;27691 B12096.84;29141 B12096.112;29859 B12096.141;32267 B1209\
    6.126;32468 B12096.86;33442 B12096.113;33743 B12096.87;32749 B12096.133;35097 B12096.88;37318 \
    B12096.114;37442 B12096.89;38535 B12096.127;38664 B12096.90;39517 B12096.115;39700 B12096.91;3\
    8803 B12096.137;40902 B12096.146;40994 B12096.120;41073 B12096.101;41007 B12096.130;41085 B120\
    96.102;41358 B12096.121;41415 B12096.103;41168 B12096.135;41471 B12096.145;41640 B12096.122;41\
    745 B12096.105;41653 B12096.131;41758 B12096.106;41836 B12096.123;41876 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10070 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1324803) 67108864, degreeTerms% "10070 1;10\
    071 -1;26583 -1;27704 -1;32279 -1;32479 -1;29184 -1;29870 -1;33455 -1;33757 -1;32769 -1;35\
    112 -1;38547 -1;38675 -1;37350 -1;37463 -1;39530 -1;39726 -1;38803 -1;40902 -1;40994 -1;41\
    073 -1;41007 -1;41085 -1;41358 -1;41415 -1;41168 -1;41471 -1;41640 -1;41745 -1;41653 -1;41\
    758 -1;41836 -1;41876 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10071 B12096.75;26583 B12096.138;27704 B12096.92;32279 B12096.116;32479 B12096.93;29184 B12096\
    .128;29870 B12096.94;33455 B12096.117;33757 B12096.95;32769 B12096.134;35112 B12096.96;38547 B\
    12096.118;38675 B12096.97;37350 B12096.129;37463 B12096.98;39530 B12096.119;39726 B12096.99;38\
    803 B12096.137;40902 B12096.146;40994 B12096.120;41073 B12096.101;41007 B12096.130;41085 B1209\
    6.102;41358 B12096.121;41415 B12096.103;41168 B12096.135;41471 B12096.145;41640 B12096.122;417\
    45 B12096.105;41653 B12096.131;41758 B12096.106;41836 B12096.123;41876 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10077 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1068785) 67108864, degreeTerms% "10077 1;10\
    083 -1;18347 -1;20318 -1;20325 -1;21233 -1;25027 -1;28846 -1;28856 -1;31596 -1;27695 -1;29\
    861 -1;32470 -1;33745 -1;35105 -1;37443 -1;38665 -1;39701 -1;27693 -1;32477 -1;29867 -1;33\
    755 -1;35099 -1;38674 -1;37462 -1;39725 -1;40903 -1;41075 -1;41084 -1;41416 -1;41472 -1;41\
    746 -1;41757 -1;41877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10083 B12096.75;18347 B12096.76;20318 B12096.77;20325 B12096.78;21233 B12096.79;25027 B12096.8\
    0;28846 B12096.81;28856 B12096.82;31596 B12096.83;27695 B12096.84;29861 B12096.85;32470 B12096\
    .86;33745 B12096.87;35105 B12096.88;37443 B12096.89;38665 B12096.90;39701 B12096.91;27693 B120\
    96.147;32477 B12096.93;29867 B12096.94;33755 B12096.95;35099 B12096.96;38674 B12096.97;37462 B\
    12096.142;39725 B12096.99;40903 B12096.148;41075 B12096.101;41084 B12096.102;41416 B12096.103;\
    41472 B12096.149;41746 B12096.105;41757 B12096.106;41877 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10077 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-789559) 33554432, degreeTerms% "10077 1;10082 -\
    1;19557 -1;20318 -1;21135 -1;21233 -1;28371 -1;28846 -1;31477 -1;31596 -1;29144 -1;29861 -1;33\
    444 -1;33745 -1;37320 -1;37443 -1;39518 -1;39701 -1;32277 -1;32477 -1;33453 -1;33755 -1;38546 \
    -1;38674 -1;39529 -1;39725 -1;40996 -1;41075 -1;41359 -1;41416 -1;41641 -1;41746 -1;41837 -1;4\
    1877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10082 B12096.75;19557 B12096.108;20318 B12096.77;21135 B12096.109;21233 B12096.79;28371 B12096\
    .110;28846 B12096.81;31477 B12096.111;31596 B12096.83;29144 B12096.112;29861 B12096.85;33444 B\
    12096.113;33745 B12096.87;37320 B12096.114;37443 B12096.89;39518 B12096.115;39701 B12096.91;32\
    277 B12096.116;32477 B12096.93;33453 B12096.117;33755 B12096.95;38546 B12096.118;38674 B12096.\
    97;39529 B12096.119;39725 B12096.99;40996 B12096.120;41075 B12096.101;41359 B12096.121;41416 B\
    12096.103;41641 B12096.122;41746 B12096.105;41837 B12096.123;41877 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10077 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1251787) 67108864, degreeTerms% "10077 1;10\
    081 -1;19586 -1;20325 -1;21135 -1;21233 -1;28380 -1;28856 -1;31477 -1;31596 -1;32269 -1;32\
    470 -1;33444 -1;33745 -1;38536 -1;38665 -1;39518 -1;39701 -1;29176 -1;29867 -1;33453 -1;33\
    755 -1;37340 -1;37462 -1;39529 -1;39725 -1;41005 -1;41084 -1;41359 -1;41416 -1;41652 -1;41\
    757 -1;41837 -1;41877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10081 B12096.75;19586 B12096.124;20325 B12096.78;21135 B12096.109;21233 B12096.79;28380 B12096\
    .125;28856 B12096.82;31477 B12096.111;31596 B12096.83;32269 B12096.126;32470 B12096.86;33444 B\
    12096.113;33745 B12096.87;38536 B12096.127;38665 B12096.90;39518 B12096.115;39701 B12096.91;29\
    176 B12096.128;29867 B12096.94;33453 B12096.117;33755 B12096.95;37340 B12096.129;37462 B12096.\
    142;39529 B12096.119;39725 B12096.99;41005 B12096.130;41084 B12096.102;41359 B12096.121;41416 \
    B12096.103;41652 B12096.131;41757 B12096.106;41837 B12096.123;41877 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10077 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1367717) 67108864, degreeTerms% "10077 1;10\
    080 -1;24259 -1;25027 -1;28371 -1;28846 -1;28380 -1;28856 -1;31477 -1;31596 -1;32765 -1;35\
    105 -1;37320 -1;37443 -1;38536 -1;38665 -1;39518 -1;39701 -1;32751 -1;35099 -1;38546 -1;38\
    674 -1;37340 -1;37462 -1;39529 -1;39725 -1;41169 -1;41472 -1;41641 -1;41746 -1;41652 -1;41\
    757 -1;41837 -1;41877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10080 B12096.75;24259 B12096.132;25027 B12096.80;28371 B12096.110;28846 B12096.81;28380 B12096\
    .125;28856 B12096.82;31477 B12096.111;31596 B12096.83;32765 B12096.133;35105 B12096.88;37320 B\
    12096.114;37443 B12096.89;38536 B12096.127;38665 B12096.90;39518 B12096.115;39701 B12096.91;32\
    751 B12096.134;35099 B12096.96;38546 B12096.118;38674 B12096.97;37340 B12096.129;37462 B12096.\
    142;39529 B12096.119;39725 B12096.99;41169 B12096.150;41472 B12096.149;41641 B12096.122;41746 \
    B12096.105;41652 B12096.131;41757 B12096.106;41837 B12096.123;41877 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10077 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-155883) 8388608, degreeTerms% "10077 1;1007\
    9 -1;26572 -1;27695 -1;29144 -1;29861 -1;32269 -1;32470 -1;33444 -1;33745 -1;32765 -1;3510\
    5 -1;37320 -1;37443 -1;38536 -1;38665 -1;39518 -1;39701 -1;38804 -1;40903 -1;40996 -1;4107\
    5 -1;41005 -1;41084 -1;41359 -1;41416 -1;41169 -1;41472 -1;41641 -1;41746 -1;41652 -1;4175\
    7 -1;41837 -1;41877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10079 B12096.75;26572 B12096.136;27695 B12096.84;29144 B12096.112;29861 B12096.85;32269 B12096\
    .126;32470 B12096.86;33444 B12096.113;33745 B12096.87;32765 B12096.133;35105 B12096.88;37320 B\
    12096.114;37443 B12096.89;38536 B12096.127;38665 B12096.90;39518 B12096.115;39701 B12096.91;38\
    804 B12096.151;40903 B12096.148;40996 B12096.120;41075 B12096.101;41005 B12096.130;41084 B1209\
    6.102;41359 B12096.121;41416 B12096.103;41169 B12096.150;41472 B12096.149;41641 B12096.122;417\
    46 B12096.105;41652 B12096.131;41757 B12096.106;41837 B12096.123;41877 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10077 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1346593) 67108864, degreeTerms% "10077 1;10\
    078 -1;26547 -1;27693 -1;32277 -1;32477 -1;29176 -1;29867 -1;33453 -1;33755 -1;32751 -1;35\
    099 -1;38546 -1;38674 -1;37340 -1;37462 -1;39529 -1;39725 -1;38804 -1;40903 -1;40996 -1;41\
    075 -1;41005 -1;41084 -1;41359 -1;41416 -1;41169 -1;41472 -1;41641 -1;41746 -1;41652 -1;41\
    757 -1;41837 -1;41877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10078 B12096.75;26547 B12096.138;27693 B12096.147;32277 B12096.116;32477 B12096.93;29176 B1209\
    6.128;29867 B12096.94;33453 B12096.117;33755 B12096.95;32751 B12096.134;35099 B12096.96;38546 \
    B12096.118;38674 B12096.97;37340 B12096.129;37462 B12096.142;39529 B12096.119;39725 B12096.99;\
    38804 B12096.151;40903 B12096.148;40996 B12096.120;41075 B12096.101;41005 B12096.130;41084 B12\
    096.102;41359 B12096.121;41416 B12096.103;41169 B12096.150;41472 B12096.149;41641 B12096.122;4\
    1746 B12096.105;41652 B12096.131;41757 B12096.106;41837 B12096.123;41877 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10084 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1049635) 67108864, degreeTerms% "10084 1;10\
    090 -1;18349 -1;20319 -1;20329 -1;21234 -1;25029 -1;28847 -1;28861 -1;31597 -1;27696 -1;29\
    862 -1;32471 -1;33747 -1;35107 -1;37444 -1;38666 -1;39703 -1;27709 -1;32483 -1;29875 -1;33\
    763 -1;35120 -1;38679 -1;37469 -1;39733 -1;40904 -1;41077 -1;41089 -1;41421 -1;41476 -1;41\
    751 -1;41765 -1;41883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10090 B12096.75;18349 B12096.76;20319 B12096.77;20329 B12096.78;21234 B12096.79;25029 B12096.8\
    0;28847 B12096.81;28861 B12096.82;31597 B12096.83;27696 B12096.84;29862 B12096.141;32471 B1209\
    6.86;33747 B12096.87;35107 B12096.88;37444 B12096.89;38666 B12096.90;39703 B12096.91;27709 B12\
    096.92;32483 B12096.93;29875 B12096.94;33763 B12096.95;35120 B12096.96;38679 B12096.97;37469 B\
    12096.98;39733 B12096.99;40904 B12096.152;41077 B12096.101;41089 B12096.144;41421 B12096.103;4\
    1476 B12096.104;41751 B12096.105;41765 B12096.106;41883 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10084 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-654883) 33554432, degreeTerms% "10084 1;10\
    089 -1;19551 -1;20319 -1;21136 -1;21234 -1;28372 -1;28847 -1;31478 -1;31597 -1;29138 -1;29\
    862 -1;33446 -1;33747 -1;37321 -1;37444 -1;39520 -1;39703 -1;32284 -1;32483 -1;33461 -1;33\
    763 -1;38551 -1;38679 -1;39537 -1;39733 -1;40998 -1;41077 -1;41364 -1;41421 -1;41646 -1;41\
    751 -1;41843 -1;41883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10089 B12096.75;19551 B12096.108;20319 B12096.77;21136 B12096.109;21234 B12096.79;28372 B12096\
    .110;28847 B12096.81;31478 B12096.111;31597 B12096.83;29138 B12096.112;29862 B12096.141;33446 \
    B12096.113;33747 B12096.87;37321 B12096.114;37444 B12096.89;39520 B12096.115;39703 B12096.91;3\
    2284 B12096.116;32483 B12096.93;33461 B12096.117;33763 B12096.95;38551 B12096.118;38679 B12096\
    .97;39537 B12096.119;39733 B12096.99;40998 B12096.120;41077 B12096.101;41364 B12096.121;41421 \
    B12096.103;41646 B12096.122;41751 B12096.105;41843 B12096.123;41883 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10084 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1583551) 67108864, degreeTerms% "10084 1;1\
    0088 -1;19588 -1;20329 -1;21136 -1;21234 -1;28385 -1;28861 -1;31478 -1;31597 -1;32270 -1;3\
    2471 -1;33446 -1;33747 -1;38537 -1;38666 -1;39520 -1;39703 -1;29187 -1;29875 -1;33461 -1;3\
    3763 -1;37355 -1;37469 -1;39537 -1;39733 -1;41014 -1;41089 -1;41364 -1;41421 -1;41660 -1;4\
    1765 -1;41843 -1;41883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10088 B12096.75;19588 B12096.124;20329 B12096.78;21136 B12096.109;21234 B12096.79;28385 B12096\
    .125;28861 B12096.82;31478 B12096.111;31597 B12096.83;32270 B12096.126;32471 B12096.86;33446 B\
    12096.113;33747 B12096.87;38537 B12096.127;38666 B12096.90;39520 B12096.115;39703 B12096.91;29\
    187 B12096.128;29875 B12096.94;33461 B12096.117;33763 B12096.95;37355 B12096.129;37469 B12096.\
    98;39537 B12096.119;39733 B12096.99;41014 B12096.130;41089 B12096.144;41364 B12096.121;41421 B\
    12096.103;41660 B12096.131;41765 B12096.106;41843 B12096.123;41883 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10084 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-683881) 33554432, degreeTerms% "10084 1;10\
    087 -1;24246 -1;25029 -1;28372 -1;28847 -1;28385 -1;28861 -1;31478 -1;31597 -1;32725 -1;35\
    107 -1;37321 -1;37444 -1;38537 -1;38666 -1;39520 -1;39703 -1;32736 -1;35120 -1;38551 -1;38\
    679 -1;37355 -1;37469 -1;39537 -1;39733 -1;41160 -1;41476 -1;41646 -1;41751 -1;41660 -1;41\
    765 -1;41843 -1;41883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10087 B12096.75;24246 B12096.132;25029 B12096.80;28372 B12096.110;28847 B12096.81;28385 B12096\
    .125;28861 B12096.82;31478 B12096.111;31597 B12096.83;32725 B12096.133;35107 B12096.88;37321 B\
    12096.114;37444 B12096.89;38537 B12096.127;38666 B12096.90;39520 B12096.115;39703 B12096.91;32\
    736 B12096.134;35120 B12096.96;38551 B12096.118;38679 B12096.97;37355 B12096.129;37469 B12096.\
    98;39537 B12096.119;39733 B12096.99;41160 B12096.135;41476 B12096.104;41646 B12096.122;41751 B\
    12096.105;41660 B12096.131;41765 B12096.106;41843 B12096.123;41883 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10084 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-518293) 67108864, degreeTerms% "10084 1;10\
    086 -1;26573 -1;27696 -1;29138 -1;29862 -1;32270 -1;32471 -1;33446 -1;33747 -1;32725 -1;35\
    107 -1;37321 -1;37444 -1;38537 -1;38666 -1;39520 -1;39703 -1;38828 -1;40904 -1;40998 -1;41\
    077 -1;41014 -1;41089 -1;41364 -1;41421 -1;41160 -1;41476 -1;41646 -1;41751 -1;41660 -1;41\
    765 -1;41843 -1;41883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10086 B12096.75;26573 B12096.136;27696 B12096.84;29138 B12096.112;29862 B12096.141;32270 B1209\
    6.126;32471 B12096.86;33446 B12096.113;33747 B12096.87;32725 B12096.133;35107 B12096.88;37321 \
    B12096.114;37444 B12096.89;38537 B12096.127;38666 B12096.90;39520 B12096.115;39703 B12096.91;3\
    8828 B12096.137;40904 B12096.152;40998 B12096.120;41077 B12096.101;41014 B12096.130;41089 B120\
    96.144;41364 B12096.121;41421 B12096.103;41160 B12096.135;41476 B12096.104;41646 B12096.122;41\
    751 B12096.105;41660 B12096.131;41765 B12096.106;41843 B12096.123;41883 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10084 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-928165) 67108864, degreeTerms% "10084 1;10\
    085 -1;26586 -1;27709 -1;32284 -1;32483 -1;29187 -1;29875 -1;33461 -1;33763 -1;32736 -1;35\
    120 -1;38551 -1;38679 -1;37355 -1;37469 -1;39537 -1;39733 -1;38828 -1;40904 -1;40998 -1;41\
    077 -1;41014 -1;41089 -1;41364 -1;41421 -1;41160 -1;41476 -1;41646 -1;41751 -1;41660 -1;41\
    765 -1;41843 -1;41883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10085 B12096.75;26586 B12096.138;27709 B12096.92;32284 B12096.116;32483 B12096.93;29187 B12096\
    .128;29875 B12096.94;33461 B12096.117;33763 B12096.95;32736 B12096.134;35120 B12096.96;38551 B\
    12096.118;38679 B12096.97;37355 B12096.129;37469 B12096.98;39537 B12096.119;39733 B12096.99;38\
    828 B12096.137;40904 B12096.152;40998 B12096.120;41077 B12096.101;41014 B12096.130;41089 B1209\
    6.144;41364 B12096.121;41421 B12096.103;41160 B12096.135;41476 B12096.104;41646 B12096.122;417\
    51 B12096.105;41660 B12096.131;41765 B12096.106;41843 B12096.123;41883 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10091 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-346391) 67108864, degreeTerms% "10091 1;10\
    097 -1;18350 -1;20320 -1;20330 -1;21235 -1;25032 -1;28849 -1;28862 -1;31598 -1;27697 -1;29\
    863 -1;32472 -1;33748 -1;35110 -1;37445 -1;38667 -1;39704 -1;27707 -1;32482 -1;29874 -1;33\
    762 -1;35122 -1;38680 -1;37470 -1;39734 -1;40904 -1;41078 -1;41089 -1;41422 -1;41477 -1;41\
    752 -1;41766 -1;41884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10097 B12096.75;18350 B12096.76;20320 B12096.77;20330 B12096.78;21235 B12096.79;25032 B12096.8\
    0;28849 B12096.81;28862 B12096.82;31598 B12096.83;27697 B12096.84;29863 B12096.85;32472 B12096\
    .86;33748 B12096.87;35110 B12096.88;37445 B12096.89;38667 B12096.90;39704 B12096.91;27707 B120\
    96.92;32482 B12096.93;29874 B12096.94;33762 B12096.95;35122 B12096.96;38680 B12096.97;37470 B1\
    2096.98;39734 B12096.99;40904 B12096.100;41078 B12096.101;41089 B12096.102;41422 B12096.103;41\
    477 B12096.104;41752 B12096.105;41766 B12096.106;41884 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12192


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10091 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-271709) 33554432, degreeTerms% "10091 1;10096 -\
    1;19552 -1;20320 -1;21138 -1;21235 -1;28374 -1;28849 -1;31480 -1;31598 -1;29140 -1;29863 -1;33\
    447 -1;33748 -1;37323 -1;37445 -1;39521 -1;39704 -1;32282 -1;32482 -1;33460 -1;33762 -1;38552 \
    -1;38680 -1;39538 -1;39734 -1;40999 -1;41078 -1;41365 -1;41422 -1;41647 -1;41752 -1;41844 -1;4\
    1884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10096 B12096.75;19552 B12096.108;20320 B12096.77;21138 B12096.109;21235 B12096.79;28374 B12096\
    .110;28849 B12096.81;31480 B12096.111;31598 B12096.83;29140 B12096.112;29863 B12096.85;33447 B\
    12096.113;33748 B12096.87;37323 B12096.114;37445 B12096.89;39521 B12096.115;39704 B12096.91;32\
    282 B12096.116;32482 B12096.93;33460 B12096.117;33762 B12096.95;38552 B12096.118;38680 B12096.\
    97;39538 B12096.119;39734 B12096.99;40999 B12096.120;41078 B12096.101;41365 B12096.121;41422 B\
    12096.103;41647 B12096.122;41752 B12096.105;41844 B12096.123;41884 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10091 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-62885) 16777216, degreeTerms% "10091 1;1009\
    5 -1;19589 -1;20330 -1;21138 -1;21235 -1;28386 -1;28862 -1;31480 -1;31598 -1;32271 -1;3247\
    2 -1;33447 -1;33748 -1;38538 -1;38667 -1;39521 -1;39704 -1;29185 -1;29874 -1;33460 -1;3376\
    2 -1;37357 -1;37470 -1;39538 -1;39734 -1;41013 -1;41089 -1;41365 -1;41422 -1;41661 -1;4176\
    6 -1;41844 -1;41884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10095 B12096.75;19589 B12096.124;20330 B12096.78;21138 B12096.109;21235 B12096.79;28386 B12096\
    .125;28862 B12096.82;31480 B12096.111;31598 B12096.83;32271 B12096.126;32472 B12096.86;33447 B\
    12096.113;33748 B12096.87;38538 B12096.127;38667 B12096.90;39521 B12096.115;39704 B12096.91;29\
    185 B12096.128;29874 B12096.94;33460 B12096.117;33762 B12096.95;37357 B12096.129;37470 B12096.\
    98;39538 B12096.119;39734 B12096.99;41013 B12096.130;41089 B12096.102;41365 B12096.121;41422 B\
    12096.103;41661 B12096.131;41766 B12096.106;41844 B12096.123;41884 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10091 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-599869) 67108864, degreeTerms% "10091 1;10094 -\
    1;24260 -1;25032 -1;28374 -1;28849 -1;28386 -1;28862 -1;31480 -1;31598 -1;32767 -1;35110 -1;37\
    323 -1;37445 -1;38538 -1;38667 -1;39521 -1;39704 -1;32757 -1;35122 -1;38552 -1;38680 -1;37357 \
    -1;37470 -1;39538 -1;39734 -1;41179 -1;41477 -1;41647 -1;41752 -1;41661 -1;41766 -1;41844 -1;4\
    1884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10094 B12096.75;24260 B12096.132;25032 B12096.80;28374 B12096.110;28849 B12096.81;28386 B12096\
    .125;28862 B12096.82;31480 B12096.111;31598 B12096.83;32767 B12096.133;35110 B12096.88;37323 B\
    12096.114;37445 B12096.89;38538 B12096.127;38667 B12096.90;39521 B12096.115;39704 B12096.91;32\
    757 B12096.134;35122 B12096.96;38552 B12096.118;38680 B12096.97;37357 B12096.129;37470 B12096.\
    98;39538 B12096.119;39734 B12096.99;41179 B12096.135;41477 B12096.104;41647 B12096.122;41752 B\
    12096.105;41661 B12096.131;41766 B12096.106;41844 B12096.123;41884 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10091 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-234713) 67108864, degreeTerms% "10091 1;10093 -\
    1;26574 -1;27697 -1;29140 -1;29863 -1;32271 -1;32472 -1;33447 -1;33748 -1;32767 -1;35110 -1;37\
    323 -1;37445 -1;38538 -1;38667 -1;39521 -1;39704 -1;38813 -1;40904 -1;40999 -1;41078 -1;41013 \
    -1;41089 -1;41365 -1;41422 -1;41179 -1;41477 -1;41647 -1;41752 -1;41661 -1;41766 -1;41844 -1;4\
    1884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10093 B12096.75;26574 B12096.136;27697 B12096.84;29140 B12096.112;29863 B12096.85;32271 B12096\
    .126;32472 B12096.86;33447 B12096.113;33748 B12096.87;32767 B12096.133;35110 B12096.88;37323 B\
    12096.114;37445 B12096.89;38538 B12096.127;38667 B12096.90;39521 B12096.115;39704 B12096.91;38\
    813 B12096.151;40904 B12096.100;40999 B12096.120;41078 B12096.101;41013 B12096.130;41089 B1209\
    6.102;41365 B12096.121;41422 B12096.103;41179 B12096.135;41477 B12096.104;41647 B12096.122;417\
    52 B12096.105;41661 B12096.131;41766 B12096.106;41844 B12096.123;41884 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10091 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-286745) 33554432, degreeTerms% "10091 1;10092 -\
    1;26556 -1;27707 -1;32282 -1;32482 -1;29185 -1;29874 -1;33460 -1;33762 -1;32757 -1;35122 -1;38\
    552 -1;38680 -1;37357 -1;37470 -1;39538 -1;39734 -1;38813 -1;40904 -1;40999 -1;41078 -1;41013 \
    -1;41089 -1;41365 -1;41422 -1;41179 -1;41477 -1;41647 -1;41752 -1;41661 -1;41766 -1;41844 -1;4\
    1884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10092 B12096.75;26556 B12096.138;27707 B12096.92;32282 B12096.116;32482 B12096.93;29185 B12096\
    .128;29874 B12096.94;33460 B12096.117;33762 B12096.95;32757 B12096.134;35122 B12096.96;38552 B\
    12096.118;38680 B12096.97;37357 B12096.129;37470 B12096.98;39538 B12096.119;39734 B12096.99;38\
    813 B12096.151;40904 B12096.100;40999 B12096.120;41078 B12096.101;41013 B12096.130;41089 B1209\
    6.102;41365 B12096.121;41422 B12096.103;41179 B12096.135;41477 B12096.104;41647 B12096.122;417\
    52 B12096.105;41661 B12096.131;41766 B12096.106;41844 B12096.123;41884 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10098 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-54193) 4194304, degreeTerms% "10098 1;1010\
    4 -1;18351 -1;20321 -1;20327 -1;21236 -1;25030 -1;28850 -1;28858 -1;31599 -1;27700 -1;2986\
    5 -1;32474 -1;33751 -1;35108 -1;37447 -1;38669 -1;39708 -1;27705 -1;32480 -1;29872 -1;3375\
    9 -1;35119 -1;38676 -1;37465 -1;39728 -1;40906 -1;41082 -1;41087 -1;41423 -1;41478 -1;4175\
    3 -1;41763 -1;41885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10104 B12096.75;18351 B12096.76;20321 B12096.77;20327 B12096.78;21236 B12096.79;25030 B12096.8\
    0;28850 B12096.81;28858 B12096.82;31599 B12096.83;27700 B12096.84;29865 B12096.85;32474 B12096\
    .86;33751 B12096.87;35108 B12096.88;37447 B12096.89;38669 B12096.90;39708 B12096.91;27705 B120\
    96.92;32480 B12096.93;29872 B12096.94;33759 B12096.95;35119 B12096.96;38676 B12096.97;37465 B1\
    2096.98;39728 B12096.99;40906 B12096.100;41082 B12096.101;41087 B12096.102;41423 B12096.103;41\
    478 B12096.104;41753 B12096.105;41763 B12096.106;41885 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10098 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (55799) 16777216, degreeTerms% "10098 1;1010\
    3 -1;19558 -1;20321 -1;21139 -1;21236 -1;28375 -1;28850 -1;31481 -1;31599 -1;29147 -1;2986\
    5 -1;33450 -1;33751 -1;37325 -1;37447 -1;39525 -1;39708 -1;32280 -1;32480 -1;33457 -1;3375\
    9 -1;38548 -1;38676 -1;39532 -1;39728 -1;41003 -1;41082 -1;41366 -1;41423 -1;41648 -1;4175\
    3 -1;41845 -1;41885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10103 B12096.75;19558 B12096.108;20321 B12096.77;21139 B12096.109;21236 B12096.79;28375 B12096\
    .110;28850 B12096.81;31481 B12096.111;31599 B12096.83;29147 B12096.112;29865 B12096.85;33450 B\
    12096.113;33751 B12096.87;37325 B12096.114;37447 B12096.89;39525 B12096.115;39708 B12096.91;32\
    280 B12096.116;32480 B12096.93;33457 B12096.117;33759 B12096.95;38548 B12096.118;38676 B12096.\
    97;39532 B12096.119;39728 B12096.99;41003 B12096.120;41082 B12096.101;41366 B12096.121;41423 B\
    12096.103;41648 B12096.122;41753 B12096.105;41845 B12096.123;41885 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10098 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1670287) 67108864, degreeTerms% "10098 1;10\
    102 -1;19563 -1;20327 -1;21139 -1;21236 -1;28382 -1;28858 -1;31481 -1;31599 -1;32274 -1;32\
    474 -1;33450 -1;33751 -1;38540 -1;38669 -1;39525 -1;39708 -1;29152 -1;29872 -1;33457 -1;33\
    759 -1;37351 -1;37465 -1;39532 -1;39728 -1;41009 -1;41087 -1;41366 -1;41423 -1;41658 -1;41\
    763 -1;41845 -1;41885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10102 B12096.75;19563 B12096.124;20327 B12096.78;21139 B12096.109;21236 B12096.79;28382 B12096\
    .125;28858 B12096.82;31481 B12096.111;31599 B12096.83;32274 B12096.126;32474 B12096.86;33450 B\
    12096.113;33751 B12096.87;38540 B12096.127;38669 B12096.90;39525 B12096.115;39708 B12096.91;29\
    152 B12096.128;29872 B12096.94;33457 B12096.117;33759 B12096.95;37351 B12096.129;37465 B12096.\
    98;39532 B12096.119;39728 B12096.99;41009 B12096.130;41087 B12096.102;41366 B12096.121;41423 B\
    12096.103;41658 B12096.131;41763 B12096.106;41845 B12096.123;41885 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10098 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-92791) 8388608, degreeTerms% "10098 1;1010\
    1 -1;24247 -1;25030 -1;28375 -1;28850 -1;28382 -1;28858 -1;31481 -1;31599 -1;32734 -1;3510\
    8 -1;37325 -1;37447 -1;38540 -1;38669 -1;39525 -1;39708 -1;32727 -1;35119 -1;38548 -1;3867\
    6 -1;37351 -1;37465 -1;39532 -1;39728 -1;41161 -1;41478 -1;41648 -1;41753 -1;41658 -1;4176\
    3 -1;41845 -1;41885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10101 B12096.75;24247 B12096.153;25030 B12096.80;28375 B12096.110;28850 B12096.81;28382 B12096\
    .125;28858 B12096.82;31481 B12096.111;31599 B12096.83;32734 B12096.133;35108 B12096.88;37325 B\
    12096.114;37447 B12096.89;38540 B12096.127;38669 B12096.90;39525 B12096.115;39708 B12096.91;32\
    727 B12096.134;35119 B12096.96;38548 B12096.118;38676 B12096.97;37351 B12096.129;37465 B12096.\
    98;39532 B12096.119;39728 B12096.99;41161 B12096.150;41478 B12096.104;41648 B12096.122;41753 B\
    12096.105;41658 B12096.131;41763 B12096.106;41845 B12096.123;41885 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10098 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-819593) 67108864, degreeTerms% "10098 1;10100 -\
    1;26575 -1;27700 -1;29147 -1;29865 -1;32274 -1;32474 -1;33450 -1;33751 -1;32734 -1;35108 -1;37\
    325 -1;37447 -1;38540 -1;38669 -1;39525 -1;39708 -1;38829 -1;40906 -1;41003 -1;41082 -1;41009 \
    -1;41087 -1;41366 -1;41423 -1;41161 -1;41478 -1;41648 -1;41753 -1;41658 -1;41763 -1;41845 -1;4\
    1885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10100 B12096.75;26575 B12096.136;27700 B12096.84;29147 B12096.112;29865 B12096.85;32274 B12096\
    .126;32474 B12096.86;33450 B12096.113;33751 B12096.87;32734 B12096.133;35108 B12096.88;37325 B\
    12096.114;37447 B12096.89;38540 B12096.127;38669 B12096.90;39525 B12096.115;39708 B12096.91;38\
    829 B12096.137;40906 B12096.100;41003 B12096.120;41082 B12096.101;41009 B12096.130;41087 B1209\
    6.102;41366 B12096.121;41423 B12096.103;41161 B12096.150;41478 B12096.104;41648 B12096.122;417\
    53 B12096.105;41658 B12096.131;41763 B12096.106;41845 B12096.123;41885 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10098 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-640743) 67108864, degreeTerms% "10098 1;10\
    099 -1;26584 -1;27705 -1;32280 -1;32480 -1;29152 -1;29872 -1;33457 -1;33759 -1;32727 -1;35\
    119 -1;38548 -1;38676 -1;37351 -1;37465 -1;39532 -1;39728 -1;38829 -1;40906 -1;41003 -1;41\
    082 -1;41009 -1;41087 -1;41366 -1;41423 -1;41161 -1;41478 -1;41648 -1;41753 -1;41658 -1;41\
    763 -1;41845 -1;41885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10099 B12096.75;26584 B12096.138;27705 B12096.92;32280 B12096.116;32480 B12096.93;29152 B12096\
    .128;29872 B12096.94;33457 B12096.117;33759 B12096.95;32727 B12096.134;35119 B12096.96;38548 B\
    12096.118;38676 B12096.97;37351 B12096.129;37465 B12096.98;39532 B12096.119;39728 B12096.99;38\
    829 B12096.137;40906 B12096.100;41003 B12096.120;41082 B12096.101;41009 B12096.130;41087 B1209\
    6.102;41366 B12096.121;41423 B12096.103;41161 B12096.150;41478 B12096.104;41648 B12096.122;417\
    53 B12096.105;41658 B12096.131;41763 B12096.106;41845 B12096.123;41885 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10105 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-378317) 33554432, degreeTerms% "10105 1;10\
    111 -1;18352 -1;20322 -1;20328 -1;21237 -1;25033 -1;28851 -1;28860 -1;31600 -1;27698 -1;29\
    864 -1;32473 -1;33750 -1;35109 -1;37448 -1;38670 -1;39709 -1;27706 -1;32481 -1;29873 -1;33\
    760 -1;35124 -1;38677 -1;37466 -1;39729 -1;40905 -1;41081 -1;41088 -1;41424 -1;41479 -1;41\
    754 -1;41764 -1;41886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10111 B12096.75;18352 B12096.76;20322 B12096.77;20328 B12096.78;21237 B12096.79;25033 B12096.8\
    0;28851 B12096.81;28860 B12096.82;31600 B12096.83;27698 B12096.84;29864 B12096.85;32473 B12096\
    .86;33750 B12096.87;35109 B12096.88;37448 B12096.89;38670 B12096.90;39709 B12096.91;27706 B120\
    96.92;32481 B12096.93;29873 B12096.94;33760 B12096.95;35124 B12096.96;38677 B12096.97;37466 B1\
    2096.98;39729 B12096.99;40905 B12096.100;41081 B12096.101;41088 B12096.102;41424 B12096.103;41\
    479 B12096.104;41754 B12096.105;41764 B12096.106;41886 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10105 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-932335) 67108864, degreeTerms% "10105 1;10\
    110 -1;19559 -1;20322 -1;21141 -1;21237 -1;28376 -1;28851 -1;31483 -1;31600 -1;29145 -1;29\
    864 -1;33449 -1;33750 -1;37327 -1;37448 -1;39526 -1;39709 -1;32281 -1;32481 -1;33458 -1;33\
    760 -1;38549 -1;38677 -1;39533 -1;39729 -1;41002 -1;41081 -1;41367 -1;41424 -1;41649 -1;41\
    754 -1;41846 -1;41886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10110 B12096.75;19559 B12096.108;20322 B12096.77;21141 B12096.109;21237 B12096.79;28376 B12096\
    .110;28851 B12096.81;31483 B12096.111;31600 B12096.83;29145 B12096.112;29864 B12096.85;33449 B\
    12096.113;33750 B12096.87;37327 B12096.114;37448 B12096.89;39526 B12096.115;39709 B12096.91;32\
    281 B12096.116;32481 B12096.93;33458 B12096.117;33760 B12096.95;38549 B12096.118;38677 B12096.\
    97;39533 B12096.119;39729 B12096.99;41002 B12096.120;41081 B12096.101;41367 B12096.121;41424 B\
    12096.103;41649 B12096.122;41754 B12096.105;41846 B12096.123;41886 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10105 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-494967) 67108864, degreeTerms% "10105 1;10\
    109 -1;19571 -1;20328 -1;21141 -1;21237 -1;28384 -1;28860 -1;31483 -1;31600 -1;32272 -1;32\
    473 -1;33449 -1;33750 -1;38541 -1;38670 -1;39526 -1;39709 -1;29169 -1;29873 -1;33458 -1;33\
    760 -1;37353 -1;37466 -1;39533 -1;39729 -1;41010 -1;41088 -1;41367 -1;41424 -1;41659 -1;41\
    764 -1;41846 -1;41886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10109 B12096.75;19571 B12096.124;20328 B12096.78;21141 B12096.109;21237 B12096.79;28384 B12096\
    .125;28860 B12096.82;31483 B12096.111;31600 B12096.83;32272 B12096.126;32473 B12096.86;33449 B\
    12096.113;33750 B12096.87;38541 B12096.127;38670 B12096.90;39526 B12096.115;39709 B12096.91;29\
    169 B12096.128;29873 B12096.94;33458 B12096.117;33760 B12096.95;37353 B12096.129;37466 B12096.\
    98;39533 B12096.119;39729 B12096.99;41010 B12096.130;41088 B12096.102;41367 B12096.121;41424 B\
    12096.103;41659 B12096.131;41764 B12096.106;41846 B12096.123;41886 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10105 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1021947) 67108864, degreeTerms% "10105 1;1\
    0108 -1;24261 -1;25033 -1;28376 -1;28851 -1;28384 -1;28860 -1;31483 -1;31600 -1;32755 -1;3\
    5109 -1;37327 -1;37448 -1;38541 -1;38670 -1;39526 -1;39709 -1;32772 -1;35124 -1;38549 -1;3\
    8677 -1;37353 -1;37466 -1;39533 -1;39729 -1;41177 -1;41479 -1;41649 -1;41754 -1;41659 -1;4\
    1764 -1;41846 -1;41886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10108 B12096.75;24261 B12096.132;25033 B12096.80;28376 B12096.110;28851 B12096.81;28384 B12096\
    .125;28860 B12096.82;31483 B12096.111;31600 B12096.83;32755 B12096.133;35109 B12096.88;37327 B\
    12096.114;37448 B12096.89;38541 B12096.127;38670 B12096.90;39526 B12096.115;39709 B12096.91;32\
    772 B12096.134;35124 B12096.96;38549 B12096.118;38677 B12096.97;37353 B12096.129;37466 B12096.\
    98;39533 B12096.119;39729 B12096.99;41177 B12096.135;41479 B12096.104;41649 B12096.122;41754 B\
    12096.105;41659 B12096.131;41764 B12096.106;41846 B12096.123;41886 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10105 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-590531) 67108864, degreeTerms% "10105 1;10\
    107 -1;26554 -1;27698 -1;29145 -1;29864 -1;32272 -1;32473 -1;33449 -1;33750 -1;32755 -1;35\
    109 -1;37327 -1;37448 -1;38541 -1;38670 -1;39526 -1;39709 -1;38812 -1;40905 -1;41002 -1;41\
    081 -1;41010 -1;41088 -1;41367 -1;41424 -1;41177 -1;41479 -1;41649 -1;41754 -1;41659 -1;41\
    764 -1;41846 -1;41886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10107 B12096.75;26554 B12096.136;27698 B12096.84;29145 B12096.112;29864 B12096.85;32272 B12096\
    .126;32473 B12096.86;33449 B12096.113;33750 B12096.87;32755 B12096.133;35109 B12096.88;37327 B\
    12096.114;37448 B12096.89;38541 B12096.127;38670 B12096.90;39526 B12096.115;39709 B12096.91;38\
    812 B12096.137;40905 B12096.100;41002 B12096.120;41081 B12096.101;41010 B12096.130;41088 B1209\
    6.102;41367 B12096.121;41424 B12096.103;41177 B12096.135;41479 B12096.104;41649 B12096.122;417\
    54 B12096.105;41659 B12096.131;41764 B12096.106;41846 B12096.123;41886 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12208


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10105 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-81373) 8388608, degreeTerms% "10105 1;1010\
    6 -1;26585 -1;27706 -1;32281 -1;32481 -1;29169 -1;29873 -1;33458 -1;33760 -1;32772 -1;3512\
    4 -1;38549 -1;38677 -1;37353 -1;37466 -1;39533 -1;39729 -1;38812 -1;40905 -1;41002 -1;4108\
    1 -1;41010 -1;41088 -1;41367 -1;41424 -1;41177 -1;41479 -1;41649 -1;41754 -1;41659 -1;4176\
    4 -1;41846 -1;41886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10106 B12096.75;26585 B12096.138;27706 B12096.92;32281 B12096.116;32481 B12096.93;29169 B12096\
    .128;29873 B12096.94;33458 B12096.117;33760 B12096.95;32772 B12096.134;35124 B12096.96;38549 B\
    12096.118;38677 B12096.97;37353 B12096.129;37466 B12096.98;39533 B12096.119;39729 B12096.99;38\
    812 B12096.137;40905 B12096.100;41002 B12096.120;41081 B12096.101;41010 B12096.130;41088 B1209\
    6.102;41367 B12096.121;41424 B12096.103;41177 B12096.135;41479 B12096.104;41649 B12096.122;417\
    54 B12096.105;41659 B12096.131;41764 B12096.106;41846 B12096.123;41886 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10112 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1025643) 67108864, degreeTerms% "10112 1;10116 \
    -1;18353 -1;20331 -2;21238 -1;25017 -1;28864 -2;31602 -1;27701 -2;29877 -2;32495 -2;33786 -2;3\
    5087 -2;37449 -2;38683 -2;39735 -2;40900 -1;41090 -2;41425 -1;41461 -1;41767 -2;41887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10116 B12096.139;18353 B12096.76;20331 B12096.77;20331 B12096.78;21238 B12096.79;25017 B12096.\
    80;28864 B12096.81;28864 B12096.82;31602 B12096.83;27701 B12096.154;29877 B12096.141;32495 B12\
    096.86;33786 B12096.87;35087 B12096.88;37449 B12096.89;38683 B12096.90;39735 B12096.91;27701 B\
    12096.147;32495 B12096.93;29877 B12096.155;33786 B12096.95;35087 B12096.96;38683 B12096.97;374\
    49 B12096.142;39735 B12096.99;40900 B12096.143;41090 B12096.156;41090 B12096.144;41425 B12096.\
    103;41461 B12096.145;41767 B12096.105;41767 B12096.106;41887 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10112 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-34009) 8388608, degreeTerms% "10112 1;1011\
    5 -1;19590 -1;20331 -1;21142 -1;21238 -1;28388 -1;28864 -1;31485 -1;31602 -1;29188 -1;2987\
    7 -1;33473 -2;33786 -2;37328 -1;37449 -1;39539 -2;39735 -2;32295 -1;32495 -1;38555 -1;3868\
    3 -1;41025 -1;41090 -1;41368 -1;41425 -1;41662 -1;41767 -1;41847 -1;41887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10115 B12096.139;19590 B12096.108;20331 B12096.77;21142 B12096.109;21238 B12096.79;28388 \
      B12096.110;28864 B12096.81;31485 B12096.111;31602 B12096.83;29188 B12096.112;29877 B1209\
      6.141;33473 B12096.113;33786 B12096.87;37328 B12096.114;37449 B12096.89;39539 B12096.115\
      \x3b39735 B12096.91;32295 B12096.116;32495 B12096.93;33473 B12096.117;33786 B12096.95;38\
      555 B12096.118;38683 B12096.97;39539 B12096.119;39735 B12096.99;41025 B12096.120;41090 B\
      12096.156;41368 B12096.121;41425 B12096.103;41662 B12096.122;41767 B12096.105;41847 B120\
      96.123;41887 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10112 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-34009) 8388608, degreeTerms% "10112 1;1011\
    5 -1;19590 -1;20331 -1;21142 -1;21238 -1;28388 -1;28864 -1;31485 -1;31602 -1;32295 -1;3249\
    5 -1;33473 -2;33786 -2;38555 -1;38683 -1;39539 -2;39735 -2;29188 -1;29877 -1;37328 -1;3744\
    9 -1;41025 -1;41090 -1;41368 -1;41425 -1;41662 -1;41767 -1;41847 -1;41887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10115 B12096.139;19590 B12096.108;20331 B12096.77;21142 B12096.109;21238 B12096.79;28388 \
      B12096.110;28864 B12096.81;31485 B12096.111;31602 B12096.83;29188 B12096.112;29877 B1209\
      6.141;33473 B12096.113;33786 B12096.87;37328 B12096.114;37449 B12096.89;39539 B12096.115\
      \x3b39735 B12096.91;32295 B12096.116;32495 B12096.93;33473 B12096.117;33786 B12096.95;38\
      555 B12096.118;38683 B12096.97;39539 B12096.119;39735 B12096.99;41025 B12096.120;41090 B\
      12096.156;41368 B12096.121;41425 B12096.103;41662 B12096.122;41767 B12096.105;41847 B120\
      96.123;41887 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10112 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-589733) 33554432, degreeTerms% "10112 1;10114 -\
    1;24237 -1;25017 -1;28388 -2;28864 -2;31485 -1;31602 -1;32708 -2;35087 -2;37328 -2;37449 -2;38\
    555 -2;38683 -2;39539 -2;39735 -2;41143 -1;41461 -1;41662 -2;41767 -2;41847 -1;41887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10114 B12096.139;24237 B12096.132;25017 B12096.80;28388 B12096.110;28864 B12096.81;28388 B1209\
    6.125;28864 B12096.82;31485 B12096.111;31602 B12096.83;32708 B12096.133;35087 B12096.88;37328 \
    B12096.114;37449 B12096.89;38555 B12096.127;38683 B12096.90;39539 B12096.115;39735 B12096.91;3\
    2708 B12096.134;35087 B12096.96;38555 B12096.118;38683 B12096.97;37328 B12096.129;37449 B12096\
    .142;39539 B12096.119;39735 B12096.99;41143 B12096.135;41461 B12096.145;41662 B12096.122;4176\
    7 B12096.105;41662 B12096.131;41767 B12096.106;41847 B12096.123;41887 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10112 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (10203) 8388608, degreeTerms% "10112 1;10113 \
    -1;26576 -1;27701 -1;29188 -1;29877 -1;32295 -1;32495 -1;33473 -1;33786 -1;32708 -1;35087 \
    -1;37328 -1;37449 -1;38555 -1;38683 -1;39539 -1;39735 -1;38823 -1;40900 -1;41025 -2;41090 \
    -2;41368 -1;41425 -1;41143 -1;41461 -1;41662 -2;41767 -2;41847 -1;41887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10113 B12096.139;26576 B12096.136;27701 B12096.154;29188 B12096.112;29877 B12096.141;3229\
      5 B12096.126;32495 B12096.86;33473 B12096.113;33786 B12096.87;32708 B12096.133;35087 B12\
      096.88;37328 B12096.114;37449 B12096.89;38555 B12096.127;38683 B12096.90;39539 B12096.11\
      5;39735 B12096.91;38823 B12096.137;40900 B12096.143;41025 B12096.120;41090 B12096.156;41\
      025 B12096.130;41090 B12096.144;41368 B12096.121;41425 B12096.103;41143 B12096.135;4146\
      1 B12096.145;41662 B12096.122;41767 B12096.105;41662 B12096.131;41767 B12096.106;41847 B\
      12096.123;41887 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10112 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (10203) 8388608, degreeTerms% "10112 1;10113 \
    -1;26576 -1;27701 -1;32295 -1;32495 -1;29188 -1;29877 -1;33473 -1;33786 -1;32708 -1;35087 \
    -1;38555 -1;38683 -1;37328 -1;37449 -1;39539 -1;39735 -1;38823 -1;40900 -1;41025 -2;41090 \
    -2;41368 -1;41425 -1;41143 -1;41461 -1;41662 -2;41767 -2;41847 -1;41887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10113 B12096.139;26576 B12096.136;27701 B12096.154;29188 B12096.112;29877 B12096.141;3229\
      5 B12096.126;32495 B12096.86;33473 B12096.113;33786 B12096.87;32708 B12096.133;35087 B12\
      096.88;37328 B12096.114;37449 B12096.89;38555 B12096.127;38683 B12096.90;39539 B12096.11\
      5;39735 B12096.91;38823 B12096.137;40900 B12096.143;41025 B12096.120;41090 B12096.156;41\
      025 B12096.130;41090 B12096.144;41368 B12096.121;41425 B12096.103;41143 B12096.135;4146\
      1 B12096.145;41662 B12096.122;41767 B12096.105;41662 B12096.131;41767 B12096.106;41847 B\
      12096.123;41887 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10117 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1019579) 67108864, degreeTerms% "10117 1;10\
    123 -1;18354 -1;20332 -1;20333 -1;21240 -1;25019 -1;28866 -1;28867 -1;31604 -1;27692 -1;29\
    868 -1;32487 -1;33777 -1;35088 -1;37450 -1;38684 -1;39736 -1;27703 -1;32496 -1;29879 -1;33\
    787 -1;35090 -1;38685 -1;37453 -1;39737 -1;40901 -1;41091 -1;41092 -1;41426 -1;41462 -1;41\
    768 -1;41769 -1;41888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10123 B12096.75;18354 B12096.76;20332 B12096.77;20333 B12096.78;21240 B12096.79;25019 B12096.8\
    0;28866 B12096.81;28867 B12096.82;31604 B12096.83;27692 B12096.154;29868 B12096.141;32487 B120\
    96.86;33777 B12096.87;35088 B12096.88;37450 B12096.89;38684 B12096.90;39736 B12096.91;27703 B1\
    2096.147;32496 B12096.93;29879 B12096.155;33787 B12096.95;35090 B12096.96;38685 B12096.97;3745\
    3 B12096.142;39737 B12096.99;40901 B12096.157;41091 B12096.101;41092 B12096.144;41426 B12096.1\
    03;41462 B12096.145;41768 B12096.105;41769 B12096.106;41888 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10117 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-22087) 2097152, degreeTerms% "10117 1;1012\
    2 -1;19591 -1;20332 -1;21143 -1;21240 -1;28389 -1;28866 -1;31486 -1;31604 -1;29177 -1;2986\
    8 -1;33464 -1;33777 -1;37329 -1;37450 -1;39540 -1;39736 -1;32296 -1;32496 -1;33474 -1;3378\
    7 -1;38557 -1;38685 -1;39541 -1;39737 -1;41016 -1;41091 -1;41369 -1;41426 -1;41663 -1;4176\
    8 -1;41848 -1;41888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10122 B12096.75;19591 B12096.108;20332 B12096.77;21143 B12096.109;21240 B12096.79;28389 B12096\
    .110;28866 B12096.81;31486 B12096.111;31604 B12096.83;29177 B12096.112;29868 B12096.141;33464 \
    B12096.113;33777 B12096.87;37329 B12096.114;37450 B12096.89;39540 B12096.115;39736 B12096.91;3\
    2296 B12096.116;32496 B12096.93;33474 B12096.117;33787 B12096.95;38557 B12096.118;38685 B12096\
    .97;39541 B12096.119;39737 B12096.99;41016 B12096.120;41091 B12096.101;41369 B12096.121;41426 \
    B12096.103;41663 B12096.122;41768 B12096.105;41848 B12096.123;41888 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10117 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-946119) 67108864, degreeTerms% "10117 1;10121 -\
    1;19592 -1;20333 -1;21143 -1;21240 -1;28390 -1;28867 -1;31486 -1;31604 -1;32287 -1;32487 -1;33\
    464 -1;33777 -1;38556 -1;38684 -1;39540 -1;39736 -1;29189 -1;29879 -1;33474 -1;33787 -1;37331 \
    -1;37453 -1;39541 -1;39737 -1;41026 -1;41092 -1;41369 -1;41426 -1;41664 -1;41769 -1;41848 -1;4\
    1888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10121 B12096.75;19592 B12096.124;20333 B12096.78;21143 B12096.109;21240 B12096.79;28390 B12096\
    .125;28867 B12096.82;31486 B12096.111;31604 B12096.83;32287 B12096.126;32487 B12096.86;33464 B\
    12096.113;33777 B12096.87;38556 B12096.127;38684 B12096.90;39540 B12096.115;39736 B12096.91;29\
    189 B12096.128;29879 B12096.155;33474 B12096.117;33787 B12096.95;37331 B12096.129;37453 B12096\
    .142;39541 B12096.119;39737 B12096.99;41026 B12096.130;41092 B12096.144;41369 B12096.121;4142\
    6 B12096.103;41664 B12096.131;41769 B12096.106;41848 B12096.123;41888 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10117 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-379833) 33554432, degreeTerms% "10117 1;10\
    120 -1;24241 -1;25019 -1;28389 -1;28866 -1;28390 -1;28867 -1;31486 -1;31604 -1;32712 -1;35\
    088 -1;37329 -1;37450 -1;38556 -1;38684 -1;39540 -1;39736 -1;32716 -1;35090 -1;38557 -1;38\
    685 -1;37331 -1;37453 -1;39541 -1;39737 -1;41146 -1;41462 -1;41663 -1;41768 -1;41664 -1;41\
    769 -1;41848 -1;41888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10120 B12096.75;24241 B12096.132;25019 B12096.80;28389 B12096.110;28866 B12096.81;28390 B12096\
    .125;28867 B12096.82;31486 B12096.111;31604 B12096.83;32712 B12096.133;35088 B12096.88;37329 B\
    12096.114;37450 B12096.89;38556 B12096.127;38684 B12096.90;39540 B12096.115;39736 B12096.91;32\
    716 B12096.134;35090 B12096.96;38557 B12096.118;38685 B12096.97;37331 B12096.129;37453 B12096.\
    142;39541 B12096.119;39737 B12096.99;41146 B12096.135;41462 B12096.145;41663 B12096.122;41768 \
    B12096.105;41664 B12096.131;41769 B12096.106;41848 B12096.123;41888 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10117 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-854509) 67108864, degreeTerms% "10117 1;10\
    119 -1;26546 -1;27692 -1;29177 -1;29868 -1;32287 -1;32487 -1;33464 -1;33777 -1;32712 -1;35\
    088 -1;37329 -1;37450 -1;38556 -1;38684 -1;39540 -1;39736 -1;38802 -1;40901 -1;41016 -1;41\
    091 -1;41026 -1;41092 -1;41369 -1;41426 -1;41146 -1;41462 -1;41663 -1;41768 -1;41664 -1;41\
    769 -1;41848 -1;41888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10119 B12096.75;26546 B12096.136;27692 B12096.154;29177 B12096.112;29868 B12096.141;3228\
      7 B12096.126;32487 B12096.86;33464 B12096.113;33777 B12096.87;32712 B12096.133;35088 B12\
      096.88;37329 B12096.114;37450 B12096.89;38556 B12096.127;38684 B12096.90;39540 B12096.11\
      5;39736 B12096.91;38802 B12096.137;40901 B12096.157;41016 B12096.120;41091 B12096.101;41\
      026 B12096.130;41092 B12096.144;41369 B12096.121;41426 B12096.103;41146 B12096.135;4146\
      2 B12096.145;41663 B12096.122;41768 B12096.105;41664 B12096.131;41769 B12096.106;41848 B\
      12096.123;41888 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10117 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1382779) 67108864, degreeTerms% "10117 1;1\
    0118 -1;26578 -1;27703 -1;32296 -1;32496 -1;29189 -1;29879 -1;33474 -1;33787 -1;32716 -1;3\
    5090 -1;38557 -1;38685 -1;37331 -1;37453 -1;39541 -1;39737 -1;38802 -1;40901 -1;41016 -1;4\
    1091 -1;41026 -1;41092 -1;41369 -1;41426 -1;41146 -1;41462 -1;41663 -1;41768 -1;41664 -1;4\
    1769 -1;41848 -1;41888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10118 B12096.75;26578 B12096.138;27703 B12096.147;32296 B12096.116;32496 B12096.93;29189 \
      B12096.128;29879 B12096.155;33474 B12096.117;33787 B12096.95;32716 B12096.134;35090 B120\
      96.96;38557 B12096.118;38685 B12096.97;37331 B12096.129;37453 B12096.142;39541 B12096.11\
      9;39737 B12096.99;38802 B12096.137;40901 B12096.157;41016 B12096.120;41091 B12096.101;41\
      026 B12096.130;41092 B12096.144;41369 B12096.121;41426 B12096.103;41146 B12096.135;4146\
      2 B12096.145;41663 B12096.122;41768 B12096.105;41664 B12096.131;41769 B12096.106;41848 B\
      12096.123;41888 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10124 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (32093) 16777216, degreeTerms% "10124 1;1013\
    0 -1;18356 -1;20334 -1;20336 -1;21241 -1;25021 -1;28868 -1;28871 -1;31605 -1;27707 -1;2988\
    0 -1;32497 -1;33789 -1;35092 -1;37454 -1;38686 -1;39739 -1;27709 -1;32500 -1;29885 -1;3379\
    3 -1;35093 -1;38689 -1;37458 -1;39744 -1;40904 -1;41096 -1;41098 -1;41429 -1;41466 -1;4177\
    4 -1;41776 -1;41891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10130 B12096.75;18356 B12096.76;20334 B12096.77;20336 B12096.78;21241 B12096.79;25021 B12096.8\
    0;28868 B12096.81;28871 B12096.82;31605 B12096.83;27707 B12096.154;29880 B12096.141;32497 B120\
    96.86;33789 B12096.87;35092 B12096.88;37454 B12096.89;38686 B12096.90;39739 B12096.91;27709 B1\
    2096.147;32500 B12096.93;29885 B12096.155;33793 B12096.95;35093 B12096.96;38689 B12096.97;3745\
    8 B12096.142;39744 B12096.99;40904 B12096.143;41096 B12096.156;41098 B12096.144;41429 B12096.1\
    03;41466 B12096.145;41774 B12096.105;41776 B12096.106;41891 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10124 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (85791) 16777216, degreeTerms% "10124 1;1012\
    9 -1;19564 -1;20334 -1;21144 -1;21241 -1;28391 -1;28868 -1;31487 -1;31605 -1;29153 -1;2988\
    0 -1;33476 -1;33789 -1;37332 -1;37454 -1;39543 -1;39739 -1;32301 -1;32500 -1;33480 -1;3379\
    3 -1;38561 -1;38689 -1;39548 -1;39744 -1;41028 -1;41096 -1;41372 -1;41429 -1;41669 -1;4177\
    4 -1;41851 -1;41891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10129 B12096.75;19564 B12096.108;20334 B12096.77;21144 B12096.109;21241 B12096.79;28391 B12096\
    .110;28868 B12096.81;31487 B12096.111;31605 B12096.83;29153 B12096.112;29880 B12096.141;33476 \
    B12096.113;33789 B12096.87;37332 B12096.114;37454 B12096.89;39543 B12096.115;39739 B12096.91;3\
    2301 B12096.116;32500 B12096.93;33480 B12096.117;33793 B12096.95;38561 B12096.118;38689 B12096\
    .97;39548 B12096.119;39744 B12096.99;41028 B12096.120;41096 B12096.156;41372 B12096.121;41429 \
    B12096.103;41669 B12096.122;41774 B12096.105;41851 B12096.123;41891 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10124 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (16367) 8388608, degreeTerms% "10124 1;1012\
    8 -1;19593 -1;20336 -1;21144 -1;21241 -1;28394 -1;28871 -1;31487 -1;31605 -1;32297 -1;3249\
    7 -1;33476 -1;33789 -1;38558 -1;38686 -1;39543 -1;39739 -1;29192 -1;29885 -1;33480 -1;3379\
    3 -1;37336 -1;37458 -1;39548 -1;39744 -1;41033 -1;41098 -1;41372 -1;41429 -1;41671 -1;4177\
    6 -1;41851 -1;41891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10128 B12096.75;19593 B12096.124;20336 B12096.78;21144 B12096.109;21241 B12096.79;28394 B12096\
    .125;28871 B12096.82;31487 B12096.111;31605 B12096.83;32297 B12096.126;32497 B12096.86;33476 B\
    12096.113;33789 B12096.87;38558 B12096.127;38686 B12096.90;39543 B12096.115;39739 B12096.91;29\
    192 B12096.128;29885 B12096.155;33480 B12096.117;33793 B12096.95;37336 B12096.129;37458 B12096\
    .142;39548 B12096.119;39744 B12096.99;41033 B12096.130;41098 B12096.144;41372 B12096.121;4142\
    9 B12096.103;41671 B12096.131;41776 B12096.106;41851 B12096.123;41891 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12208
end
end

/- ENReplay.Batches.Degree.B0191 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12224


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10124 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (180577) 33554432, degreeTerms% "10124 1;1012\
    7 -1;24238 -1;25021 -1;28391 -1;28868 -1;28394 -1;28871 -1;31487 -1;31605 -1;32709 -1;3509\
    2 -1;37332 -1;37454 -1;38558 -1;38686 -1;39543 -1;39739 -1;32710 -1;35093 -1;38561 -1;3868\
    9 -1;37336 -1;37458 -1;39548 -1;39744 -1;41145 -1;41466 -1;41669 -1;41774 -1;41671 -1;4177\
    6 -1;41851 -1;41891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10127 B12096.75;24238 B12096.132;25021 B12096.80;28391 B12096.110;28868 B12096.81;28394 B12096\
    .125;28871 B12096.82;31487 B12096.111;31605 B12096.83;32709 B12096.133;35092 B12096.88;37332 B\
    12096.114;37454 B12096.89;38558 B12096.127;38686 B12096.90;39543 B12096.115;39739 B12096.91;32\
    710 B12096.134;35093 B12096.96;38561 B12096.118;38689 B12096.97;37336 B12096.129;37458 B12096.\
    142;39548 B12096.119;39744 B12096.99;41145 B12096.135;41466 B12096.145;41669 B12096.122;41774 \
    B12096.105;41671 B12096.131;41776 B12096.106;41851 B12096.123;41891 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10124 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-69127) 8388608, degreeTerms% "10124 1;1012\
    6 -1;26579 -1;27707 -1;29153 -1;29880 -1;32297 -1;32497 -1;33476 -1;33789 -1;32709 -1;3509\
    2 -1;37332 -1;37454 -1;38558 -1;38686 -1;39543 -1;39739 -1;38825 -1;40904 -1;41028 -1;4109\
    6 -1;41033 -1;41098 -1;41372 -1;41429 -1;41145 -1;41466 -1;41669 -1;41774 -1;41671 -1;4177\
    6 -1;41851 -1;41891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10126 B12096.75;26579 B12096.136;27707 B12096.154;29153 B12096.112;29880 B12096.141;3229\
      7 B12096.126;32497 B12096.86;33476 B12096.113;33789 B12096.87;32709 B12096.133;35092 B12\
      096.88;37332 B12096.114;37454 B12096.89;38558 B12096.127;38686 B12096.90;39543 B12096.11\
      5;39739 B12096.91;38825 B12096.137;40904 B12096.143;41028 B12096.120;41096 B12096.156;41\
      033 B12096.130;41098 B12096.144;41372 B12096.121;41429 B12096.103;41145 B12096.135;4146\
      6 B12096.145;41669 B12096.122;41774 B12096.105;41671 B12096.131;41776 B12096.106;41851 B\
      12096.123;41891 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10124 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1749) 524288, degreeTerms% "10124 1;10125 -1;26\
    581 -1;27709 -1;32301 -1;32500 -1;29192 -1;29885 -1;33480 -1;33793 -1;32710 -1;35093 -1;38561 \
    -1;38689 -1;37336 -1;37458 -1;39548 -1;39744 -1;38825 -1;40904 -1;41028 -1;41096 -1;41033 -1;4\
    1098 -1;41372 -1;41429 -1;41145 -1;41466 -1;41669 -1;41774 -1;41671 -1;41776 -1;41851 -1;4189\
    1 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10125 B12096.75;26581 B12096.138;27709 B12096.147;32301 B12096.116;32500 B12096.93;29192 \
      B12096.128;29885 B12096.155;33480 B12096.117;33793 B12096.95;32710 B12096.134;35093 B120\
      96.96;38561 B12096.118;38689 B12096.97;37336 B12096.129;37458 B12096.142;39548 B12096.11\
      9;39744 B12096.99;38825 B12096.137;40904 B12096.143;41028 B12096.120;41096 B12096.156;41\
      033 B12096.130;41098 B12096.144;41372 B12096.121;41429 B12096.103;41145 B12096.135;4146\
      6 B12096.145;41669 B12096.122;41774 B12096.105;41671 B12096.131;41776 B12096.106;41851 B\
      12096.123;41891 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10131 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-160289) 8388608, degreeTerms% "10131 1;1013\
    7 -1;18357 -1;20335 -1;20337 -1;21243 -1;25023 -1;28870 -1;28872 -1;31607 -1;27708 -1;2988\
    2 -1;32498 -1;33790 -1;35095 -1;37456 -1;38687 -1;39740 -1;27705 -1;32499 -1;29883 -1;3379\
    2 -1;35094 -1;38690 -1;37460 -1;39745 -1;40906 -1;41097 -1;41099 -1;41430 -1;41468 -1;4177\
    5 -1;41777 -1;41892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10137 B12096.75;18357 B12096.76;20335 B12096.77;20337 B12096.78;21243 B12096.79;25023 B12096.8\
    0;28870 B12096.81;28872 B12096.82;31607 B12096.83;27708 B12096.154;29882 B12096.141;32498 B120\
    96.86;33790 B12096.87;35095 B12096.88;37456 B12096.89;38687 B12096.90;39740 B12096.91;27705 B1\
    2096.147;32499 B12096.93;29883 B12096.155;33792 B12096.95;35094 B12096.96;38690 B12096.97;3746\
    0 B12096.142;39745 B12096.99;40906 B12096.158;41097 B12096.156;41099 B12096.144;41430 B12096.1\
    03;41468 B12096.149;41775 B12096.105;41777 B12096.106;41892 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10131 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-140267) 8388608, degreeTerms% "10131 1;1013\
    6 -1;19572 -1;20335 -1;21146 -1;21243 -1;28393 -1;28870 -1;31489 -1;31607 -1;29170 -1;2988\
    2 -1;33477 -1;33790 -1;37334 -1;37456 -1;39544 -1;39740 -1;32299 -1;32499 -1;33479 -1;3379\
    2 -1;38562 -1;38690 -1;39549 -1;39745 -1;41029 -1;41097 -1;41373 -1;41430 -1;41670 -1;4177\
    5 -1;41852 -1;41892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10136 B12096.75;19572 B12096.108;20335 B12096.77;21146 B12096.109;21243 B12096.79;28393 B12096\
    .110;28870 B12096.81;31489 B12096.111;31607 B12096.83;29170 B12096.112;29882 B12096.141;33477 \
    B12096.113;33790 B12096.87;37334 B12096.114;37456 B12096.89;39544 B12096.115;39740 B12096.91;3\
    2299 B12096.116;32499 B12096.93;33479 B12096.117;33792 B12096.95;38562 B12096.118;38690 B12096\
    .97;39549 B12096.119;39745 B12096.99;41029 B12096.120;41097 B12096.156;41373 B12096.121;41430 \
    B12096.103;41670 B12096.122;41775 B12096.105;41852 B12096.123;41892 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10131 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-125) 8192, degreeTerms% "10131 1;10135 -1;1\
    9594 -1;20337 -1;21146 -1;21243 -1;28395 -1;28872 -1;31489 -1;31607 -1;32298 -1;32498 -1;3\
    3477 -1;33790 -1;38559 -1;38687 -1;39544 -1;39740 -1;29190 -1;29883 -1;33479 -1;33792 -1;3\
    7338 -1;37460 -1;39549 -1;39745 -1;41032 -1;41099 -1;41373 -1;41430 -1;41672 -1;41777 -1;4\
    1852 -1;41892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10135 B12096.75;19594 B12096.124;20337 B12096.78;21146 B12096.109;21243 B12096.79;28395 B12096\
    .125;28872 B12096.82;31489 B12096.111;31607 B12096.83;32298 B12096.126;32498 B12096.86;33477 B\
    12096.113;33790 B12096.87;38559 B12096.127;38687 B12096.90;39544 B12096.115;39740 B12096.91;29\
    190 B12096.128;29883 B12096.155;33479 B12096.117;33792 B12096.95;37338 B12096.129;37460 B12096\
    .142;39549 B12096.119;39745 B12096.99;41032 B12096.130;41099 B12096.144;41373 B12096.121;4143\
    0 B12096.103;41672 B12096.131;41777 B12096.106;41852 B12096.123;41892 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10131 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-177495) 33554432, degreeTerms% "10131 1;10134 -\
    1;24242 -1;25023 -1;28393 -1;28870 -1;28395 -1;28872 -1;31489 -1;31607 -1;32718 -1;35095 -1;37\
    334 -1;37456 -1;38559 -1;38687 -1;39544 -1;39740 -1;32713 -1;35094 -1;38562 -1;38690 -1;37338 \
    -1;37460 -1;39549 -1;39745 -1;41149 -1;41468 -1;41670 -1;41775 -1;41672 -1;41777 -1;41852 -1;4\
    1892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10134 B12096.75;24242 B12096.132;25023 B12096.80;28393 B12096.110;28870 B12096.81;28395 B12096\
    .125;28872 B12096.82;31489 B12096.111;31607 B12096.83;32718 B12096.133;35095 B12096.88;37334 B\
    12096.114;37456 B12096.89;38559 B12096.127;38687 B12096.90;39544 B12096.115;39740 B12096.91;32\
    713 B12096.134;35094 B12096.96;38562 B12096.118;38690 B12096.97;37338 B12096.129;37460 B12096.\
    142;39549 B12096.119;39745 B12096.99;41149 B12096.150;41468 B12096.149;41670 B12096.122;41775 \
    B12096.105;41672 B12096.131;41777 B12096.106;41852 B12096.123;41892 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10131 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-159123) 33554432, degreeTerms% "10131 1;10133 -\
    1;26580 -1;27708 -1;29170 -1;29882 -1;32298 -1;32498 -1;33477 -1;33790 -1;32718 -1;35095 -1;37\
    334 -1;37456 -1;38559 -1;38687 -1;39544 -1;39740 -1;38811 -1;40906 -1;41029 -1;41097 -1;41032 \
    -1;41099 -1;41373 -1;41430 -1;41149 -1;41468 -1;41670 -1;41775 -1;41672 -1;41777 -1;41852 -1;4\
    1892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10133 B12096.75;26580 B12096.136;27708 B12096.154;29170 B12096.112;29882 B12096.141;3229\
      8 B12096.126;32498 B12096.86;33477 B12096.113;33790 B12096.87;32718 B12096.133;35095 B12\
      096.88;37334 B12096.114;37456 B12096.89;38559 B12096.127;38687 B12096.90;39544 B12096.11\
      5;39740 B12096.91;38811 B12096.151;40906 B12096.158;41029 B12096.120;41097 B12096.156;41\
      032 B12096.130;41099 B12096.144;41373 B12096.121;41430 B12096.103;41149 B12096.150;4146\
      8 B12096.149;41670 B12096.122;41775 B12096.105;41672 B12096.131;41777 B12096.106;41852 B\
      12096.123;41892 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10131 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-540607) 33554432, degreeTerms% "10131 1;10132 -\
    1;26555 -1;27705 -1;32299 -1;32499 -1;29190 -1;29883 -1;33479 -1;33792 -1;32713 -1;35094 -1;38\
    562 -1;38690 -1;37338 -1;37460 -1;39549 -1;39745 -1;38811 -1;40906 -1;41029 -1;41097 -1;41032 \
    -1;41099 -1;41373 -1;41430 -1;41149 -1;41468 -1;41670 -1;41775 -1;41672 -1;41777 -1;41852 -1;4\
    1892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10132 B12096.75;26555 B12096.138;27705 B12096.147;32299 B12096.116;32499 B12096.93;29190 \
      B12096.128;29883 B12096.155;33479 B12096.117;33792 B12096.95;32713 B12096.134;35094 B120\
      96.96;38562 B12096.118;38690 B12096.97;37338 B12096.129;37460 B12096.142;39549 B12096.11\
      9;39745 B12096.99;38811 B12096.151;40906 B12096.158;41029 B12096.120;41097 B12096.156;41\
      032 B12096.130;41099 B12096.144;41373 B12096.121;41430 B12096.103;41149 B12096.150;4146\
      8 B12096.149;41670 B12096.122;41775 B12096.105;41672 B12096.131;41777 B12096.106;41852 B\
      12096.123;41892 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10138 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1417259) 67108864, degreeTerms% "10138 1;10\
    144 -1;18358 -1;20338 -1;20344 -1;21244 -1;25034 -1;28883 -1;28891 -1;31609 -1;27690 -1;29\
    866 -1;32485 -1;33776 -1;35096 -1;37461 -1;38691 -1;39746 -1;27710 -1;32502 -1;29886 -1;33\
    795 -1;35111 -1;38698 -1;37471 -1;39756 -1;40900 -1;41090 -1;41100 -1;41431 -1;41469 -1;41\
    778 -1;41788 -1;41893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10144 B12096.75;18358 B12096.76;20338 B12096.77;20344 B12096.78;21244 B12096.79;25034 B12096.8\
    0;28883 B12096.81;28891 B12096.82;31609 B12096.83;27690 B12096.154;29866 B12096.141;32485 B120\
    96.86;33776 B12096.87;35096 B12096.88;37461 B12096.89;38691 B12096.90;39746 B12096.91;27710 B1\
    2096.147;32502 B12096.93;29886 B12096.94;33795 B12096.95;35111 B12096.96;38698 B12096.97;3747\
    1 B12096.142;39756 B12096.99;40900 B12096.146;41090 B12096.101;41100 B12096.102;41431 B12096.1\
    03;41469 B12096.145;41778 B12096.105;41788 B12096.106;41893 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10138 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1285683) 67108864, degreeTerms% "10138 1;1\
    0143 -1;19595 -1;20338 -1;21147 -1;21244 -1;28397 -1;28883 -1;31491 -1;31609 -1;29175 -1;2\
    9866 -1;33463 -1;33776 -1;37339 -1;37461 -1;39550 -1;39746 -1;32303 -1;32502 -1;33482 -1;3\
    3795 -1;38574 -1;38698 -1;39560 -1;39756 -1;41015 -1;41090 -1;41374 -1;41431 -1;41673 -1;4\
    1778 -1;41853 -1;41893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10143 B12096.75;19595 B12096.108;20338 B12096.77;21147 B12096.109;21244 B12096.79;28397 B12096\
    .110;28883 B12096.81;31491 B12096.111;31609 B12096.83;29175 B12096.112;29866 B12096.141;33463 \
    B12096.113;33776 B12096.87;37339 B12096.114;37461 B12096.89;39550 B12096.115;39746 B12096.91;3\
    2303 B12096.116;32502 B12096.93;33482 B12096.117;33795 B12096.95;38574 B12096.118;38698 B12096\
    .97;39560 B12096.119;39756 B12096.99;41015 B12096.120;41090 B12096.101;41374 B12096.121;41431 \
    B12096.103;41673 B12096.122;41778 B12096.105;41853 B12096.123;41893 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10138 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-586487) 33554432, degreeTerms% "10138 1;10\
    142 -1;19599 -1;20344 -1;21147 -1;21244 -1;28405 -1;28891 -1;31491 -1;31609 -1;32286 -1;32\
    485 -1;33463 -1;33776 -1;38565 -1;38691 -1;39550 -1;39746 -1;29193 -1;29886 -1;33482 -1;33\
    795 -1;37358 -1;37471 -1;39560 -1;39756 -1;41034 -1;41100 -1;41374 -1;41431 -1;41683 -1;41\
    788 -1;41853 -1;41893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10142 B12096.75;19599 B12096.124;20344 B12096.78;21147 B12096.109;21244 B12096.79;28405 B12096\
    .125;28891 B12096.82;31491 B12096.111;31609 B12096.83;32286 B12096.126;32485 B12096.86;33463 B\
    12096.113;33776 B12096.87;38565 B12096.127;38691 B12096.90;39550 B12096.115;39746 B12096.91;29\
    193 B12096.128;29886 B12096.94;33482 B12096.117;33795 B12096.95;37358 B12096.129;37471 B12096.\
    142;39560 B12096.119;39756 B12096.99;41034 B12096.130;41100 B12096.102;41374 B12096.121;41431 \
    B12096.103;41683 B12096.131;41788 B12096.106;41853 B12096.123;41893 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10138 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1091059) 67108864, degreeTerms% "10138 1;1\
    0141 -1;24262 -1;25034 -1;28397 -1;28883 -1;28405 -1;28891 -1;31491 -1;31609 -1;32746 -1;3\
    5096 -1;37339 -1;37461 -1;38565 -1;38691 -1;39550 -1;39746 -1;32768 -1;35111 -1;38574 -1;3\
    8698 -1;37358 -1;37471 -1;39560 -1;39756 -1;41166 -1;41469 -1;41673 -1;41778 -1;41683 -1;4\
    1788 -1;41853 -1;41893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10141 B12096.75;24262 B12096.132;25034 B12096.80;28397 B12096.110;28883 B12096.81;28405 B12096\
    .125;28891 B12096.82;31491 B12096.111;31609 B12096.83;32746 B12096.133;35096 B12096.88;37339 B\
    12096.114;37461 B12096.89;38565 B12096.127;38691 B12096.90;39550 B12096.115;39746 B12096.91;32\
    768 B12096.134;35111 B12096.96;38574 B12096.118;38698 B12096.97;37358 B12096.129;37471 B12096.\
    142;39560 B12096.119;39756 B12096.99;41166 B12096.135;41469 B12096.145;41673 B12096.122;41778 \
    B12096.105;41683 B12096.131;41788 B12096.106;41853 B12096.123;41893 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10138 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-492053) 33554432, degreeTerms% "10138 1;10\
    140 -1;26542 -1;27690 -1;29175 -1;29866 -1;32286 -1;32485 -1;33463 -1;33776 -1;32746 -1;35\
    096 -1;37339 -1;37461 -1;38565 -1;38691 -1;39550 -1;39746 -1;38796 -1;40900 -1;41015 -1;41\
    090 -1;41034 -1;41100 -1;41374 -1;41431 -1;41166 -1;41469 -1;41673 -1;41778 -1;41683 -1;41\
    788 -1;41853 -1;41893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10140 B12096.75;26542 B12096.136;27690 B12096.154;29175 B12096.112;29866 B12096.141;3228\
      6 B12096.126;32485 B12096.86;33463 B12096.113;33776 B12096.87;32746 B12096.133;35096 B12\
      096.88;37339 B12096.114;37461 B12096.89;38565 B12096.127;38691 B12096.90;39550 B12096.11\
      5;39746 B12096.91;38796 B12096.137;40900 B12096.146;41015 B12096.120;41090 B12096.101;41\
      034 B12096.130;41100 B12096.102;41374 B12096.121;41431 B12096.103;41166 B12096.135;4146\
      9 B12096.145;41673 B12096.122;41778 B12096.105;41683 B12096.131;41788 B12096.106;41853 B\
      12096.123;41893 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10138 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-603133) 67108864, degreeTerms% "10138 1;10\
    139 -1;26587 -1;27710 -1;32303 -1;32502 -1;29193 -1;29886 -1;33482 -1;33795 -1;32768 -1;35\
    111 -1;38574 -1;38698 -1;37358 -1;37471 -1;39560 -1;39756 -1;38796 -1;40900 -1;41015 -1;41\
    090 -1;41034 -1;41100 -1;41374 -1;41431 -1;41166 -1;41469 -1;41673 -1;41778 -1;41683 -1;41\
    788 -1;41853 -1;41893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10139 B12096.75;26587 B12096.138;27710 B12096.147;32303 B12096.116;32502 B12096.93;29193 B1209\
    6.128;29886 B12096.94;33482 B12096.117;33795 B12096.95;32768 B12096.134;35111 B12096.96;38574 \
    B12096.118;38698 B12096.97;37358 B12096.129;37471 B12096.142;39560 B12096.119;39756 B12096.99;\
    38796 B12096.137;40900 B12096.146;41015 B12096.120;41090 B12096.101;41034 B12096.130;41100 B12\
    096.102;41374 B12096.121;41431 B12096.103;41166 B12096.135;41469 B12096.145;41673 B12096.122;4\
    1778 B12096.105;41683 B12096.131;41788 B12096.106;41853 B12096.123;41893 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10145 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1303767) 67108864, degreeTerms% "10145 1;1\
    0149 -1;18359 -1;20339 -2;21245 -1;25035 -1;28884 -2;31610 -1;27694 -2;29870 -2;32488 -2;3\
    3778 -2;35098 -2;37463 -2;38692 -2;39747 -2;40901 -1;41092 -2;41432 -1;41470 -1;41779 -2;4\
    1894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10149 B12096.139;18359 B12096.76;20339 B12096.77;20339 B12096.78;21245 B12096.79;25035 B12096.\
    80;28884 B12096.81;28884 B12096.82;31610 B12096.83;27694 B12096.154;29870 B12096.141;32488 B12\
    096.86;33778 B12096.87;35098 B12096.88;37463 B12096.89;38692 B12096.90;39747 B12096.91;27694 B\
    12096.147;32488 B12096.93;29870 B12096.155;33778 B12096.95;35098 B12096.96;38692 B12096.97;374\
    63 B12096.142;39747 B12096.99;40901 B12096.146;41092 B12096.101;41092 B12096.102;41432 B12096.\
    103;41470 B12096.145;41779 B12096.105;41779 B12096.106;41894 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12240


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10145 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1169547) 67108864, degreeTerms% "10145 1;10148 \
    -1;19596 -1;20339 -1;21148 -1;21245 -1;28398 -1;28884 -1;31492 -1;31610 -1;29178 -1;29870 -1;3\
    3465 -2;33778 -2;37341 -1;37463 -1;39551 -2;39747 -2;32288 -1;32488 -1;38566 -1;38692 -1;4101\
    7 -1;41092 -1;41375 -1;41432 -1;41674 -1;41779 -1;41854 -1;41894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10148 B12096.139;19596 B12096.108;20339 B12096.77;21148 B12096.109;21245 B12096.79;28398 \
      B12096.110;28884 B12096.81;31492 B12096.111;31610 B12096.83;29178 B12096.112;29870 B1209\
      6.141;33465 B12096.113;33778 B12096.87;37341 B12096.114;37463 B12096.89;39551 B12096.115\
      \x3b39747 B12096.91;32288 B12096.116;32488 B12096.93;33465 B12096.117;33778 B12096.95;38\
      566 B12096.118;38692 B12096.97;39551 B12096.119;39747 B12096.99;41017 B12096.120;41092 B\
      12096.101;41375 B12096.121;41432 B12096.103;41674 B12096.122;41779 B12096.105;41854 B120\
      96.123;41894 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10145 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1169547) 67108864, degreeTerms% "10145 1;10148 \
    -1;19596 -1;20339 -1;21148 -1;21245 -1;28398 -1;28884 -1;31492 -1;31610 -1;32288 -1;32488 -1;3\
    3465 -2;33778 -2;38566 -1;38692 -1;39551 -2;39747 -2;29178 -1;29870 -1;37341 -1;37463 -1;4101\
    7 -1;41092 -1;41375 -1;41432 -1;41674 -1;41779 -1;41854 -1;41894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10148 B12096.139;19596 B12096.108;20339 B12096.77;21148 B12096.109;21245 B12096.79;28398 \
      B12096.110;28884 B12096.81;31492 B12096.111;31610 B12096.83;29178 B12096.112;29870 B1209\
      6.141;33465 B12096.113;33778 B12096.87;37341 B12096.114;37463 B12096.89;39551 B12096.115\
      \x3b39747 B12096.91;32288 B12096.116;32488 B12096.93;33465 B12096.117;33778 B12096.95;38\
      566 B12096.118;38692 B12096.97;39551 B12096.119;39747 B12096.99;41017 B12096.120;41092 B\
      12096.101;41375 B12096.121;41432 B12096.103;41674 B12096.122;41779 B12096.105;41854 B120\
      96.123;41894 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10145 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-743747) 33554432, degreeTerms% "10145 1;10147 -\
    1;24263 -1;25035 -1;28398 -2;28884 -2;31492 -1;31610 -1;32750 -2;35098 -2;37341 -2;37463 -2;38\
    566 -2;38692 -2;39551 -2;39747 -2;41167 -1;41470 -1;41674 -2;41779 -2;41854 -1;41894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10147 B12096.139;24263 B12096.132;25035 B12096.80;28398 B12096.110;28884 B12096.81;28398 B1209\
    6.125;28884 B12096.82;31492 B12096.111;31610 B12096.83;32750 B12096.133;35098 B12096.88;37341 \
    B12096.114;37463 B12096.89;38566 B12096.127;38692 B12096.90;39551 B12096.115;39747 B12096.91;3\
    2750 B12096.134;35098 B12096.96;38566 B12096.118;38692 B12096.97;37341 B12096.129;37463 B12096\
    .142;39551 B12096.119;39747 B12096.99;41167 B12096.135;41470 B12096.145;41674 B12096.122;4177\
    9 B12096.105;41674 B12096.131;41779 B12096.106;41854 B12096.123;41894 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10145 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (46235) 16777216, degreeTerms% "10145 1;1014\
    6 -1;26548 -1;27694 -1;29178 -1;29870 -1;32288 -1;32488 -1;33465 -1;33778 -1;32750 -1;3509\
    8 -1;37341 -1;37463 -1;38566 -1;38692 -1;39551 -1;39747 -1;38799 -1;40901 -1;41017 -2;4109\
    2 -2;41375 -1;41432 -1;41167 -1;41470 -1;41674 -2;41779 -2;41854 -1;41894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10146 B12096.139;26548 B12096.136;27694 B12096.154;29178 B12096.112;29870 B12096.141;3228\
      8 B12096.126;32488 B12096.86;33465 B12096.113;33778 B12096.87;32750 B12096.133;35098 B12\
      096.88;37341 B12096.114;37463 B12096.89;38566 B12096.127;38692 B12096.90;39551 B12096.11\
      5;39747 B12096.91;38799 B12096.137;40901 B12096.146;41017 B12096.120;41092 B12096.101;41\
      017 B12096.130;41092 B12096.102;41375 B12096.121;41432 B12096.103;41167 B12096.135;4147\
      0 B12096.145;41674 B12096.122;41779 B12096.105;41674 B12096.131;41779 B12096.106;41854 B\
      12096.123;41894 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10145 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (46235) 16777216, degreeTerms% "10145 1;1014\
    6 -1;26548 -1;27694 -1;32288 -1;32488 -1;29178 -1;29870 -1;33465 -1;33778 -1;32750 -1;3509\
    8 -1;38566 -1;38692 -1;37341 -1;37463 -1;39551 -1;39747 -1;38799 -1;40901 -1;41017 -2;4109\
    2 -2;41375 -1;41432 -1;41167 -1;41470 -1;41674 -2;41779 -2;41854 -1;41894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10146 B12096.139;26548 B12096.136;27694 B12096.154;29178 B12096.112;29870 B12096.141;3228\
      8 B12096.126;32488 B12096.86;33465 B12096.113;33778 B12096.87;32750 B12096.133;35098 B12\
      096.88;37341 B12096.114;37463 B12096.89;38566 B12096.127;38692 B12096.90;39551 B12096.11\
      5;39747 B12096.91;38799 B12096.137;40901 B12096.146;41017 B12096.120;41092 B12096.101;41\
      017 B12096.130;41092 B12096.102;41375 B12096.121;41432 B12096.103;41167 B12096.135;4147\
      0 B12096.145;41674 B12096.122;41779 B12096.105;41674 B12096.131;41779 B12096.106;41854 B\
      12096.123;41894 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10150 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1014239) 33554432, degreeTerms% "10150 1;10\
    156 -1;18361 -1;20340 -1;20349 -1;21246 -1;25037 -1;28885 -1;28895 -1;31611 -1;27698 -1;29\
    871 -1;32489 -1;33780 -1;35100 -1;37464 -1;38693 -1;39749 -1;27716 -1;32506 -1;29890 -1;33\
    801 -1;35114 -1;38702 -1;37475 -1;39763 -1;40905 -1;41094 -1;41104 -1;41437 -1;41474 -1;41\
    784 -1;41795 -1;41897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10156 B12096.75;18361 B12096.76;20340 B12096.77;20349 B12096.78;21246 B12096.79;25037 B12096.8\
    0;28885 B12096.81;28895 B12096.82;31611 B12096.83;27698 B12096.154;29871 B12096.141;32489 B120\
    96.86;33780 B12096.87;35100 B12096.88;37464 B12096.89;38693 B12096.90;39749 B12096.91;27716 B1\
    2096.147;32506 B12096.93;29890 B12096.94;33801 B12096.95;35114 B12096.96;38702 B12096.97;3747\
    5 B12096.142;39763 B12096.99;40905 B12096.157;41094 B12096.101;41104 B12096.144;41437 B12096.1\
    03;41474 B12096.145;41784 B12096.105;41795 B12096.106;41897 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10150 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-736327) 33554432, degreeTerms% "10150 1;10155 -\
    1;19565 -1;20340 -1;21149 -1;21246 -1;28399 -1;28885 -1;31493 -1;31611 -1;29151 -1;29871 -1;33\
    467 -1;33780 -1;37342 -1;37464 -1;39553 -1;39749 -1;32308 -1;32506 -1;33488 -1;33801 -1;38578 \
    -1;38702 -1;39567 -1;39763 -1;41019 -1;41094 -1;41380 -1;41437 -1;41679 -1;41784 -1;41857 -1;4\
    1897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10155 B12096.75;19565 B12096.108;20340 B12096.77;21149 B12096.109;21246 B12096.79;28399 B12096\
    .110;28885 B12096.81;31493 B12096.111;31611 B12096.83;29151 B12096.112;29871 B12096.141;33467 \
    B12096.113;33780 B12096.87;37342 B12096.114;37464 B12096.89;39553 B12096.115;39749 B12096.91;3\
    2308 B12096.116;32506 B12096.93;33488 B12096.117;33801 B12096.95;38578 B12096.118;38702 B12096\
    .97;39567 B12096.119;39763 B12096.99;41019 B12096.120;41094 B12096.101;41380 B12096.121;41437 \
    B12096.103;41679 B12096.122;41784 B12096.105;41857 B12096.123;41897 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10150 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1079021) 67108864, degreeTerms% "10150 1;10\
    154 -1;19600 -1;20349 -1;21149 -1;21246 -1;28409 -1;28895 -1;31493 -1;31611 -1;32289 -1;32\
    489 -1;33467 -1;33780 -1;38567 -1;38693 -1;39553 -1;39749 -1;29196 -1;29890 -1;33488 -1;33\
    801 -1;37363 -1;37475 -1;39567 -1;39763 -1;41041 -1;41104 -1;41380 -1;41437 -1;41690 -1;41\
    795 -1;41857 -1;41897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10154 B12096.75;19600 B12096.124;20349 B12096.78;21149 B12096.109;21246 B12096.79;28409 B12096\
    .125;28895 B12096.82;31493 B12096.111;31611 B12096.83;32289 B12096.126;32489 B12096.86;33467 B\
    12096.113;33780 B12096.87;38567 B12096.127;38693 B12096.90;39553 B12096.115;39749 B12096.91;29\
    196 B12096.128;29890 B12096.94;33488 B12096.117;33801 B12096.95;37363 B12096.129;37475 B12096.\
    142;39567 B12096.119;39763 B12096.99;41041 B12096.130;41104 B12096.144;41380 B12096.121;41437 \
    B12096.103;41690 B12096.131;41795 B12096.106;41857 B12096.123;41897 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10150 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1517511) 67108864, degreeTerms% "10150 1;10\
    153 -1;24248 -1;25037 -1;28399 -1;28885 -1;28409 -1;28895 -1;31493 -1;31611 -1;32722 -1;35\
    100 -1;37342 -1;37464 -1;38567 -1;38693 -1;39553 -1;39749 -1;32735 -1;35114 -1;38578 -1;38\
    702 -1;37363 -1;37475 -1;39567 -1;39763 -1;41158 -1;41474 -1;41679 -1;41784 -1;41690 -1;41\
    795 -1;41857 -1;41897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10153 B12096.75;24248 B12096.132;25037 B12096.80;28399 B12096.110;28885 B12096.81;28409 B12096\
    .125;28895 B12096.82;31493 B12096.111;31611 B12096.83;32722 B12096.133;35100 B12096.88;37342 B\
    12096.114;37464 B12096.89;38567 B12096.127;38693 B12096.90;39553 B12096.115;39749 B12096.91;32\
    735 B12096.134;35114 B12096.96;38578 B12096.118;38702 B12096.97;37363 B12096.129;37475 B12096.\
    142;39567 B12096.119;39763 B12096.99;41158 B12096.135;41474 B12096.145;41679 B12096.122;41784 \
    B12096.105;41690 B12096.131;41795 B12096.106;41857 B12096.123;41897 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10150 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1083269) 67108864, degreeTerms% "10150 1;10\
    152 -1;26549 -1;27698 -1;29151 -1;29871 -1;32289 -1;32489 -1;33467 -1;33780 -1;32722 -1;35\
    100 -1;37342 -1;37464 -1;38567 -1;38693 -1;39553 -1;39749 -1;38805 -1;40905 -1;41019 -1;41\
    094 -1;41041 -1;41104 -1;41380 -1;41437 -1;41158 -1;41474 -1;41679 -1;41784 -1;41690 -1;41\
    795 -1;41857 -1;41897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10152 B12096.75;26549 B12096.136;27698 B12096.154;29151 B12096.112;29871 B12096.141;3228\
      9 B12096.126;32489 B12096.86;33467 B12096.113;33780 B12096.87;32722 B12096.133;35100 B12\
      096.88;37342 B12096.114;37464 B12096.89;38567 B12096.127;38693 B12096.90;39553 B12096.11\
      5;39749 B12096.91;38805 B12096.137;40905 B12096.157;41019 B12096.120;41094 B12096.101;41\
      041 B12096.130;41104 B12096.144;41380 B12096.121;41437 B12096.103;41158 B12096.135;4147\
      4 B12096.145;41679 B12096.122;41784 B12096.105;41690 B12096.131;41795 B12096.106;41857 B\
      12096.123;41897 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10150 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3624199) 67108864, degreeTerms% "10150 1;1\
    0151 -1;26590 -1;27716 -1;32308 -1;32506 -1;29196 -1;29890 -1;33488 -1;33801 -1;32735 -1;3\
    5114 -1;38578 -1;38702 -1;37363 -1;37475 -1;39567 -1;39763 -1;38805 -1;40905 -1;41019 -1;4\
    1094 -1;41041 -1;41104 -1;41380 -1;41437 -1;41158 -1;41474 -1;41679 -1;41784 -1;41690 -1;4\
    1795 -1;41857 -1;41897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10151 B12096.75;26590 B12096.138;27716 B12096.147;32308 B12096.116;32506 B12096.93;29196 B1209\
    6.128;29890 B12096.94;33488 B12096.117;33801 B12096.95;32735 B12096.134;35114 B12096.96;38578 \
    B12096.118;38702 B12096.97;37363 B12096.129;37475 B12096.142;39567 B12096.119;39763 B12096.99;\
    38805 B12096.137;40905 B12096.157;41019 B12096.120;41094 B12096.101;41041 B12096.130;41104 B12\
    096.144;41380 B12096.121;41437 B12096.103;41158 B12096.135;41474 B12096.145;41679 B12096.122;4\
    1784 B12096.105;41690 B12096.131;41795 B12096.106;41857 B12096.123;41897 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10157 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1900509) 67108864, degreeTerms% "10157 1;1\
    0163 -1;18362 -1;20341 -1;20350 -1;21247 -1;25040 -1;28887 -1;28896 -1;31612 -1;27699 -1;2\
    9873 -1;32490 -1;33781 -1;35103 -1;37466 -1;38694 -1;39750 -1;27712 -1;32505 -1;29889 -1;3\
    3800 -1;35115 -1;38703 -1;37476 -1;39764 -1;40905 -1;41095 -1;41104 -1;41438 -1;41479 -1;4\
    1785 -1;41796 -1;41898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10163 B12096.75;18362 B12096.76;20341 B12096.77;20350 B12096.78;21247 B12096.79;25040 B12096.8\
    0;28887 B12096.81;28896 B12096.82;31612 B12096.83;27699 B12096.154;29873 B12096.141;32490 B120\
    96.86;33781 B12096.87;35103 B12096.88;37466 B12096.89;38694 B12096.90;39750 B12096.91;27712 B1\
    2096.147;32505 B12096.93;29889 B12096.94;33800 B12096.95;35115 B12096.96;38703 B12096.97;3747\
    6 B12096.142;39764 B12096.99;40905 B12096.146;41095 B12096.101;41104 B12096.102;41438 B12096.1\
    03;41479 B12096.145;41785 B12096.105;41796 B12096.106;41898 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10157 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-956301) 33554432, degreeTerms% "10157 1;10\
    162 -1;19573 -1;20341 -1;21151 -1;21247 -1;28401 -1;28887 -1;31495 -1;31612 -1;29168 -1;29\
    873 -1;33468 -1;33781 -1;37344 -1;37466 -1;39554 -1;39750 -1;32306 -1;32505 -1;33487 -1;33\
    800 -1;38579 -1;38703 -1;39568 -1;39764 -1;41020 -1;41095 -1;41381 -1;41438 -1;41680 -1;41\
    785 -1;41858 -1;41898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10162 B12096.75;19573 B12096.108;20341 B12096.77;21151 B12096.109;21247 B12096.79;28401 B12096\
    .110;28887 B12096.81;31495 B12096.111;31612 B12096.83;29168 B12096.112;29873 B12096.141;33468 \
    B12096.113;33781 B12096.87;37344 B12096.114;37466 B12096.89;39554 B12096.115;39750 B12096.91;3\
    2306 B12096.116;32505 B12096.93;33487 B12096.117;33800 B12096.95;38579 B12096.118;38703 B12096\
    .97;39568 B12096.119;39764 B12096.99;41020 B12096.120;41095 B12096.101;41381 B12096.121;41438 \
    B12096.103;41680 B12096.122;41785 B12096.105;41858 B12096.123;41898 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10157 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2106379) 67108864, degreeTerms% "10157 1;1\
    0161 -1;19601 -1;20350 -1;21151 -1;21247 -1;28410 -1;28896 -1;31495 -1;31612 -1;32290 -1;3\
    2490 -1;33468 -1;33781 -1;38568 -1;38694 -1;39554 -1;39750 -1;29194 -1;29889 -1;33487 -1;3\
    3800 -1;37365 -1;37476 -1;39568 -1;39764 -1;41040 -1;41104 -1;41381 -1;41438 -1;41691 -1;4\
    1796 -1;41858 -1;41898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10161 B12096.75;19601 B12096.124;20350 B12096.78;21151 B12096.109;21247 B12096.79;28410 B12096\
    .125;28896 B12096.82;31495 B12096.111;31612 B12096.83;32290 B12096.126;32490 B12096.86;33468 B\
    12096.113;33781 B12096.87;38568 B12096.127;38694 B12096.90;39554 B12096.115;39750 B12096.91;29\
    194 B12096.128;29889 B12096.94;33487 B12096.117;33800 B12096.95;37365 B12096.129;37476 B12096.\
    142;39568 B12096.119;39764 B12096.99;41040 B12096.130;41104 B12096.102;41381 B12096.121;41438 \
    B12096.103;41691 B12096.131;41796 B12096.106;41858 B12096.123;41898 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10157 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-190615) 16777216, degreeTerms% "10157 1;10\
    160 -1;24264 -1;25040 -1;28401 -1;28887 -1;28410 -1;28896 -1;31495 -1;31612 -1;32752 -1;35\
    103 -1;37344 -1;37466 -1;38568 -1;38694 -1;39554 -1;39750 -1;32756 -1;35115 -1;38579 -1;38\
    703 -1;37365 -1;37476 -1;39568 -1;39764 -1;41173 -1;41479 -1;41680 -1;41785 -1;41691 -1;41\
    796 -1;41858 -1;41898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10160 B12096.75;24264 B12096.132;25040 B12096.80;28401 B12096.110;28887 B12096.81;28410 B12096\
    .125;28896 B12096.82;31495 B12096.111;31612 B12096.83;32752 B12096.133;35103 B12096.88;37344 B\
    12096.114;37466 B12096.89;38568 B12096.127;38694 B12096.90;39554 B12096.115;39750 B12096.91;32\
    756 B12096.134;35115 B12096.96;38579 B12096.118;38703 B12096.97;37365 B12096.129;37476 B12096.\
    142;39568 B12096.119;39764 B12096.99;41173 B12096.135;41479 B12096.145;41680 B12096.122;41785 \
    B12096.105;41691 B12096.131;41796 B12096.106;41858 B12096.123;41898 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10157 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-347015) 33554432, degreeTerms% "10157 1;10\
    159 -1;26550 -1;27699 -1;29168 -1;29873 -1;32290 -1;32490 -1;33468 -1;33781 -1;32752 -1;35\
    103 -1;37344 -1;37466 -1;38568 -1;38694 -1;39554 -1;39750 -1;38800 -1;40905 -1;41020 -1;41\
    095 -1;41040 -1;41104 -1;41381 -1;41438 -1;41173 -1;41479 -1;41680 -1;41785 -1;41691 -1;41\
    796 -1;41858 -1;41898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10159 B12096.75;26550 B12096.136;27699 B12096.154;29168 B12096.112;29873 B12096.141;3229\
      0 B12096.126;32490 B12096.86;33468 B12096.113;33781 B12096.87;32752 B12096.133;35103 B12\
      096.88;37344 B12096.114;37466 B12096.89;38568 B12096.127;38694 B12096.90;39554 B12096.11\
      5;39750 B12096.91;38800 B12096.137;40905 B12096.146;41020 B12096.120;41095 B12096.101;41\
      040 B12096.130;41104 B12096.102;41381 B12096.121;41438 B12096.103;41173 B12096.135;4147\
      9 B12096.145;41680 B12096.122;41785 B12096.105;41691 B12096.131;41796 B12096.106;41858 B\
      12096.123;41898 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12256


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10157 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-867423) 67108864, degreeTerms% "10157 1;10158 -\
    1;26557 -1;27712 -1;32306 -1;32505 -1;29194 -1;29889 -1;33487 -1;33800 -1;32756 -1;35115 -1;38\
    579 -1;38703 -1;37365 -1;37476 -1;39568 -1;39764 -1;38800 -1;40905 -1;41020 -1;41095 -1;41040 \
    -1;41104 -1;41381 -1;41438 -1;41173 -1;41479 -1;41680 -1;41785 -1;41691 -1;41796 -1;41858 -1;4\
    1898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10158 B12096.75;26557 B12096.138;27712 B12096.147;32306 B12096.116;32505 B12096.93;29194 B1209\
    6.128;29889 B12096.94;33487 B12096.117;33800 B12096.95;32756 B12096.134;35115 B12096.96;38579 \
    B12096.118;38703 B12096.97;37365 B12096.129;37476 B12096.142;39568 B12096.119;39764 B12096.99;\
    38800 B12096.137;40905 B12096.146;41020 B12096.120;41095 B12096.101;41040 B12096.130;41104 B12\
    096.102;41381 B12096.121;41438 B12096.103;41173 B12096.135;41479 B12096.145;41680 B12096.122;4\
    1785 B12096.105;41691 B12096.131;41796 B12096.106;41858 B12096.123;41898 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10164 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1322705) 67108864, degreeTerms% "10164 1;10\
    170 -1;18363 -1;20342 -1;20346 -1;21248 -1;25038 -1;28888 -1;28892 -1;31613 -1;27700 -1;29\
    876 -1;32493 -1;33784 -1;35101 -1;37468 -1;38696 -1;39754 -1;27714 -1;32503 -1;29887 -1;33\
    797 -1;35113 -1;38699 -1;37472 -1;39758 -1;40906 -1;41099 -1;41102 -1;41439 -1;41475 -1;41\
    786 -1;41793 -1;41899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10170 B12096.75;18363 B12096.76;20342 B12096.77;20346 B12096.78;21248 B12096.79;25038 B12096.8\
    0;28888 B12096.81;28892 B12096.82;31613 B12096.83;27700 B12096.154;29876 B12096.141;32493 B120\
    96.86;33784 B12096.87;35101 B12096.88;37468 B12096.89;38696 B12096.90;39754 B12096.91;27714 B1\
    2096.147;32503 B12096.93;29887 B12096.155;33797 B12096.95;35113 B12096.96;38699 B12096.97;3747\
    2 B12096.142;39758 B12096.99;40906 B12096.157;41099 B12096.101;41102 B12096.102;41439 B12096.1\
    03;41475 B12096.145;41786 B12096.105;41793 B12096.106;41899 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10164 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-338149) 16777216, degreeTerms% "10164 1;10169 -\
    1;19597 -1;20342 -1;21152 -1;21248 -1;28402 -1;28888 -1;31496 -1;31613 -1;29181 -1;29876 -1;33\
    471 -1;33784 -1;37346 -1;37468 -1;39558 -1;39754 -1;32304 -1;32503 -1;33484 -1;33797 -1;38575 \
    -1;38699 -1;39562 -1;39758 -1;41024 -1;41099 -1;41382 -1;41439 -1;41681 -1;41786 -1;41859 -1;4\
    1899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10169 B12096.75;19597 B12096.108;20342 B12096.77;21152 B12096.109;21248 B12096.79;28402 B12096\
    .110;28888 B12096.81;31496 B12096.111;31613 B12096.83;29181 B12096.112;29876 B12096.141;33471 \
    B12096.113;33784 B12096.87;37346 B12096.114;37468 B12096.89;39558 B12096.115;39754 B12096.91;3\
    2304 B12096.116;32503 B12096.93;33484 B12096.117;33797 B12096.95;38575 B12096.118;38699 B12096\
    .97;39562 B12096.119;39758 B12096.99;41024 B12096.120;41099 B12096.101;41382 B12096.121;41439 \
    B12096.103;41681 B12096.122;41786 B12096.105;41859 B12096.123;41899 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10164 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-819983) 33554432, degreeTerms% "10164 1;10168 -\
    1;19566 -1;20346 -1;21152 -1;21248 -1;28406 -1;28892 -1;31496 -1;31613 -1;32293 -1;32493 -1;33\
    471 -1;33784 -1;38570 -1;38696 -1;39558 -1;39754 -1;29154 -1;29887 -1;33484 -1;33797 -1;37359 \
    -1;37472 -1;39562 -1;39758 -1;41036 -1;41102 -1;41382 -1;41439 -1;41688 -1;41793 -1;41859 -1;4\
    1899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10168 B12096.75;19566 B12096.124;20346 B12096.78;21152 B12096.109;21248 B12096.79;28406 B12096\
    .125;28892 B12096.82;31496 B12096.111;31613 B12096.83;32293 B12096.126;32493 B12096.86;33471 B\
    12096.113;33784 B12096.87;38570 B12096.127;38696 B12096.90;39558 B12096.115;39754 B12096.91;29\
    154 B12096.128;29887 B12096.155;33484 B12096.117;33797 B12096.95;37359 B12096.129;37472 B12096\
    .142;39562 B12096.119;39758 B12096.99;41036 B12096.130;41102 B12096.102;41382 B12096.121;4143\
    9 B12096.103;41688 B12096.131;41793 B12096.106;41859 B12096.123;41899 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10164 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-937431) 67108864, degreeTerms% "10164 1;10167 -\
    1;24249 -1;25038 -1;28402 -1;28888 -1;28406 -1;28892 -1;31496 -1;31613 -1;32731 -1;35101 -1;37\
    346 -1;37468 -1;38570 -1;38696 -1;39558 -1;39754 -1;32726 -1;35113 -1;38575 -1;38699 -1;37359 \
    -1;37472 -1;39562 -1;39758 -1;41159 -1;41475 -1;41681 -1;41786 -1;41688 -1;41793 -1;41859 -1;4\
    1899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10167 B12096.75;24249 B12096.153;25038 B12096.80;28402 B12096.110;28888 B12096.81;28406 B12096\
    .125;28892 B12096.82;31496 B12096.111;31613 B12096.83;32731 B12096.133;35101 B12096.88;37346 B\
    12096.114;37468 B12096.89;38570 B12096.127;38696 B12096.90;39558 B12096.115;39754 B12096.91;32\
    726 B12096.134;35113 B12096.96;38575 B12096.118;38699 B12096.97;37359 B12096.129;37472 B12096.\
    142;39562 B12096.119;39758 B12096.99;41159 B12096.150;41475 B12096.145;41681 B12096.122;41786 \
    B12096.105;41688 B12096.131;41793 B12096.106;41859 B12096.123;41899 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10164 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-141647) 16777216, degreeTerms% "10164 1;10166 -\
    1;26551 -1;27700 -1;29181 -1;29876 -1;32293 -1;32493 -1;33471 -1;33784 -1;32731 -1;35101 -1;37\
    346 -1;37468 -1;38570 -1;38696 -1;39558 -1;39754 -1;38806 -1;40906 -1;41024 -1;41099 -1;41036 \
    -1;41102 -1;41382 -1;41439 -1;41159 -1;41475 -1;41681 -1;41786 -1;41688 -1;41793 -1;41859 -1;4\
    1899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10166 B12096.75;26551 B12096.136;27700 B12096.154;29181 B12096.112;29876 B12096.141;3229\
      3 B12096.126;32493 B12096.86;33471 B12096.113;33784 B12096.87;32731 B12096.133;35101 B12\
      096.88;37346 B12096.114;37468 B12096.89;38570 B12096.127;38696 B12096.90;39558 B12096.11\
      5;39754 B12096.91;38806 B12096.137;40906 B12096.157;41024 B12096.120;41099 B12096.101;41\
      036 B12096.130;41102 B12096.102;41382 B12096.121;41439 B12096.103;41159 B12096.150;4147\
      5 B12096.145;41681 B12096.122;41786 B12096.105;41688 B12096.131;41793 B12096.106;41859 B\
      12096.123;41899 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10164 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2978021) 67108864, degreeTerms% "10164 1;10\
    165 -1;26588 -1;27714 -1;32304 -1;32503 -1;29154 -1;29887 -1;33484 -1;33797 -1;32726 -1;35\
    113 -1;38575 -1;38699 -1;37359 -1;37472 -1;39562 -1;39758 -1;38806 -1;40906 -1;41024 -1;41\
    099 -1;41036 -1;41102 -1;41382 -1;41439 -1;41159 -1;41475 -1;41681 -1;41786 -1;41688 -1;41\
    793 -1;41859 -1;41899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10165 B12096.75;26588 B12096.138;27714 B12096.147;32304 B12096.116;32503 B12096.93;29154 \
      B12096.128;29887 B12096.155;33484 B12096.117;33797 B12096.95;32726 B12096.134;35113 B120\
      96.96;38575 B12096.118;38699 B12096.97;37359 B12096.129;37472 B12096.142;39562 B12096.11\
      9;39758 B12096.99;38806 B12096.137;40906 B12096.157;41024 B12096.120;41099 B12096.101;41\
      036 B12096.130;41102 B12096.102;41382 B12096.121;41439 B12096.103;41159 B12096.150;4147\
      5 B12096.145;41681 B12096.122;41786 B12096.105;41688 B12096.131;41793 B12096.106;41859 B\
      12096.123;41899 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10171 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-80259) 16777216, degreeTerms% "10171 1;1017\
    7 -1;18364 -1;20343 -1;20347 -1;21249 -1;25041 -1;28889 -1;28894 -1;31614 -1;27696 -1;2987\
    4 -1;32491 -1;33783 -1;35102 -1;37470 -1;38697 -1;39755 -1;27715 -1;32504 -1;29888 -1;3379\
    8 -1;35116 -1;38700 -1;37473 -1;39759 -1;40904 -1;41098 -1;41103 -1;41440 -1;41477 -1;4178\
    7 -1;41794 -1;41900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10177 B12096.75;18364 B12096.76;20343 B12096.77;20347 B12096.78;21249 B12096.79;25041 B12096.8\
    0;28889 B12096.81;28894 B12096.82;31614 B12096.83;27696 B12096.154;29874 B12096.141;32491 B120\
    96.86;33783 B12096.87;35102 B12096.88;37470 B12096.89;38697 B12096.90;39755 B12096.91;27715 B1\
    2096.147;32504 B12096.93;29888 B12096.94;33798 B12096.95;35116 B12096.96;38700 B12096.97;3747\
    3 B12096.142;39759 B12096.99;40904 B12096.146;41098 B12096.101;41103 B12096.102;41440 B12096.1\
    03;41477 B12096.145;41787 B12096.105;41794 B12096.106;41900 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10171 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-69821) 8388608, degreeTerms% "10171 1;1017\
    6 -1;19598 -1;20343 -1;21154 -1;21249 -1;28403 -1;28889 -1;31498 -1;31614 -1;29179 -1;2987\
    4 -1;33470 -1;33783 -1;37348 -1;37470 -1;39559 -1;39755 -1;32305 -1;32504 -1;33485 -1;3379\
    8 -1;38576 -1;38700 -1;39563 -1;39759 -1;41023 -1;41098 -1;41383 -1;41440 -1;41682 -1;4178\
    7 -1;41860 -1;41900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10176 B12096.75;19598 B12096.108;20343 B12096.77;21154 B12096.109;21249 B12096.79;28403 B12096\
    .110;28889 B12096.81;31498 B12096.111;31614 B12096.83;29179 B12096.112;29874 B12096.141;33470 \
    B12096.113;33783 B12096.87;37348 B12096.114;37470 B12096.89;39559 B12096.115;39755 B12096.91;3\
    2305 B12096.116;32504 B12096.93;33485 B12096.117;33798 B12096.95;38576 B12096.118;38700 B12096\
    .97;39563 B12096.119;39759 B12096.99;41023 B12096.120;41098 B12096.101;41383 B12096.121;41440 \
    B12096.103;41682 B12096.122;41787 B12096.105;41860 B12096.123;41900 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10171 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-892677) 67108864, degreeTerms% "10171 1;10175 -\
    1;19574 -1;20347 -1;21154 -1;21249 -1;28408 -1;28894 -1;31498 -1;31614 -1;32291 -1;32491 -1;33\
    470 -1;33783 -1;38571 -1;38697 -1;39559 -1;39755 -1;29171 -1;29888 -1;33485 -1;33798 -1;37361 \
    -1;37473 -1;39563 -1;39759 -1;41037 -1;41103 -1;41383 -1;41440 -1;41689 -1;41794 -1;41860 -1;4\
    1900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10175 B12096.75;19574 B12096.124;20347 B12096.78;21154 B12096.109;21249 B12096.79;28408 B12096\
    .125;28894 B12096.82;31498 B12096.111;31614 B12096.83;32291 B12096.126;32491 B12096.86;33470 B\
    12096.113;33783 B12096.87;38571 B12096.127;38697 B12096.90;39559 B12096.115;39755 B12096.91;29\
    171 B12096.128;29888 B12096.94;33485 B12096.117;33798 B12096.95;37361 B12096.129;37473 B12096.\
    142;39563 B12096.119;39759 B12096.99;41037 B12096.130;41103 B12096.102;41383 B12096.121;41440 \
    B12096.103;41689 B12096.131;41794 B12096.106;41860 B12096.123;41900 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10171 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-616917) 33554432, degreeTerms% "10171 1;10\
    174 -1;24265 -1;25041 -1;28403 -1;28889 -1;28408 -1;28894 -1;31498 -1;31614 -1;32747 -1;35\
    102 -1;37348 -1;37470 -1;38571 -1;38697 -1;39559 -1;39755 -1;32770 -1;35116 -1;38576 -1;38\
    700 -1;37361 -1;37473 -1;39563 -1;39759 -1;41171 -1;41477 -1;41682 -1;41787 -1;41689 -1;41\
    794 -1;41860 -1;41900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10174 B12096.75;24265 B12096.132;25041 B12096.80;28403 B12096.110;28889 B12096.81;28408 B12096\
    .125;28894 B12096.82;31498 B12096.111;31614 B12096.83;32747 B12096.133;35102 B12096.88;37348 B\
    12096.114;37470 B12096.89;38571 B12096.127;38697 B12096.90;39559 B12096.115;39755 B12096.91;32\
    770 B12096.134;35116 B12096.96;38576 B12096.118;38700 B12096.97;37361 B12096.129;37473 B12096.\
    142;39563 B12096.119;39759 B12096.99;41171 B12096.135;41477 B12096.145;41682 B12096.122;41787 \
    B12096.105;41689 B12096.131;41794 B12096.106;41860 B12096.123;41900 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10171 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-206223) 33554432, degreeTerms% "10171 1;10\
    173 -1;26543 -1;27696 -1;29179 -1;29874 -1;32291 -1;32491 -1;33470 -1;33783 -1;32747 -1;35\
    102 -1;37348 -1;37470 -1;38571 -1;38697 -1;39559 -1;39755 -1;38797 -1;40904 -1;41023 -1;41\
    098 -1;41037 -1;41103 -1;41383 -1;41440 -1;41171 -1;41477 -1;41682 -1;41787 -1;41689 -1;41\
    794 -1;41860 -1;41900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10173 B12096.75;26543 B12096.136;27696 B12096.154;29179 B12096.112;29874 B12096.141;3229\
      1 B12096.126;32491 B12096.86;33470 B12096.113;33783 B12096.87;32747 B12096.133;35102 B12\
      096.88;37348 B12096.114;37470 B12096.89;38571 B12096.127;38697 B12096.90;39559 B12096.11\
      5;39755 B12096.91;38797 B12096.137;40904 B12096.146;41023 B12096.120;41098 B12096.101;41\
      037 B12096.130;41103 B12096.102;41383 B12096.121;41440 B12096.103;41171 B12096.135;4147\
      7 B12096.145;41682 B12096.122;41787 B12096.105;41689 B12096.131;41794 B12096.106;41860 B\
      12096.123;41900 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10171 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-717953) 67108864, degreeTerms% "10171 1;10\
    172 -1;26589 -1;27715 -1;32305 -1;32504 -1;29171 -1;29888 -1;33485 -1;33798 -1;32770 -1;35\
    116 -1;38576 -1;38700 -1;37361 -1;37473 -1;39563 -1;39759 -1;38797 -1;40904 -1;41023 -1;41\
    098 -1;41037 -1;41103 -1;41383 -1;41440 -1;41171 -1;41477 -1;41682 -1;41787 -1;41689 -1;41\
    794 -1;41860 -1;41900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10172 B12096.75;26589 B12096.138;27715 B12096.147;32305 B12096.116;32504 B12096.93;29171 B1209\
    6.128;29888 B12096.94;33485 B12096.117;33798 B12096.95;32770 B12096.134;35116 B12096.96;38576 \
    B12096.118;38700 B12096.97;37361 B12096.129;37473 B12096.142;39563 B12096.119;39759 B12096.99;\
    38797 B12096.137;40904 B12096.146;41023 B12096.120;41098 B12096.101;41037 B12096.130;41103 B12\
    096.102;41383 B12096.121;41440 B12096.103;41171 B12096.135;41477 B12096.145;41682 B12096.122;4\
    1787 B12096.105;41689 B12096.131;41794 B12096.106;41860 B12096.123;41900 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10178 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-896517) 33554432, degreeTerms% "10178 1;10\
    184 -1;18368 -1;20351 -1;20359 -1;21250 -1;25046 -1;28898 -1;28913 -1;31616 -1;27717 -1;29\
    891 -1;32508 -1;33810 -1;35125 -1;37477 -1;38704 -1;39773 -1;27725 -1;32521 -1;29902 -1;33\
    828 -1;35129 -1;38716 -1;37491 -1;39798 -1;40907 -1;41109 -1;41119 -1;41455 -1;41483 -1;41\
    823 -1;41830 -1;41901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10184 B12096.75;18368 B12096.76;20351 B12096.77;20359 B12096.78;21250 B12096.79;25046 B12096.8\
    0;28898 B12096.81;28913 B12096.82;31616 B12096.83;27717 B12096.84;29891 B12096.141;32508 B1209\
    6.86;33810 B12096.87;35125 B12096.88;37477 B12096.89;38704 B12096.90;39773 B12096.91;27725 B12\
    096.92;32521 B12096.93;29902 B12096.94;33828 B12096.95;35129 B12096.96;38716 B12096.97;37491 B\
    12096.142;39798 B12096.99;40907 B12096.143;41109 B12096.101;41119 B12096.144;41455 B12096.103;\
    41483 B12096.145;41823 B12096.105;41830 B12096.106;41901 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10178 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-390485) 33554432, degreeTerms% "10178 1;10\
    183 -1;19560 -1;20351 -1;21155 -1;21250 -1;28412 -1;28898 -1;31500 -1;31616 -1;29148 -1;29\
    891 -1;33497 -1;33810 -1;37366 -1;37477 -1;39577 -1;39773 -1;32328 -1;32521 -1;33515 -1;33\
    828 -1;38600 -1;38716 -1;39602 -1;39798 -1;41049 -1;41109 -1;41398 -1;41455 -1;41718 -1;41\
    823 -1;41861 -1;41901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10183 B12096.75;19560 B12096.108;20351 B12096.77;21155 B12096.109;21250 B12096.79;28412 B12096\
    .110;28898 B12096.81;31500 B12096.111;31616 B12096.83;29148 B12096.112;29891 B12096.141;33497 \
    B12096.113;33810 B12096.87;37366 B12096.114;37477 B12096.89;39577 B12096.115;39773 B12096.91;3\
    2328 B12096.116;32521 B12096.93;33515 B12096.117;33828 B12096.95;38600 B12096.118;38716 B12096\
    .97;39602 B12096.119;39798 B12096.99;41049 B12096.120;41109 B12096.101;41398 B12096.121;41455 \
    B12096.103;41718 B12096.122;41823 B12096.105;41861 B12096.123;41901 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10178 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-382635) 16777216, degreeTerms% "10178 1;10\
    182 -1;19602 -1;20359 -1;21155 -1;21250 -1;28427 -1;28913 -1;31500 -1;31616 -1;32310 -1;32\
    508 -1;33497 -1;33810 -1;38582 -1;38704 -1;39577 -1;39773 -1;29202 -1;29902 -1;33515 -1;33\
    828 -1;37388 -1;37491 -1;39602 -1;39798 -1;41069 -1;41119 -1;41398 -1;41455 -1;41725 -1;41\
    830 -1;41861 -1;41901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10182 B12096.75;19602 B12096.124;20359 B12096.78;21155 B12096.109;21250 B12096.79;28427 B12096\
    .125;28913 B12096.82;31500 B12096.111;31616 B12096.83;32310 B12096.126;32508 B12096.86;33497 B\
    12096.113;33810 B12096.87;38582 B12096.127;38704 B12096.90;39577 B12096.115;39773 B12096.91;29\
    202 B12096.128;29902 B12096.94;33515 B12096.117;33828 B12096.95;37388 B12096.129;37491 B12096.\
    142;39602 B12096.119;39798 B12096.99;41069 B12096.130;41119 B12096.144;41398 B12096.121;41455 \
    B12096.103;41725 B12096.131;41830 B12096.106;41861 B12096.123;41901 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12272


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10178 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-603123) 67108864, degreeTerms% "10178 1;10181 -\
    1;24243 -1;25046 -1;28412 -1;28898 -1;28427 -1;28913 -1;31500 -1;31616 -1;32719 -1;35125 -1;37\
    366 -1;37477 -1;38582 -1;38704 -1;39577 -1;39773 -1;32729 -1;35129 -1;38600 -1;38716 -1;37388 \
    -1;37491 -1;39602 -1;39798 -1;41156 -1;41483 -1;41718 -1;41823 -1;41725 -1;41830 -1;41861 -1;4\
    1901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10181 B12096.75;24243 B12096.132;25046 B12096.80;28412 B12096.110;28898 B12096.81;28427 B12096\
    .125;28913 B12096.82;31500 B12096.111;31616 B12096.83;32719 B12096.133;35125 B12096.88;37366 B\
    12096.114;37477 B12096.89;38582 B12096.127;38704 B12096.90;39577 B12096.115;39773 B12096.91;32\
    729 B12096.134;35129 B12096.96;38600 B12096.118;38716 B12096.97;37388 B12096.129;37491 B12096.\
    142;39602 B12096.119;39798 B12096.99;41156 B12096.135;41483 B12096.145;41718 B12096.122;41823 \
    B12096.105;41725 B12096.131;41830 B12096.106;41861 B12096.123;41901 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10178 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-450577) 33554432, degreeTerms% "10178 1;10180 -\
    1;26591 -1;27717 -1;29148 -1;29891 -1;32310 -1;32508 -1;33497 -1;33810 -1;32719 -1;35125 -1;37\
    366 -1;37477 -1;38582 -1;38704 -1;39577 -1;39773 -1;38830 -1;40907 -1;41049 -1;41109 -1;41069 \
    -1;41119 -1;41398 -1;41455 -1;41156 -1;41483 -1;41718 -1;41823 -1;41725 -1;41830 -1;41861 -1;4\
    1901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10180 B12096.75;26591 B12096.136;27717 B12096.84;29148 B12096.112;29891 B12096.141;32310 B1209\
    6.126;32508 B12096.86;33497 B12096.113;33810 B12096.87;32719 B12096.133;35125 B12096.88;37366 \
    B12096.114;37477 B12096.89;38582 B12096.127;38704 B12096.90;39577 B12096.115;39773 B12096.91;3\
    8830 B12096.137;40907 B12096.143;41049 B12096.120;41109 B12096.101;41069 B12096.130;41119 B120\
    96.144;41398 B12096.121;41455 B12096.103;41156 B12096.135;41483 B12096.145;41718 B12096.122;41\
    823 B12096.105;41725 B12096.131;41830 B12096.106;41861 B12096.123;41901 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10178 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-718253) 33554432, degreeTerms% "10178 1;10179 -\
    1;26596 -1;27725 -1;32328 -1;32521 -1;29202 -1;29902 -1;33515 -1;33828 -1;32729 -1;35129 -1;38\
    600 -1;38716 -1;37388 -1;37491 -1;39602 -1;39798 -1;38830 -1;40907 -1;41049 -1;41109 -1;41069 \
    -1;41119 -1;41398 -1;41455 -1;41156 -1;41483 -1;41718 -1;41823 -1;41725 -1;41830 -1;41861 -1;4\
    1901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10179 B12096.75;26596 B12096.138;27725 B12096.92;32328 B12096.116;32521 B12096.93;29202 B12096\
    .128;29902 B12096.94;33515 B12096.117;33828 B12096.95;32729 B12096.134;35129 B12096.96;38600 B\
    12096.118;38716 B12096.97;37388 B12096.129;37491 B12096.142;39602 B12096.119;39798 B12096.99;3\
    8830 B12096.137;40907 B12096.143;41049 B12096.120;41109 B12096.101;41069 B12096.130;41119 B120\
    96.144;41398 B12096.121;41455 B12096.103;41156 B12096.135;41483 B12096.145;41718 B12096.122;41\
    823 B12096.105;41725 B12096.131;41830 B12096.106;41861 B12096.123;41901 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10185 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2286703) 67108864, degreeTerms% "10185 1;10\
    191 -1;18369 -1;20352 -1;20360 -1;21252 -1;25049 -1;28900 -1;28914 -1;31618 -1;27718 -1;29\
    893 -1;32509 -1;33811 -1;35128 -1;37479 -1;38705 -1;39774 -1;27721 -1;32519 -1;29901 -1;33\
    826 -1;35131 -1;38717 -1;37493 -1;39799 -1;40908 -1;41110 -1;41120 -1;41456 -1;41488 -1;41\
    824 -1;41831 -1;41902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10191 B12096.75;18369 B12096.76;20352 B12096.77;20360 B12096.78;21252 B12096.79;25049 B12\
      096.80;28900 B12096.81;28914 B12096.82;31618 B12096.83;27718 B12096.84;29893 B12096.141;\
      32509 B12096.86;33811 B12096.87;35128 B12096.88;37479 B12096.89;38705 B12096.90;39774 B1\
      2096.91;27721 B12096.147;32519 B12096.93;29901 B12096.94;33826 B12096.95;35131 B12096.96\
      \x3b38717 B12096.97;37493 B12096.142;39799 B12096.99;40908 B12096.100;41110 B12096.101;4\
      1120 B12096.102;41456 B12096.103;41488 B12096.145;41824 B12096.105;41831 B12096.106;4190\
      2 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10185 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5263) 8388608, degreeTerms% "10185 1;10190 \
    -1;19561 -1;20352 -1;21157 -1;21252 -1;28414 -1;28900 -1;31502 -1;31618 -1;29150 -1;29893 \
    -1;33498 -1;33811 -1;37368 -1;37479 -1;39578 -1;39774 -1;32323 -1;32519 -1;33513 -1;33826 \
    -1;38601 -1;38717 -1;39603 -1;39799 -1;41050 -1;41110 -1;41399 -1;41456 -1;41719 -1;41824 \
    -1;41862 -1;41902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10190 B12096.75;19561 B12096.108;20352 B12096.77;21157 B12096.109;21252 B12096.79;28414 B12096\
    .110;28900 B12096.81;31502 B12096.111;31618 B12096.83;29150 B12096.112;29893 B12096.141;33498 \
    B12096.113;33811 B12096.87;37368 B12096.114;37479 B12096.89;39578 B12096.115;39774 B12096.91;3\
    2323 B12096.116;32519 B12096.93;33513 B12096.117;33826 B12096.95;38601 B12096.118;38717 B12096\
    .97;39603 B12096.119;39799 B12096.99;41050 B12096.120;41110 B12096.101;41399 B12096.121;41456 \
    B12096.103;41719 B12096.122;41824 B12096.105;41862 B12096.123;41902 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10185 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-617185) 33554432, degreeTerms% "10185 1;10189 -\
    1;19603 -1;20360 -1;21157 -1;21252 -1;28428 -1;28914 -1;31502 -1;31618 -1;32311 -1;32509 -1;33\
    498 -1;33811 -1;38583 -1;38705 -1;39578 -1;39774 -1;29199 -1;29901 -1;33513 -1;33826 -1;37390 \
    -1;37493 -1;39603 -1;39799 -1;41068 -1;41120 -1;41399 -1;41456 -1;41726 -1;41831 -1;41862 -1;4\
    1902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10189 B12096.75;19603 B12096.124;20360 B12096.78;21157 B12096.109;21252 B12096.79;28428 B12096\
    .125;28914 B12096.82;31502 B12096.111;31618 B12096.83;32311 B12096.126;32509 B12096.86;33498 B\
    12096.113;33811 B12096.87;38583 B12096.127;38705 B12096.90;39578 B12096.115;39774 B12096.91;29\
    199 B12096.128;29901 B12096.94;33513 B12096.117;33826 B12096.95;37390 B12096.129;37493 B12096.\
    142;39603 B12096.119;39799 B12096.99;41068 B12096.130;41120 B12096.102;41399 B12096.121;41456 \
    B12096.103;41726 B12096.131;41831 B12096.106;41862 B12096.123;41902 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10185 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1160547) 33554432, degreeTerms% "10185 1;10\
    188 -1;24250 -1;25049 -1;28414 -1;28900 -1;28428 -1;28914 -1;31502 -1;31618 -1;32728 -1;35\
    128 -1;37368 -1;37479 -1;38583 -1;38705 -1;39578 -1;39774 -1;32732 -1;35131 -1;38601 -1;38\
    717 -1;37390 -1;37493 -1;39603 -1;39799 -1;41165 -1;41488 -1;41719 -1;41824 -1;41726 -1;41\
    831 -1;41862 -1;41902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10188 B12096.75;24250 B12096.132;25049 B12096.80;28414 B12096.110;28900 B12096.81;28428 B12096\
    .125;28914 B12096.82;31502 B12096.111;31618 B12096.83;32728 B12096.133;35128 B12096.88;37368 B\
    12096.114;37479 B12096.89;38583 B12096.127;38705 B12096.90;39578 B12096.115;39774 B12096.91;32\
    732 B12096.134;35131 B12096.96;38601 B12096.118;38717 B12096.97;37390 B12096.129;37493 B12096.\
    142;39603 B12096.119;39799 B12096.99;41165 B12096.135;41488 B12096.145;41719 B12096.122;41824 \
    B12096.105;41726 B12096.131;41831 B12096.106;41862 B12096.123;41902 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10185 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1835433) 67108864, degreeTerms% "10185 1;10\
    187 -1;26592 -1;27718 -1;29150 -1;29893 -1;32311 -1;32509 -1;33498 -1;33811 -1;32728 -1;35\
    128 -1;37368 -1;37479 -1;38583 -1;38705 -1;39578 -1;39774 -1;38815 -1;40908 -1;41050 -1;41\
    110 -1;41068 -1;41120 -1;41399 -1;41456 -1;41165 -1;41488 -1;41719 -1;41824 -1;41726 -1;41\
    831 -1;41862 -1;41902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10187 B12096.75;26592 B12096.136;27718 B12096.84;29150 B12096.112;29893 B12096.141;32311 B1209\
    6.126;32509 B12096.86;33498 B12096.113;33811 B12096.87;32728 B12096.133;35128 B12096.88;37368 \
    B12096.114;37479 B12096.89;38583 B12096.127;38705 B12096.90;39578 B12096.115;39774 B12096.91;3\
    8815 B12096.151;40908 B12096.100;41050 B12096.120;41110 B12096.101;41068 B12096.130;41120 B120\
    96.102;41399 B12096.121;41456 B12096.103;41165 B12096.135;41488 B12096.145;41719 B12096.122;41\
    824 B12096.105;41726 B12096.131;41831 B12096.106;41862 B12096.123;41902 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10185 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-720229) 33554432, degreeTerms% "10185 1;10186 -\
    1;26560 -1;27721 -1;32323 -1;32519 -1;29199 -1;29901 -1;33513 -1;33826 -1;32732 -1;35131 -1;38\
    601 -1;38717 -1;37390 -1;37493 -1;39603 -1;39799 -1;38815 -1;40908 -1;41050 -1;41110 -1;41068 \
    -1;41120 -1;41399 -1;41456 -1;41165 -1;41488 -1;41719 -1;41824 -1;41726 -1;41831 -1;41862 -1;4\
    1902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10186 B12096.75;26560 B12096.138;27721 B12096.147;32323 B12096.116;32519 B12096.93;29199 B1209\
    6.128;29901 B12096.94;33513 B12096.117;33826 B12096.95;32732 B12096.134;35131 B12096.96;38601 \
    B12096.118;38717 B12096.97;37390 B12096.129;37493 B12096.142;39603 B12096.119;39799 B12096.99;\
    38815 B12096.151;40908 B12096.100;41050 B12096.120;41110 B12096.101;41068 B12096.130;41120 B12\
    096.102;41399 B12096.121;41456 B12096.103;41165 B12096.135;41488 B12096.145;41719 B12096.122;4\
    1824 B12096.105;41726 B12096.131;41831 B12096.106;41862 B12096.123;41902 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10192 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2038385) 67108864, degreeTerms% "10192 1;10196 \
    -1;18370 -1;20353 -2;21253 -1;25047 -1;28901 -2;31619 -1;27721 -2;29896 -2;32511 -2;33814 -2;3\
    5126 -2;37481 -2;38707 -2;39778 -2;40908 -1;41114 -2;41457 -1;41484 -1;41825 -2;41903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10196 B12096.139;18370 B12096.76;20353 B12096.77;20353 B12096.78;21253 B12096.79;25047 B12096.\
    80;28901 B12096.81;28901 B12096.82;31619 B12096.83;27721 B12096.84;29896 B12096.141;32511 B120\
    96.86;33814 B12096.87;35126 B12096.88;37481 B12096.89;38707 B12096.90;39778 B12096.91;27721 B1\
    2096.92;32511 B12096.93;29896 B12096.155;33814 B12096.95;35126 B12096.96;38707 B12096.97;3748\
    1 B12096.142;39778 B12096.99;40908 B12096.143;41114 B12096.101;41114 B12096.102;41457 B12096.1\
    03;41484 B12096.145;41825 B12096.105;41825 B12096.106;41903 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10192 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-490843) 33554432, degreeTerms% "10192 1;10195 \
    -1;19567 -1;20353 -1;21158 -1;21253 -1;28415 -1;28901 -1;31503 -1;31619 -1;29157 -1;29896 -1;3\
    3501 -2;33814 -2;37370 -1;37481 -1;39582 -2;39778 -2;32314 -1;32511 -1;38585 -1;38707 -1;4105\
    4 -1;41114 -1;41400 -1;41457 -1;41720 -1;41825 -1;41863 -1;41903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10195 B12096.139;19567 B12096.108;20353 B12096.77;21158 B12096.109;21253 B12096.79;28415 \
      B12096.110;28901 B12096.81;31503 B12096.111;31619 B12096.83;29157 B12096.112;29896 B1209\
      6.141;33501 B12096.113;33814 B12096.87;37370 B12096.114;37481 B12096.89;39582 B12096.115\
      \x3b39778 B12096.91;32314 B12096.116;32511 B12096.93;33501 B12096.117;33814 B12096.95;38\
      585 B12096.118;38707 B12096.97;39582 B12096.119;39778 B12096.99;41054 B12096.120;41114 B\
      12096.101;41400 B12096.121;41457 B12096.103;41720 B12096.122;41825 B12096.105;41863 B120\
      96.123;41903 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10192 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-490843) 33554432, degreeTerms% "10192 1;10195 \
    -1;19567 -1;20353 -1;21158 -1;21253 -1;28415 -1;28901 -1;31503 -1;31619 -1;32314 -1;32511 -1;3\
    3501 -2;33814 -2;38585 -1;38707 -1;39582 -2;39778 -2;29157 -1;29896 -1;37370 -1;37481 -1;4105\
    4 -1;41114 -1;41400 -1;41457 -1;41720 -1;41825 -1;41863 -1;41903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10195 B12096.139;19567 B12096.108;20353 B12096.77;21158 B12096.109;21253 B12096.79;28415 \
      B12096.110;28901 B12096.81;31503 B12096.111;31619 B12096.83;29157 B12096.112;29896 B1209\
      6.141;33501 B12096.113;33814 B12096.87;37370 B12096.114;37481 B12096.89;39582 B12096.115\
      \x3b39778 B12096.91;32314 B12096.116;32511 B12096.93;33501 B12096.117;33814 B12096.95;38\
      585 B12096.118;38707 B12096.97;39582 B12096.119;39778 B12096.99;41054 B12096.120;41114 B\
      12096.101;41400 B12096.121;41457 B12096.103;41720 B12096.122;41825 B12096.105;41863 B120\
      96.123;41903 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10192 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1140975) 67108864, degreeTerms% "10192 1;1\
    0194 -1;24244 -1;25047 -1;28415 -2;28901 -2;31503 -1;31619 -1;32720 -2;35126 -2;37370 -2;3\
    7481 -2;38585 -2;38707 -2;39582 -2;39778 -2;41157 -1;41484 -1;41720 -2;41825 -2;41863 -1;4\
    1903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10194 B12096.139;24244 B12096.132;25047 B12096.80;28415 B12096.110;28901 B12096.81;28415 B1209\
    6.125;28901 B12096.82;31503 B12096.111;31619 B12096.83;32720 B12096.133;35126 B12096.88;37370 \
    B12096.114;37481 B12096.89;38585 B12096.127;38707 B12096.90;39582 B12096.115;39778 B12096.91;3\
    2720 B12096.134;35126 B12096.96;38585 B12096.118;38707 B12096.97;37370 B12096.129;37481 B12096\
    .142;39582 B12096.119;39778 B12096.99;41157 B12096.135;41484 B12096.145;41720 B12096.122;4182\
    5 B12096.105;41720 B12096.131;41825 B12096.106;41863 B12096.123;41903 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10192 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1208439) 67108864, degreeTerms% "10192 1;1\
    0193 -1;26593 -1;27721 -1;29157 -1;29896 -1;32314 -1;32511 -1;33501 -1;33814 -1;32720 -1;3\
    5126 -1;37370 -1;37481 -1;38585 -1;38707 -1;39582 -1;39778 -1;38831 -1;40908 -1;41054 -2;4\
    1114 -2;41400 -1;41457 -1;41157 -1;41484 -1;41720 -2;41825 -2;41863 -1;41903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10193 B12096.139;26593 B12096.136;27721 B12096.84;29157 B12096.112;29896 B12096.141;3231\
      4 B12096.126;32511 B12096.86;33501 B12096.113;33814 B12096.87;32720 B12096.133;35126 B12\
      096.88;37370 B12096.114;37481 B12096.89;38585 B12096.127;38707 B12096.90;39582 B12096.11\
      5;39778 B12096.91;38831 B12096.137;40908 B12096.143;41054 B12096.120;41114 B12096.101;41\
      054 B12096.130;41114 B12096.102;41400 B12096.121;41457 B12096.103;41157 B12096.135;4148\
      4 B12096.145;41720 B12096.122;41825 B12096.105;41720 B12096.131;41825 B12096.106;41863 B\
      12096.123;41903 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10192 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1208439) 67108864, degreeTerms% "10192 1;1\
    0193 -1;26593 -1;27721 -1;32314 -1;32511 -1;29157 -1;29896 -1;33501 -1;33814 -1;32720 -1;3\
    5126 -1;38585 -1;38707 -1;37370 -1;37481 -1;39582 -1;39778 -1;38831 -1;40908 -1;41054 -2;4\
    1114 -2;41400 -1;41457 -1;41157 -1;41484 -1;41720 -2;41825 -2;41863 -1;41903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10193 B12096.139;26593 B12096.136;27721 B12096.84;29157 B12096.112;29896 B12096.141;3231\
      4 B12096.126;32511 B12096.86;33501 B12096.113;33814 B12096.87;32720 B12096.133;35126 B12\
      096.88;37370 B12096.114;37481 B12096.89;38585 B12096.127;38707 B12096.90;39582 B12096.11\
      5;39778 B12096.91;38831 B12096.137;40908 B12096.143;41054 B12096.120;41114 B12096.101;41\
      054 B12096.130;41114 B12096.102;41400 B12096.121;41457 B12096.103;41157 B12096.135;4148\
      4 B12096.145;41720 B12096.122;41825 B12096.105;41720 B12096.131;41825 B12096.106;41863 B\
      12096.123;41903 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10197 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1873629) 33554432, degreeTerms% "10197 1;1\
    0203 -1;18371 -1;20354 -1;20357 -1;21255 -1;25050 -1;28902 -1;28910 -1;31621 -1;27719 -1;2\
    9894 -1;32510 -1;33813 -1;35127 -1;37483 -1;38708 -1;39779 -1;27724 -1;32515 -1;29899 -1;3\
    3819 -1;35133 -1;38711 -1;37486 -1;39784 -1;40910 -1;41113 -1;41118 -1;41458 -1;41486 -1;4\
    1826 -1;41828 -1;41904 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "10203 B12096.75;18371 B12096.76;20354 B12096.77;20357 B12096.78;21255 B12096.79;25050 B12096.8\
    0;28902 B12096.81;28910 B12096.82;31621 B12096.83;27719 B12096.84;29894 B12096.141;32510 B1209\
    6.86;33813 B12096.87;35127 B12096.88;37483 B12096.89;38708 B12096.90;39779 B12096.91;27724 B12\
    096.92;32515 B12096.93;29899 B12096.94;33819 B12096.95;35133 B12096.96;38711 B12096.97;37486 B\
    12096.142;39784 B12096.99;40910 B12096.143;41113 B12096.101;41118 B12096.102;41458 B12096.103;\
    41486 B12096.145;41826 B12096.105;41828 B12096.106;41904 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12272
end
end
