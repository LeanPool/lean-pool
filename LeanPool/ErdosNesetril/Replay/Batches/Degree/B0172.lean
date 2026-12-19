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
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows10368
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows11136
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0172 -/
section
/- ENReplay.Batches.Degree.B0172 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11008


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03219 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3590935) 67108864, degreeTerms% "03219 1;03226 \
    -1;06795 -1;12964 -1;10721 -2;14860 -2;14007 -1;15507 -1;08109 -1;14494 -1;11578 -2;15199 -2;1\
    4375 -1;15678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03226 B10944.124;06795 B10944.154;08109 B10944.151;10721 B10944.144;11578 B10944.145;10721 B10\
    944.155;11578 B10944.153;14007 B10944.148;14375 B10944.149;12964 B10944.127;14494 B10944.128;1\
    4860 B10944.131;15199 B10944.132;14860 B10944.135;15199 B10944.136;15507 B10944.139;15678 B109\
    44.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-377031) 8388608, degreeTerms% "09088 1;0909\
    3 -1;17851 -1;19726 -2;21026 -1;22916 -1;27052 -2;31150 -1;22924 -1;27063 -2;31159 -1;3045\
    6 -1;36863 -2;38034 -1;34784 -1;35265 -2;36011 -1;38455 -1;39201 -2;39953 -1;38463 -1;3921\
    2 -2;39962 -1;40346 -1;40445 -2;40535 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09093 B10944.156;17851 B10944.157;19726 B10944.158;19726 B10944.159;21026 B10944.160;22916 B10\
    944.161;27052 B10944.162;27052 B10944.163;31150 B10944.164;22924 B10944.165;27063 B10944.166;2\
    7063 B10944.167;31159 B10944.168;30456 B10944.169;36863 B10944.170;36863 B10944.171;38034 B109\
    44.172;34784 B10944.173;35265 B10944.174;35265 B10944.175;36011 B10944.176;38455 B10944.177;39\
    201 B10944.178;39201 B10944.179;39953 B10944.180;38463 B10944.181;39212 B10944.182;39212 B1094\
    4.183;39962 B10944.184;40346 B10944.185;40445 B10944.186;40445 B10944.187;40535 B10944.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (405809) 33554432, degreeTerms% "09088 1;0909\
    2 -1;18877 -1;19726 -1;20931 -1;21026 -1;26597 -1;27052 -1;30975 -1;31150 -1;26607 -1;2706\
    3 -1;30983 -1;31159 -1;35146 -1;36863 -1;38010 -1;38034 -1;34952 -1;35265 -1;35887 -1;3601\
    1 -1;39123 -1;39201 -1;39892 -1;39953 -1;39134 -1;39212 -1;39901 -1;39962 -1;40390 -1;4044\
    5 -1;40489 -1;40535 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09092 B10944.189;18877 B10944.190;19726 B10944.158;20931 B10944.191;21026 B10944.160;26597 B10\
    944.192;27052 B10944.162;30975 B10944.193;31150 B10944.164;26607 B10944.194;27063 B10944.166;3\
    0983 B10944.195;31159 B10944.168;35146 B10944.196;36863 B10944.170;38010 B10944.197;38034 B109\
    44.172;34952 B10944.198;35265 B10944.174;35887 B10944.199;36011 B10944.176;39123 B10944.200;39\
    201 B10944.178;39892 B10944.201;39953 B10944.180;39134 B10944.202;39212 B10944.182;39901 B1094\
    4.203;39962 B10944.184;40390 B10944.204;40445 B10944.186;40489 B10944.205;40535 B10944.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (405809) 33554432, degreeTerms% "09088 1;0909\
    2 -1;18877 -1;19726 -1;20931 -1;21026 -1;26597 -1;27052 -1;30975 -1;31150 -1;26607 -1;2706\
    3 -1;30983 -1;31159 -1;35146 -1;36863 -1;38010 -1;38034 -1;34952 -1;35265 -1;35887 -1;3601\
    1 -1;39123 -1;39201 -1;39892 -1;39953 -1;39134 -1;39212 -1;39901 -1;39962 -1;40390 -1;4044\
    5 -1;40489 -1;40535 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-177617) 33554432, degreeTerms% "09088 1;09091 -\
    1;21927 -1;22916 -1;26597 -2;27052 -2;30975 -1;31150 -1;25310 -1;30456 -1;35146 -2;36863 -2;38\
    010 -1;38034 -1;32341 -1;38455 -1;39123 -2;39201 -2;39892 -1;39953 -1;35463 -1;40346 -1;40390 \
    -2;40445 -2;40489 -1;40535 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09091 B10944.156;21927 B10944.206;22916 B10944.161;26597 B10944.192;27052 B10944.162;26597 B10\
    944.207;27052 B10944.163;30975 B10944.193;31150 B10944.164;25310 B10944.208;30456 B10944.169;3\
    5146 B10944.196;36863 B10944.170;35146 B10944.209;36863 B10944.171;38010 B10944.197;38034 B109\
    44.172;32341 B10944.210;38455 B10944.177;39123 B10944.200;39201 B10944.178;39123 B10944.211;39\
    201 B10944.179;39892 B10944.201;39953 B10944.180;35463 B10944.212;40346 B10944.185;40390 B1094\
    4.204;40445 B10944.186;40390 B10944.213;40445 B10944.187;40489 B10944.205;40535 B10944.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-91471) 4194304, degreeTerms% "09088 1;0909\
    0 -1;21947 -1;22924 -1;26607 -2;27063 -2;30983 -1;31159 -1;25310 -1;30456 -1;35146 -2;3686\
    3 -2;38010 -1;38034 -1;32367 -1;38463 -1;39134 -2;39212 -2;39901 -1;39962 -1;35463 -1;4034\
    6 -1;40390 -2;40445 -2;40489 -1;40535 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09090 B10944.156;21947 B10944.214;22924 B10944.165;26607 B10944.194;27063 B10944.166;26607 B10\
    944.215;27063 B10944.167;30983 B10944.195;31159 B10944.168;25310 B10944.208;30456 B10944.169;3\
    5146 B10944.196;36863 B10944.170;35146 B10944.209;36863 B10944.171;38010 B10944.197;38034 B109\
    44.172;32367 B10944.216;38463 B10944.181;39134 B10944.202;39212 B10944.182;39134 B10944.217;39\
    212 B10944.183;39901 B10944.203;39962 B10944.184;35463 B10944.212;40346 B10944.185;40390 B1094\
    4.204;40445 B10944.186;40390 B10944.213;40445 B10944.187;40489 B10944.205;40535 B10944.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09088 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-73599) 67108864, degreeTerms% "09088 1;0908\
    9 -1;30413 -1;34784 -1;34952 -2;35265 -2;35887 -1;36011 -1;32341 -1;38455 -1;39123 -2;3920\
    1 -2;39892 -1;39953 -1;32367 -1;38463 -1;39134 -2;39212 -2;39901 -1;39962 -1;35463 -1;4034\
    6 -1;40390 -2;40445 -2;40489 -1;40535 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09089 B10944.156;30413 B10944.218;34784 B10944.173;34952 B10944.198;35265 B10944.174;34952 B10\
    944.219;35265 B10944.175;35887 B10944.199;36011 B10944.176;32341 B10944.210;38455 B10944.177;3\
    9123 B10944.200;39201 B10944.178;39123 B10944.211;39201 B10944.179;39892 B10944.201;39953 B109\
    44.180;32367 B10944.216;38463 B10944.181;39134 B10944.202;39212 B10944.182;39134 B10944.217;39\
    212 B10944.183;39901 B10944.203;39962 B10944.184;35463 B10944.212;40346 B10944.185;40390 B1094\
    4.204;40445 B10944.186;40390 B10944.213;40445 B10944.187;40489 B10944.205;40535 B10944.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03235 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-472553) 33554432, degreeTerms% "03235 1;03236 -\
    1;09098 -1;11207 -2;11830 -1;12853 -2;14762 -4;15501 -2;14510 -1;15211 -2;15684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03236 B10944.124;09098 B10944.125;12853 B10944.126;12853 B10944.127;14510 B10944.128;11207 B10\
    944.129;14762 B10944.130;14762 B10944.131;15211 B10944.132;11207 B10944.133;14762 B10944.134;1\
    4762 B10944.135;15211 B10944.136;11830 B10944.137;15501 B10944.138;15501 B10944.139;15684 B109\
    44.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03235 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-195653) 33554432, degreeTerms% "03235 1;03238 -\
    1;08474 -1;11207 -1;11074 -1;11830 -1;10574 -2;14762 -2;13947 -2;15501 -2;11584 -1;15211 -1;14\
    380 -1;15684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03238 B10944.141;08474 B10944.142;10574 B10944.143;10574 B10944.144;11584 B10944.145;11074 B10\
    944.146;13947 B10944.147;13947 B10944.148;14380 B10944.149;11207 B10944.129;14762 B10944.130;1\
    4762 B10944.131;15211 B10944.132;11830 B10944.137;15501 B10944.138;15501 B10944.139;15684 B109\
    44.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-195653) 33554432, degreeTerms% "03235 1;03238 -\
    1;08474 -1;11207 -1;11074 -1;11830 -1;10574 -2;14762 -2;13947 -2;15501 -2;11584 -1;15211 -1;14\
    380 -1;15684 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03235 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1028043) 33554432, degreeTerms% "03235 1;0\
    3242 -1;06731 -1;12853 -1;10574 -2;14762 -2;13947 -1;15501 -1;08120 -1;14510 -1;11584 -2;1\
    5211 -2;14380 -1;15684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03242 B10944.220;06731 B10944.150;08120 B10944.151;10574 B10944.143;11584 B10944.145;10574 B10\
    944.152;11584 B10944.153;13947 B10944.147;14380 B10944.149;12853 B10944.126;14510 B10944.128;1\
    4762 B10944.130;15211 B10944.132;14762 B10944.134;15211 B10944.136;15501 B10944.138;15684 B109\
    44.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1028043) 33554432, degreeTerms% "03235 1;0\
    3242 -1;06731 -1;12853 -1;10574 -2;14762 -2;13947 -1;15501 -1;08120 -1;14510 -1;11584 -2;1\
    5211 -2;14380 -1;15684 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-91557) 16777216, degreeTerms% "09094 1;09098 -\
    1;17852 -1;19727 -2;21027 -1;22917 -2;27053 -4;31152 -2;30457 -1;36864 -2;38035 -1;34785 -1;35\
    266 -2;36012 -1;38456 -2;39202 -4;39954 -2;40347 -1;40446 -2;40536 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09098 B10944.156;17852 B10944.157;19727 B10944.158;19727 B10944.159;21027 B10944.160;22917 B10\
    944.161;27053 B10944.162;27053 B10944.163;31152 B10944.164;22917 B10944.165;27053 B10944.166;2\
    7053 B10944.167;31152 B10944.168;30457 B10944.169;36864 B10944.170;36864 B10944.171;38035 B109\
    44.172;34785 B10944.173;35266 B10944.174;35266 B10944.175;36012 B10944.176;38456 B10944.177;39\
    202 B10944.178;39202 B10944.179;39954 B10944.180;38456 B10944.181;39202 B10944.182;39202 B1094\
    4.183;39954 B10944.184;40347 B10944.185;40446 B10944.186;40446 B10944.187;40536 B10944.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1087905) 67108864, degreeTerms% "09094 1;0\
    9097 -1;18878 -1;19727 -1;20932 -1;21027 -1;26598 -2;27053 -2;30976 -2;31152 -2;35148 -1;3\
    6864 -1;38011 -1;38035 -1;34953 -1;35266 -1;35888 -1;36012 -1;39124 -2;39202 -2;39893 -2;3\
    9954 -2;40391 -1;40446 -1;40490 -1;40536 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09097 B10944.189;18878 B10944.190;19727 B10944.158;20932 B10944.191;21027 B10944.160;26598 B10\
    944.192;27053 B10944.162;30976 B10944.193;31152 B10944.164;26598 B10944.194;27053 B10944.166;3\
    0976 B10944.195;31152 B10944.168;35148 B10944.196;36864 B10944.170;38011 B10944.197;38035 B109\
    44.172;34953 B10944.198;35266 B10944.174;35888 B10944.199;36012 B10944.176;39124 B10944.200;39\
    202 B10944.178;39893 B10944.201;39954 B10944.180;39124 B10944.202;39202 B10944.182;39893 B1094\
    4.203;39954 B10944.184;40391 B10944.204;40446 B10944.186;40490 B10944.205;40536 B10944.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1087905) 67108864, degreeTerms% "09094 1;0\
    9097 -1;18878 -1;19727 -1;20932 -1;21027 -1;26598 -2;27053 -2;30976 -2;31152 -2;35148 -1;3\
    6864 -1;38011 -1;38035 -1;34953 -1;35266 -1;35888 -1;36012 -1;39124 -2;39202 -2;39893 -2;3\
    9954 -2;40391 -1;40446 -1;40490 -1;40536 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-732925) 67108864, degreeTerms% "09094 1;09096 \
    -1;21930 -1;22917 -1;26598 -2;27053 -2;30976 -1;31152 -1;25313 -1;30457 -1;35148 -2;36864 -2;3\
    8011 -1;38035 -1;32346 -1;38456 -1;39124 -2;39202 -2;39893 -1;39954 -1;35465 -1;40347 -1;4039\
    1 -2;40446 -2;40490 -1;40536 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09096 B10944.221;21930 B10944.206;22917 B10944.161;26598 B10944.192;27053 B10944.162;26598 B10\
    944.207;27053 B10944.163;30976 B10944.193;31152 B10944.164;25313 B10944.208;30457 B10944.169;3\
    5148 B10944.196;36864 B10944.170;35148 B10944.209;36864 B10944.171;38011 B10944.197;38035 B109\
    44.172;32346 B10944.210;38456 B10944.177;39124 B10944.200;39202 B10944.178;39124 B10944.211;39\
    202 B10944.179;39893 B10944.201;39954 B10944.180;35465 B10944.212;40347 B10944.185;40391 B1094\
    4.204;40446 B10944.186;40391 B10944.213;40446 B10944.187;40490 B10944.205;40536 B10944.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11024


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-732925) 67108864, degreeTerms% "09094 1;09096 -\
    1;21930 -1;22917 -1;26598 -2;27053 -2;30976 -1;31152 -1;25313 -1;30457 -1;35148 -2;36864 -2;38\
    011 -1;38035 -1;32346 -1;38456 -1;39124 -2;39202 -2;39893 -1;39954 -1;35465 -1;40347 -1;40391 \
    -2;40446 -2;40490 -1;40536 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09096 B10944.221;21930 B10944.206;22917 B10944.161;26598 B10944.192;27053 B10944.162;26598 B10\
    944.207;27053 B10944.163;30976 B10944.193;31152 B10944.164;25313 B10944.208;30457 B10944.169;3\
    5148 B10944.196;36864 B10944.170;35148 B10944.209;36864 B10944.171;38011 B10944.197;38035 B109\
    44.172;32346 B10944.210;38456 B10944.177;39124 B10944.200;39202 B10944.178;39124 B10944.211;39\
    202 B10944.179;39893 B10944.201;39954 B10944.180;35465 B10944.212;40347 B10944.185;40391 B1094\
    4.204;40446 B10944.186;40391 B10944.213;40446 B10944.187;40490 B10944.205;40536 B10944.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09094 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1084199) 67108864, degreeTerms% "09094 1;09095 \
    -1;30414 -1;34785 -1;34953 -2;35266 -2;35888 -1;36012 -1;32346 -2;38456 -2;39124 -4;39202 -4;3\
    9893 -2;39954 -2;35465 -1;40347 -1;40391 -2;40446 -2;40490 -1;40536 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09095 B10944.156;30414 B10944.218;34785 B10944.173;34953 B10944.198;35266 B10944.174;34953 B10\
    944.219;35266 B10944.175;35888 B10944.199;36012 B10944.176;32346 B10944.210;38456 B10944.177;3\
    9124 B10944.200;39202 B10944.178;39124 B10944.211;39202 B10944.179;39893 B10944.201;39954 B109\
    44.180;32346 B10944.216;38456 B10944.181;39124 B10944.202;39202 B10944.182;39124 B10944.217;39\
    202 B10944.183;39893 B10944.203;39954 B10944.184;35465 B10944.212;40347 B10944.185;40391 B1094\
    4.204;40446 B10944.186;40391 B10944.213;40446 B10944.187;40490 B10944.205;40536 B10944.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-238251) 16777216, degreeTerms% "09099 1;09104 -\
    1;17853 -1;19729 -2;21028 -1;22919 -1;27055 -2;31153 -1;22926 -1;27065 -2;31160 -1;30459 -1;36\
    866 -2;38036 -1;34780 -1;35259 -2;36006 -1;38457 -1;39203 -2;39955 -1;38464 -1;39213 -2;39963 \
    -1;40348 -1;40447 -2;40537 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09104 B10944.156;17853 B10944.157;19729 B10944.158;19729 B10944.159;21028 B10944.160;22919 B10\
    944.161;27055 B10944.162;27055 B10944.163;31153 B10944.164;22926 B10944.165;27065 B10944.166;2\
    7065 B10944.167;31160 B10944.168;30459 B10944.169;36866 B10944.170;36866 B10944.171;38036 B109\
    44.172;34780 B10944.173;35259 B10944.174;35259 B10944.175;36006 B10944.176;38457 B10944.177;39\
    203 B10944.178;39203 B10944.179;39955 B10944.180;38464 B10944.181;39213 B10944.182;39213 B1094\
    4.183;39963 B10944.184;40348 B10944.185;40447 B10944.186;40447 B10944.187;40537 B10944.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1214299) 67108864, degreeTerms% "09099 1;09\
    103 -1;18879 -1;19729 -1;20933 -1;21028 -1;26599 -1;27055 -1;30977 -1;31153 -1;26608 -1;27\
    065 -1;30984 -1;31160 -1;35151 -1;36866 -1;38012 -1;38036 -1;34949 -1;35259 -1;35882 -1;36\
    006 -1;39125 -1;39203 -1;39894 -1;39955 -1;39135 -1;39213 -1;39902 -1;39963 -1;40392 -1;40\
    447 -1;40491 -1;40537 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09103 B10944.189;18879 B10944.190;19729 B10944.158;20933 B10944.191;21028 B10944.160;26599 B10\
    944.192;27055 B10944.162;30977 B10944.193;31153 B10944.164;26608 B10944.194;27065 B10944.166;3\
    0984 B10944.195;31160 B10944.168;35151 B10944.196;36866 B10944.170;38012 B10944.197;38036 B109\
    44.172;34949 B10944.198;35259 B10944.174;35882 B10944.199;36006 B10944.176;39125 B10944.200;39\
    203 B10944.178;39894 B10944.201;39955 B10944.180;39135 B10944.202;39213 B10944.182;39902 B1094\
    4.203;39963 B10944.184;40392 B10944.204;40447 B10944.186;40491 B10944.205;40537 B10944.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1214299) 67108864, degreeTerms% "09099 1;09\
    103 -1;18879 -1;19729 -1;20933 -1;21028 -1;26599 -1;27055 -1;30977 -1;31153 -1;26608 -1;27\
    065 -1;30984 -1;31160 -1;35151 -1;36866 -1;38012 -1;38036 -1;34949 -1;35259 -1;35882 -1;36\
    006 -1;39125 -1;39203 -1;39894 -1;39955 -1;39135 -1;39213 -1;39902 -1;39963 -1;40392 -1;40\
    447 -1;40491 -1;40537 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1063211) 16777216, degreeTerms% "09099 1;09102 \
    -1;21931 -1;22919 -1;26599 -2;27055 -2;30977 -1;31153 -1;25316 -1;30459 -1;35151 -2;36866 -2;3\
    8012 -1;38036 -1;32343 -1;38457 -1;39125 -2;39203 -2;39894 -1;39955 -1;35467 -1;40348 -1;4039\
    2 -2;40447 -2;40491 -1;40537 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09102 B10944.156;21931 B10944.206;22919 B10944.161;26599 B10944.192;27055 B10944.162;26599 B10\
    944.207;27055 B10944.163;30977 B10944.193;31153 B10944.164;25316 B10944.208;30459 B10944.169;3\
    5151 B10944.196;36866 B10944.170;35151 B10944.209;36866 B10944.171;38012 B10944.197;38036 B109\
    44.172;32343 B10944.210;38457 B10944.177;39125 B10944.200;39203 B10944.178;39125 B10944.211;39\
    203 B10944.179;39894 B10944.201;39955 B10944.180;35467 B10944.212;40348 B10944.185;40392 B1094\
    4.204;40447 B10944.186;40392 B10944.213;40447 B10944.187;40491 B10944.205;40537 B10944.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-670805) 33554432, degreeTerms% "09099 1;09101 -\
    1;21948 -1;22926 -1;26608 -2;27065 -2;30984 -1;31160 -1;25316 -1;30459 -1;35151 -2;36866 -2;38\
    012 -1;38036 -1;32357 -1;38464 -1;39135 -2;39213 -2;39902 -1;39963 -1;35467 -1;40348 -1;40392 \
    -2;40447 -2;40491 -1;40537 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09101 B10944.156;21948 B10944.214;22926 B10944.165;26608 B10944.194;27065 B10944.166;26608 B10\
    944.215;27065 B10944.167;30984 B10944.195;31160 B10944.168;25316 B10944.208;30459 B10944.169;3\
    5151 B10944.196;36866 B10944.170;35151 B10944.209;36866 B10944.171;38012 B10944.197;38036 B109\
    44.172;32357 B10944.216;38464 B10944.181;39135 B10944.202;39213 B10944.182;39135 B10944.217;39\
    213 B10944.183;39902 B10944.203;39963 B10944.184;35467 B10944.212;40348 B10944.185;40392 B1094\
    4.204;40447 B10944.186;40392 B10944.213;40447 B10944.187;40491 B10944.205;40537 B10944.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09099 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-16189) 524288, degreeTerms% "09099 1;09100 \
    -1;30400 -1;34780 -1;34949 -2;35259 -2;35882 -1;36006 -1;32343 -1;38457 -1;39125 -2;39203 \
    -2;39894 -1;39955 -1;32357 -1;38464 -1;39135 -2;39213 -2;39902 -1;39963 -1;35467 -1;40348 \
    -1;40392 -2;40447 -2;40491 -1;40537 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09100 B10944.156;30400 B10944.218;34780 B10944.173;34949 B10944.198;35259 B10944.174;34949 B10\
    944.219;35259 B10944.175;35882 B10944.199;36006 B10944.176;32343 B10944.210;38457 B10944.177;3\
    9125 B10944.200;39203 B10944.178;39125 B10944.211;39203 B10944.179;39894 B10944.201;39955 B109\
    44.180;32357 B10944.216;38464 B10944.181;39135 B10944.202;39213 B10944.182;39135 B10944.217;39\
    213 B10944.183;39902 B10944.203;39963 B10944.184;35467 B10944.212;40348 B10944.185;40392 B1094\
    4.204;40447 B10944.186;40392 B10944.213;40447 B10944.187;40491 B10944.205;40537 B10944.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03247 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1520953) 67108864, degreeTerms% "03247 1;03248 \
    -1;09110 -1;11100 -2;11785 -1;12872 -1;14755 -2;15444 -1;12983 -1;14809 -2;15449 -1;14529 -1;1\
    5228 -2;15689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03248 B10944.124;09110 B10944.125;12872 B10944.126;12983 B10944.127;14529 B10944.128;11100 B10\
    944.129;14755 B10944.130;14809 B10944.222;15228 B10944.132;11100 B10944.133;14755 B10944.134;1\
    4809 B10944.223;15228 B10944.136;11785 B10944.137;15444 B10944.224;15449 B10944.225;15689 B109\
    44.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03247 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-581) 8388608, degreeTerms% "03247 1;03250 -1;08\
    413 -1;11100 -1;10993 -1;11785 -1;10553 -1;14755 -1;13953 -1;15444 -1;10679 -1;14809 -1;14013 \
    -1;15449 -1;11589 -1;15228 -1;14384 -1;15689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03250 B10944.141;08413 B10944.142;10553 B10944.143;10679 B10944.144;11589 B10944.145;10993 B10\
    944.146;13953 B10944.147;14013 B10944.148;14384 B10944.149;11100 B10944.129;14755 B10944.130;1\
    4809 B10944.222;15228 B10944.132;11785 B10944.137;15444 B10944.224;15449 B10944.225;15689 B109\
    44.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-581) 8388608, degreeTerms% "03247 1;03250 -1;0\
    8413 -1;11100 -1;10993 -1;11785 -1;10553 -1;14755 -1;13953 -1;15444 -1;10679 -1;14809 -1;1401\
    3 -1;15449 -1;11589 -1;15228 -1;14384 -1;15689 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03247 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2707189) 67108864, degreeTerms% "03247 1;0\
    3258 -1;06737 -1;12872 -1;10553 -2;14755 -2;13953 -1;15444 -1;08129 -1;14529 -1;11589 -2;1\
    5228 -2;14384 -1;15689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03258 B10944.124;06737 B10944.150;08129 B10944.151;10553 B10944.143;11589 B10944.145;10553 B10\
    944.152;11589 B10944.153;13953 B10944.147;14384 B10944.149;12872 B10944.126;14529 B10944.128;1\
    4755 B10944.130;15228 B10944.132;14755 B10944.134;15228 B10944.136;15444 B10944.224;15689 B109\
    44.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03247 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-709749) 33554432, degreeTerms% "03247 1;03254 \
    -1;06801 -1;12983 -1;10679 -2;14809 -2;14013 -1;15449 -1;08129 -1;14529 -1;11589 -2;15228 -2;1\
    4384 -1;15689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03254 B10944.124;06801 B10944.154;08129 B10944.151;10679 B10944.144;11589 B10944.145;10679 B10\
    944.155;11589 B10944.153;14013 B10944.148;14384 B10944.149;12983 B10944.127;14529 B10944.128;1\
    4809 B10944.222;15228 B10944.132;14809 B10944.223;15228 B10944.136;15449 B10944.225;15689 B109\
    44.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-68859) 8388608, degreeTerms% "09105 1;0911\
    0 -1;17854 -1;19730 -2;21029 -1;22922 -1;27057 -2;31154 -1;22929 -1;27067 -2;31161 -1;3046\
    4 -1;36870 -2;38040 -1;34786 -1;35267 -2;36013 -1;38460 -1;39207 -2;39959 -1;38467 -1;3921\
    7 -2;39967 -1;40352 -1;40448 -2;40538 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09110 B10944.156;17854 B10944.157;19730 B10944.158;19730 B10944.159;21029 B10944.160;22922 B10\
    944.161;27057 B10944.162;27057 B10944.163;31154 B10944.164;22929 B10944.165;27067 B10944.166;2\
    7067 B10944.167;31161 B10944.168;30464 B10944.169;36870 B10944.170;36870 B10944.171;38040 B109\
    44.172;34786 B10944.173;35267 B10944.174;35267 B10944.175;36013 B10944.176;38460 B10944.177;39\
    207 B10944.178;39207 B10944.179;39959 B10944.180;38467 B10944.181;39217 B10944.182;39217 B1094\
    4.183;39967 B10944.184;40352 B10944.185;40448 B10944.186;40448 B10944.187;40538 B10944.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-724165) 67108864, degreeTerms% "09105 1;09\
    109 -1;18862 -1;19730 -1;20934 -1;21029 -1;26601 -1;27057 -1;30978 -1;31154 -1;26610 -1;27\
    067 -1;30985 -1;31161 -1;35150 -1;36870 -1;38013 -1;38040 -1;34931 -1;35267 -1;35889 -1;36\
    013 -1;39129 -1;39207 -1;39898 -1;39959 -1;39139 -1;39217 -1;39906 -1;39967 -1;40393 -1;40\
    448 -1;40492 -1;40538 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09109 B10944.189;18862 B10944.190;19730 B10944.158;20934 B10944.191;21029 B10944.160;26601 B10\
    944.192;27057 B10944.162;30978 B10944.193;31154 B10944.164;26610 B10944.194;27067 B10944.166;3\
    0985 B10944.195;31161 B10944.168;35150 B10944.196;36870 B10944.170;38013 B10944.197;38040 B109\
    44.172;34931 B10944.198;35267 B10944.174;35889 B10944.199;36013 B10944.176;39129 B10944.200;39\
    207 B10944.178;39898 B10944.201;39959 B10944.180;39139 B10944.202;39217 B10944.182;39906 B1094\
    4.203;39967 B10944.184;40393 B10944.204;40448 B10944.186;40492 B10944.205;40538 B10944.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-724165) 67108864, degreeTerms% "09105 1;09\
    109 -1;18862 -1;19730 -1;20934 -1;21029 -1;26601 -1;27057 -1;30978 -1;31154 -1;26610 -1;27\
    067 -1;30985 -1;31161 -1;35150 -1;36870 -1;38013 -1;38040 -1;34931 -1;35267 -1;35889 -1;36\
    013 -1;39129 -1;39207 -1;39898 -1;39959 -1;39139 -1;39217 -1;39906 -1;39967 -1;40393 -1;40\
    448 -1;40492 -1;40538 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows11024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11040


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1564115) 67108864, degreeTerms% "09105 1;09108 \
    -1;21933 -1;22922 -1;26601 -2;27057 -2;30978 -1;31154 -1;25317 -1;30464 -1;35150 -2;36870 -2;3\
    8013 -1;38040 -1;32347 -1;38460 -1;39129 -2;39207 -2;39898 -1;39959 -1;35469 -1;40352 -1;4039\
    3 -2;40448 -2;40492 -1;40538 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09108 B10944.156;21933 B10944.206;22922 B10944.161;26601 B10944.192;27057 B10944.162;26601 B10\
    944.207;27057 B10944.163;30978 B10944.193;31154 B10944.164;25317 B10944.208;30464 B10944.169;3\
    5150 B10944.196;36870 B10944.170;35150 B10944.209;36870 B10944.171;38013 B10944.197;38040 B109\
    44.172;32347 B10944.210;38460 B10944.177;39129 B10944.200;39207 B10944.178;39129 B10944.211;39\
    207 B10944.179;39898 B10944.201;39959 B10944.180;35469 B10944.212;40352 B10944.185;40393 B1094\
    4.204;40448 B10944.186;40393 B10944.213;40448 B10944.187;40492 B10944.205;40538 B10944.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-401377) 33554432, degreeTerms% "09105 1;09107 -\
    1;21950 -1;22929 -1;26610 -2;27067 -2;30985 -1;31161 -1;25317 -1;30464 -1;35150 -2;36870 -2;38\
    013 -1;38040 -1;32368 -1;38467 -1;39139 -2;39217 -2;39906 -1;39967 -1;35469 -1;40352 -1;40393 \
    -2;40448 -2;40492 -1;40538 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09107 B10944.156;21950 B10944.214;22929 B10944.165;26610 B10944.194;27067 B10944.166;26610 B10\
    944.215;27067 B10944.167;30985 B10944.195;31161 B10944.168;25317 B10944.208;30464 B10944.169;3\
    5150 B10944.196;36870 B10944.170;35150 B10944.209;36870 B10944.171;38013 B10944.197;38040 B109\
    44.172;32368 B10944.216;38467 B10944.181;39139 B10944.202;39217 B10944.182;39139 B10944.217;39\
    217 B10944.183;39906 B10944.203;39967 B10944.184;35469 B10944.212;40352 B10944.185;40393 B1094\
    4.204;40448 B10944.186;40393 B10944.213;40448 B10944.187;40492 B10944.205;40538 B10944.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09105 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3832675) 67108864, degreeTerms% "09105 1;09106 \
    -1;30415 -1;34786 -1;34931 -2;35267 -2;35889 -1;36013 -1;32347 -1;38460 -1;39129 -2;39207 -2;3\
    9898 -1;39959 -1;32368 -1;38467 -1;39139 -2;39217 -2;39906 -1;39967 -1;35469 -1;40352 -1;4039\
    3 -2;40448 -2;40492 -1;40538 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09106 B10944.156;30415 B10944.218;34786 B10944.173;34931 B10944.198;35267 B10944.174;34931 B10\
    944.219;35267 B10944.175;35889 B10944.199;36013 B10944.176;32347 B10944.210;38460 B10944.177;3\
    9129 B10944.200;39207 B10944.178;39129 B10944.211;39207 B10944.179;39898 B10944.201;39959 B109\
    44.180;32368 B10944.216;38467 B10944.181;39139 B10944.202;39217 B10944.182;39139 B10944.217;39\
    217 B10944.183;39906 B10944.203;39967 B10944.184;35469 B10944.212;40352 B10944.185;40393 B1094\
    4.204;40448 B10944.186;40393 B10944.213;40448 B10944.187;40492 B10944.205;40538 B10944.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1715357) 33554432, degreeTerms% "03127 1;03128 \
    -1;09117 -1;11140 -1;11221 -1;11812 -1;12841 -1;14691 -1;14737 -1;15465 -1;12977 -1;14763 -1;1\
    4865 -1;15503 -1;14499 -1;15140 -1;15205 -1;15646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03128 B10944.124;09117 B10944.125;12841 B10944.126;12977 B10944.127;14499 B10944.226;11140 B10\
    944.129;14691 B10944.130;14763 B10944.222;15140 B10944.132;11221 B10944.133;14737 B10944.134;1\
    4865 B10944.135;15205 B10944.227;11812 B10944.137;15465 B10944.138;15503 B10944.225;15646 B109\
    44.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-951253) 16777216, degreeTerms% "03127 1;03133 -\
    1;08373 -1;11140 -1;11037 -1;11812 -1;10427 -1;14691 -1;13847 -1;15465 -1;10651 -1;14763 -1;13\
    979 -1;15503 -1;11495 -1;15140 -1;14340 -1;15646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03133 B10944.124;08373 B10944.142;10427 B10944.143;10651 B10944.144;11495 B10944.145;11037 B10\
    944.146;13847 B10944.147;13979 B10944.148;14340 B10944.149;11140 B10944.129;14691 B10944.130;1\
    4763 B10944.222;15140 B10944.132;11812 B10944.137;15465 B10944.138;15503 B10944.225;15646 B109\
    44.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-998597) 33554432, degreeTerms% "03127 1;03130 -\
    1;08447 -1;11221 -1;11037 -1;11812 -1;10483 -1;14737 -1;13847 -1;15465 -1;10714 -1;14865 -1;13\
    979 -1;15503 -1;11539 -1;15205 -1;14340 -1;15646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03130 B10944.124;08447 B10944.228;10483 B10944.152;10714 B10944.155;11539 B10944.153;11037 B10\
    944.146;13847 B10944.147;13979 B10944.148;14340 B10944.149;11221 B10944.133;14737 B10944.134;1\
    4865 B10944.135;15205 B10944.227;11812 B10944.137;15465 B10944.138;15503 B10944.225;15646 B109\
    44.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-668725) 67108864, degreeTerms% "03127 1;03142 -\
    1;06670 -1;12841 -1;10427 -1;14691 -1;10483 -1;14737 -1;13847 -1;15465 -1;08080 -1;14499 -1;11\
    495 -1;15140 -1;11539 -1;15205 -1;14340 -1;15646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03142 B10944.124;06670 B10944.150;08080 B10944.151;10427 B10944.143;11495 B10944.145;10483 B10\
    944.152;11539 B10944.153;13847 B10944.147;14340 B10944.149;12841 B10944.126;14499 B10944.226;1\
    4691 B10944.130;15140 B10944.132;14737 B10944.134;15205 B10944.227;15465 B10944.138;15646 B109\
    44.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03127 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2872311) 67108864, degreeTerms% "03127 1;03137 \
    -1;06781 -1;12977 -1;10651 -1;14763 -1;10714 -1;14865 -1;13979 -1;15503 -1;08080 -1;14499 -1;1\
    1495 -1;15140 -1;11539 -1;15205 -1;14340 -1;15646 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03137 B10944.124;06781 B10944.154;08080 B10944.151;10651 B10944.144;11495 B10944.145;10714 B10\
    944.155;11539 B10944.153;13979 B10944.148;14340 B10944.149;12977 B10944.127;14499 B10944.226;1\
    4763 B10944.222;15140 B10944.132;14865 B10944.135;15205 B10944.227;15503 B10944.225;15646 B109\
    44.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1114977) 33554432, degreeTerms% "09111 1;09\
    117 -1;17855 -1;19731 -1;19734 -1;21030 -1;22920 -1;27056 -1;27060 -1;31155 -1;22930 -1;27\
    068 -1;27072 -1;31163 -1;30460 -1;36867 -1;36872 -1;38041 -1;34787 -1;35269 -1;35271 -1;36\
    015 -1;38461 -1;39208 -1;39210 -1;39960 -1;38469 -1;39219 -1;39221 -1;39969 -1;40353 -1;40\
    449 -1;40451 -1;40539 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09117 B10944.156;17855 B10944.157;19731 B10944.158;19734 B10944.159;21030 B10944.160;22920 B10\
    944.161;27056 B10944.162;27060 B10944.163;31155 B10944.164;22930 B10944.165;27068 B10944.166;2\
    7072 B10944.167;31163 B10944.168;30460 B10944.169;36867 B10944.170;36872 B10944.171;38041 B109\
    44.172;34787 B10944.173;35269 B10944.174;35271 B10944.175;36015 B10944.176;38461 B10944.177;39\
    208 B10944.178;39210 B10944.179;39960 B10944.180;38469 B10944.181;39219 B10944.182;39221 B1094\
    4.183;39969 B10944.184;40353 B10944.185;40449 B10944.186;40451 B10944.187;40539 B10944.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-823149) 16777216, degreeTerms% "09111 1;09116 -\
    1;18868 -1;19731 -1;20935 -1;21030 -1;26600 -1;27056 -1;30979 -1;31155 -1;26611 -1;27068 -1;30\
    988 -1;31163 -1;35139 -1;36867 -1;38014 -1;38041 -1;34943 -1;35269 -1;35891 -1;36015 -1;39130 \
    -1;39208 -1;39899 -1;39960 -1;39141 -1;39219 -1;39908 -1;39969 -1;40394 -1;40449 -1;40493 -1;4\
    0539 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09116 B10944.156;18868 B10944.190;19731 B10944.158;20935 B10944.191;21030 B10944.160;26600 B10\
    944.192;27056 B10944.162;30979 B10944.193;31155 B10944.164;26611 B10944.194;27068 B10944.166;3\
    0988 B10944.195;31163 B10944.168;35139 B10944.196;36867 B10944.170;38014 B10944.197;38041 B109\
    44.172;34943 B10944.198;35269 B10944.174;35891 B10944.199;36015 B10944.176;39130 B10944.200;39\
    208 B10944.178;39899 B10944.201;39960 B10944.180;39141 B10944.202;39219 B10944.182;39908 B1094\
    4.203;39969 B10944.184;40394 B10944.204;40449 B10944.186;40493 B10944.205;40539 B10944.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1998931) 67108864, degreeTerms% "09111 1;0\
    9115 -1;18880 -1;19734 -1;20935 -1;21030 -1;26604 -1;27060 -1;30979 -1;31155 -1;26615 -1;2\
    7072 -1;30988 -1;31163 -1;35147 -1;36872 -1;38014 -1;38041 -1;34954 -1;35271 -1;35891 -1;3\
    6015 -1;39132 -1;39210 -1;39899 -1;39960 -1;39143 -1;39221 -1;39908 -1;39969 -1;40396 -1;4\
    0451 -1;40493 -1;40539 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09115 B10944.156;18880 B10944.229;19734 B10944.159;20935 B10944.191;21030 B10944.160;26604 B10\
    944.207;27060 B10944.163;30979 B10944.193;31155 B10944.164;26615 B10944.215;27072 B10944.167;3\
    0988 B10944.195;31163 B10944.168;35147 B10944.209;36872 B10944.171;38014 B10944.197;38041 B109\
    44.172;34954 B10944.219;35271 B10944.175;35891 B10944.199;36015 B10944.176;39132 B10944.211;39\
    210 B10944.179;39899 B10944.201;39960 B10944.180;39143 B10944.217;39221 B10944.183;39908 B1094\
    4.203;39969 B10944.184;40396 B10944.213;40451 B10944.187;40493 B10944.205;40539 B10944.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1618255) 33554432, degreeTerms% "09111 1;0\
    9114 -1;21928 -1;22920 -1;26600 -1;27056 -1;26604 -1;27060 -1;30979 -1;31155 -1;25311 -1;3\
    0460 -1;35139 -1;36867 -1;35147 -1;36872 -1;38014 -1;38041 -1;32333 -1;38461 -1;39130 -1;3\
    9208 -1;39132 -1;39210 -1;39899 -1;39960 -1;35457 -1;40353 -1;40394 -1;40449 -1;40396 -1;4\
    0451 -1;40493 -1;40539 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09114 B10944.156;21928 B10944.206;22920 B10944.161;26600 B10944.192;27056 B10944.162;26604 B10\
    944.207;27060 B10944.163;30979 B10944.193;31155 B10944.164;25311 B10944.208;30460 B10944.169;3\
    5139 B10944.196;36867 B10944.170;35147 B10944.209;36872 B10944.171;38014 B10944.197;38041 B109\
    44.172;32333 B10944.210;38461 B10944.177;39130 B10944.200;39208 B10944.178;39132 B10944.211;39\
    210 B10944.179;39899 B10944.201;39960 B10944.180;35457 B10944.212;40353 B10944.185;40394 B1094\
    4.204;40449 B10944.186;40396 B10944.213;40451 B10944.187;40493 B10944.205;40539 B10944.188"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1294693) 33554432, degreeTerms% "09111 1;0\
    9113 -1;21949 -1;22930 -1;26611 -1;27068 -1;26615 -1;27072 -1;30988 -1;31163 -1;25311 -1;3\
    0460 -1;35139 -1;36867 -1;35147 -1;36872 -1;38014 -1;38041 -1;32365 -1;38469 -1;39141 -1;3\
    9219 -1;39143 -1;39221 -1;39908 -1;39969 -1;35457 -1;40353 -1;40394 -1;40449 -1;40396 -1;4\
    0451 -1;40493 -1;40539 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09113 B10944.156;21949 B10944.214;22930 B10944.165;26611 B10944.194;27068 B10944.166;26615 B10\
    944.215;27072 B10944.167;30988 B10944.195;31163 B10944.168;25311 B10944.208;30460 B10944.169;3\
    5139 B10944.196;36867 B10944.170;35147 B10944.209;36872 B10944.171;38014 B10944.197;38041 B109\
    44.172;32365 B10944.216;38469 B10944.181;39141 B10944.202;39219 B10944.182;39143 B10944.217;39\
    221 B10944.183;39908 B10944.203;39969 B10944.184;35457 B10944.212;40353 B10944.185;40394 B1094\
    4.204;40449 B10944.186;40396 B10944.213;40451 B10944.187;40493 B10944.205;40539 B10944.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09111 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1719941) 67108864, degreeTerms% "09111 1;0\
    9112 -1;30408 -1;34787 -1;34943 -1;35269 -1;34954 -1;35271 -1;35891 -1;36015 -1;32333 -1;3\
    8461 -1;39130 -1;39208 -1;39132 -1;39210 -1;39899 -1;39960 -1;32365 -1;38469 -1;39141 -1;3\
    9219 -1;39143 -1;39221 -1;39908 -1;39969 -1;35457 -1;40353 -1;40394 -1;40449 -1;40396 -1;4\
    0451 -1;40493 -1;40539 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09112 B10944.156;30408 B10944.218;34787 B10944.173;34943 B10944.198;35269 B10944.174;34954 B10\
    944.219;35271 B10944.175;35891 B10944.199;36015 B10944.176;32333 B10944.210;38461 B10944.177;3\
    9130 B10944.200;39208 B10944.178;39132 B10944.211;39210 B10944.179;39899 B10944.201;39960 B109\
    44.180;32365 B10944.216;38469 B10944.181;39141 B10944.202;39219 B10944.182;39143 B10944.217;39\
    221 B10944.183;39908 B10944.203;39969 B10944.184;35457 B10944.212;40353 B10944.185;40394 B1094\
    4.204;40449 B10944.186;40396 B10944.213;40451 B10944.187;40493 B10944.205;40539 B10944.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3690777) 67108864, degreeTerms% "03177 1;0\
    3178 -1;09124 -1;11147 -1;11228 -1;11819 -1;12866 -1;14743 -1;14769 -1;15497 -1;12899 -1;1\
    4711 -1;14840 -1;15482 -1;14514 -1;15164 -1;15216 -1;15664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03178 B10944.124;09124 B10944.230;12899 B10944.126;12866 B10944.127;14514 B10944.226;11147 B10\
    944.129;14711 B10944.130;14743 B10944.131;15164 B10944.132;11228 B10944.231;14840 B10944.134;1\
    4769 B10944.135;15216 B10944.227;11819 B10944.137;15482 B10944.138;15497 B10944.139;15664 B109\
    44.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-43675) 1048576, degreeTerms% "03177 1;0318\
    3 -1;08387 -1;11147 -1;11044 -1;11819 -1;10546 -1;14743 -1;13940 -1;15497 -1;10469 -1;1471\
    1 -1;13868 -1;15482 -1;11513 -1;15164 -1;14356 -1;15664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03183 B10944.124;08387 B10944.142;10469 B10944.143;10546 B10944.144;11513 B10944.145;11044 B10\
    944.146;13868 B10944.147;13940 B10944.148;14356 B10944.149;11147 B10944.129;14711 B10944.130;1\
    4743 B10944.131;15164 B10944.132;11819 B10944.137;15482 B10944.138;15497 B10944.139;15664 B109\
    44.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11056


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3278859) 67108864, degreeTerms% "03177 1;03180 \
    -1;08460 -1;11228 -1;11044 -1;11819 -1;10567 -1;14769 -1;13940 -1;15497 -1;10525 -1;14840 -1;1\
    3868 -1;15482 -1;11557 -1;15216 -1;14356 -1;15664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03180 B10944.124;08460 B10944.228;10525 B10944.152;10567 B10944.155;11557 B10944.153;11044 B10\
    944.146;13868 B10944.147;13940 B10944.148;14356 B10944.149;11228 B10944.231;14840 B10944.134;1\
    4769 B10944.135;15216 B10944.227;11819 B10944.137;15482 B10944.138;15497 B10944.139;15664 B109\
    44.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1170229) 16777216, degreeTerms% "03177 1;03187 \
    -1;06724 -1;12866 -1;10546 -1;14743 -1;10567 -1;14769 -1;13940 -1;15497 -1;08096 -1;14514 -1;1\
    1513 -1;15164 -1;11557 -1;15216 -1;14356 -1;15664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03187 B10944.124;06724 B10944.154;08096 B10944.151;10546 B10944.144;11513 B10944.145;10567 B10\
    944.155;11557 B10944.153;13940 B10944.148;14356 B10944.149;12866 B10944.127;14514 B10944.226;1\
    4743 B10944.131;15164 B10944.132;14769 B10944.135;15216 B10944.227;15497 B10944.139;15664 B109\
    44.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03177 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1398171) 67108864, degreeTerms% "03177 1;03192 \
    -1;06698 -1;12899 -1;10469 -1;14711 -1;10525 -1;14840 -1;13868 -1;15482 -1;08096 -1;14514 -1;1\
    1513 -1;15164 -1;11557 -1;15216 -1;14356 -1;15664 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03192 B10944.124;06698 B10944.150;08096 B10944.151;10469 B10944.143;11513 B10944.145;10525 B10\
    944.152;11557 B10944.153;13868 B10944.147;14356 B10944.149;12899 B10944.126;14514 B10944.226;1\
    4711 B10944.130;15164 B10944.132;14840 B10944.134;15216 B10944.227;15482 B10944.138;15664 B109\
    44.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-880939) 33554432, degreeTerms% "09118 1;09124 -\
    1;17856 -1;19732 -1;19735 -1;21031 -1;22923 -1;27058 -1;27062 -1;31157 -1;22927 -1;27066 -1;27\
    070 -1;31162 -1;30462 -1;36868 -1;36874 -1;38042 -1;34788 -1;35270 -1;35272 -1;36016 -1;38462 \
    -1;39209 -1;39211 -1;39961 -1;38468 -1;39218 -1;39220 -1;39968 -1;40354 -1;40450 -1;40452 -1;4\
    0540 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09124 B10944.156;17856 B10944.157;19732 B10944.158;19735 B10944.159;21031 B10944.160;22923 B10\
    944.161;27058 B10944.162;27062 B10944.163;31157 B10944.164;22927 B10944.165;27066 B10944.166;2\
    7070 B10944.167;31162 B10944.168;30462 B10944.169;36868 B10944.170;36874 B10944.171;38042 B109\
    44.172;34788 B10944.173;35270 B10944.174;35272 B10944.175;36016 B10944.176;38462 B10944.177;39\
    209 B10944.178;39211 B10944.179;39961 B10944.180;38468 B10944.181;39218 B10944.182;39220 B1094\
    4.183;39968 B10944.184;40354 B10944.185;40450 B10944.186;40452 B10944.187;40540 B10944.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5024727) 67108864, degreeTerms% "09118 1;09\
    123 -1;18869 -1;19732 -1;20936 -1;21031 -1;26602 -1;27058 -1;30981 -1;31157 -1;26609 -1;27\
    066 -1;30986 -1;31162 -1;35142 -1;36868 -1;38015 -1;38042 -1;34944 -1;35270 -1;35892 -1;36\
    016 -1;39131 -1;39209 -1;39900 -1;39961 -1;39140 -1;39218 -1;39907 -1;39968 -1;40395 -1;40\
    450 -1;40494 -1;40540 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09123 B10944.156;18869 B10944.232;19732 B10944.158;20936 B10944.191;21031 B10944.160;26602 B10\
    944.192;27058 B10944.162;30981 B10944.193;31157 B10944.164;26609 B10944.194;27066 B10944.166;3\
    0986 B10944.195;31162 B10944.168;35142 B10944.233;36868 B10944.170;38015 B10944.197;38042 B109\
    44.172;34944 B10944.234;35270 B10944.174;35892 B10944.199;36016 B10944.176;39131 B10944.200;39\
    209 B10944.178;39900 B10944.201;39961 B10944.180;39140 B10944.202;39218 B10944.182;39907 B1094\
    4.203;39968 B10944.184;40395 B10944.204;40450 B10944.186;40494 B10944.205;40540 B10944.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-4532333) 67108864, degreeTerms% "09118 1;09\
    122 -1;18881 -1;19735 -1;20936 -1;21031 -1;26606 -1;27062 -1;30981 -1;31157 -1;26613 -1;27\
    070 -1;30986 -1;31162 -1;35149 -1;36874 -1;38015 -1;38042 -1;34955 -1;35272 -1;35892 -1;36\
    016 -1;39133 -1;39211 -1;39900 -1;39961 -1;39142 -1;39220 -1;39907 -1;39968 -1;40397 -1;40\
    452 -1;40494 -1;40540 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09122 B10944.156;18881 B10944.229;19735 B10944.159;20936 B10944.191;21031 B10944.160;26606 B10\
    944.207;27062 B10944.163;30981 B10944.193;31157 B10944.164;26613 B10944.215;27070 B10944.167;3\
    0986 B10944.195;31162 B10944.168;35149 B10944.209;36874 B10944.171;38015 B10944.197;38042 B109\
    44.172;34955 B10944.219;35272 B10944.175;35892 B10944.199;36016 B10944.176;39133 B10944.211;39\
    211 B10944.179;39900 B10944.201;39961 B10944.180;39142 B10944.217;39220 B10944.183;39907 B1094\
    4.203;39968 B10944.184;40397 B10944.213;40452 B10944.187;40494 B10944.205;40540 B10944.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3940759) 67108864, degreeTerms% "09118 1;09\
    121 -1;21932 -1;22923 -1;26602 -1;27058 -1;26606 -1;27062 -1;30981 -1;31157 -1;25314 -1;30\
    462 -1;35142 -1;36868 -1;35149 -1;36874 -1;38015 -1;38042 -1;32345 -1;38462 -1;39131 -1;39\
    209 -1;39133 -1;39211 -1;39900 -1;39961 -1;35460 -1;40354 -1;40395 -1;40450 -1;40397 -1;40\
    452 -1;40494 -1;40540 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09121 B10944.156;21932 B10944.206;22923 B10944.161;26602 B10944.192;27058 B10944.162;26606 B10\
    944.207;27062 B10944.163;30981 B10944.193;31157 B10944.164;25314 B10944.208;30462 B10944.169;3\
    5142 B10944.233;36868 B10944.170;35149 B10944.209;36874 B10944.171;38015 B10944.197;38042 B109\
    44.172;32345 B10944.210;38462 B10944.177;39131 B10944.200;39209 B10944.178;39133 B10944.211;39\
    211 B10944.179;39900 B10944.201;39961 B10944.180;35460 B10944.235;40354 B10944.185;40395 B1094\
    4.204;40450 B10944.186;40397 B10944.213;40452 B10944.187;40494 B10944.205;40540 B10944.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-378233) 4194304, degreeTerms% "09118 1;0912\
    0 -1;21937 -1;22927 -1;26609 -1;27066 -1;26613 -1;27070 -1;30986 -1;31162 -1;25314 -1;3046\
    2 -1;35142 -1;36868 -1;35149 -1;36874 -1;38015 -1;38042 -1;32339 -1;38468 -1;39140 -1;3921\
    8 -1;39142 -1;39220 -1;39907 -1;39968 -1;35460 -1;40354 -1;40395 -1;40450 -1;40397 -1;4045\
    2 -1;40494 -1;40540 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09120 B10944.156;21937 B10944.214;22927 B10944.165;26609 B10944.194;27066 B10944.166;26613 B10\
    944.215;27070 B10944.167;30986 B10944.195;31162 B10944.168;25314 B10944.208;30462 B10944.169;3\
    5142 B10944.233;36868 B10944.170;35149 B10944.209;36874 B10944.171;38015 B10944.197;38042 B109\
    44.172;32339 B10944.216;38468 B10944.181;39140 B10944.202;39218 B10944.182;39142 B10944.217;39\
    220 B10944.183;39907 B10944.203;39968 B10944.184;35460 B10944.235;40354 B10944.185;40395 B1094\
    4.204;40450 B10944.186;40397 B10944.213;40452 B10944.187;40494 B10944.205;40540 B10944.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09118 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-8827877) 67108864, degreeTerms% "09118 1;09\
    119 -1;30411 -1;34788 -1;34944 -1;35270 -1;34955 -1;35272 -1;35892 -1;36016 -1;32345 -1;38\
    462 -1;39131 -1;39209 -1;39133 -1;39211 -1;39900 -1;39961 -1;32339 -1;38468 -1;39140 -1;39\
    218 -1;39142 -1;39220 -1;39907 -1;39968 -1;35460 -1;40354 -1;40395 -1;40450 -1;40397 -1;40\
    452 -1;40494 -1;40540 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09119 B10944.156;30411 B10944.236;34788 B10944.173;34944 B10944.234;35270 B10944.174;34955 B10\
    944.219;35272 B10944.175;35892 B10944.199;36016 B10944.176;32345 B10944.210;38462 B10944.177;3\
    9131 B10944.200;39209 B10944.178;39133 B10944.211;39211 B10944.179;39900 B10944.201;39961 B109\
    44.180;32339 B10944.216;38468 B10944.181;39140 B10944.202;39218 B10944.182;39142 B10944.217;39\
    220 B10944.183;39907 B10944.203;39968 B10944.184;35460 B10944.235;40354 B10944.185;40395 B1094\
    4.204;40450 B10944.186;40397 B10944.213;40452 B10944.187;40494 B10944.205;40540 B10944.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09125 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1832639) 33554432, degreeTerms% "09125 1;09129 \
    -1;17857 -1;19742 -2;21032 -1;22937 -2;27082 -4;31165 -2;30470 -1;36882 -2;38043 -1;34778 -1;3\
    5258 -2;36005 -1;38470 -2;39222 -4;39970 -2;40355 -1;40453 -2;40541 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09129 B10944.156;17857 B10944.157;19742 B10944.158;19742 B10944.159;21032 B10944.160;22937 B10\
    944.161;27082 B10944.162;27082 B10944.163;31165 B10944.164;22937 B10944.165;27082 B10944.166;2\
    7082 B10944.167;31165 B10944.168;30470 B10944.169;36882 B10944.170;36882 B10944.171;38043 B109\
    44.172;34778 B10944.173;35258 B10944.174;35258 B10944.175;36005 B10944.176;38470 B10944.177;39\
    222 B10944.178;39222 B10944.179;39970 B10944.180;38470 B10944.181;39222 B10944.182;39222 B1094\
    4.183;39970 B10944.184;40355 B10944.185;40453 B10944.186;40453 B10944.187;40541 B10944.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09125 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1343793) 33554432, degreeTerms% "09125 1;0\
    9128 -1;18882 -1;19742 -1;20938 -1;21032 -1;26616 -2;27082 -2;30990 -2;31165 -2;35162 -1;3\
    6882 -1;38016 -1;38043 -1;34948 -1;35258 -1;35881 -1;36005 -1;39144 -2;39222 -2;39909 -2;3\
    9970 -2;40398 -1;40453 -1;40495 -1;40541 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09128 B10944.189;18882 B10944.190;19742 B10944.158;20938 B10944.191;21032 B10944.160;26616 B10\
    944.192;27082 B10944.162;30990 B10944.193;31165 B10944.164;26616 B10944.194;27082 B10944.166;3\
    0990 B10944.195;31165 B10944.168;35162 B10944.196;36882 B10944.170;38016 B10944.197;38043 B109\
    44.172;34948 B10944.198;35258 B10944.174;35881 B10944.199;36005 B10944.176;39144 B10944.200;39\
    222 B10944.178;39909 B10944.201;39970 B10944.180;39144 B10944.202;39222 B10944.182;39909 B1094\
    4.203;39970 B10944.184;40398 B10944.204;40453 B10944.186;40495 B10944.205;40541 B10944.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1343793) 33554432, degreeTerms% "09125 1;0\
    9128 -1;18882 -1;19742 -1;20938 -1;21032 -1;26616 -2;27082 -2;30990 -2;31165 -2;35162 -1;3\
    6882 -1;38016 -1;38043 -1;34948 -1;35258 -1;35881 -1;36005 -1;39144 -2;39222 -2;39909 -2;3\
    9970 -2;40398 -1;40453 -1;40495 -1;40541 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09125 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-7042871) 67108864, degreeTerms% "09125 1;0\
    9127 -1;21951 -1;22937 -1;26616 -2;27082 -2;30990 -1;31165 -1;25330 -1;30470 -1;35162 -2;3\
    6882 -2;38016 -1;38043 -1;32354 -1;38470 -1;39144 -2;39222 -2;39909 -1;39970 -1;35470 -1;4\
    0355 -1;40398 -2;40453 -2;40495 -1;40541 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09127 B10944.221;21951 B10944.206;22937 B10944.161;26616 B10944.192;27082 B10944.162;26616 B10\
    944.207;27082 B10944.163;30990 B10944.193;31165 B10944.164;25330 B10944.208;30470 B10944.169;3\
    5162 B10944.196;36882 B10944.170;35162 B10944.209;36882 B10944.171;38016 B10944.197;38043 B109\
    44.172;32354 B10944.210;38470 B10944.177;39144 B10944.200;39222 B10944.178;39144 B10944.211;39\
    222 B10944.179;39909 B10944.201;39970 B10944.180;35470 B10944.212;40355 B10944.185;40398 B1094\
    4.204;40453 B10944.186;40398 B10944.213;40453 B10944.187;40495 B10944.205;40541 B10944.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-7042871) 67108864, degreeTerms% "09125 1;0\
    9127 -1;21951 -1;22937 -1;26616 -2;27082 -2;30990 -1;31165 -1;25330 -1;30470 -1;35162 -2;3\
    6882 -2;38016 -1;38043 -1;32354 -1;38470 -1;39144 -2;39222 -2;39909 -1;39970 -1;35470 -1;4\
    0355 -1;40398 -2;40453 -2;40495 -1;40541 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09125 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-4095173) 67108864, degreeTerms% "09125 1;0\
    9126 -1;30397 -1;34778 -1;34948 -2;35258 -2;35881 -1;36005 -1;32354 -2;38470 -2;39144 -4;3\
    9222 -4;39909 -2;39970 -2;35470 -1;40355 -1;40398 -2;40453 -2;40495 -1;40541 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09126 B10944.156;30397 B10944.218;34778 B10944.173;34948 B10944.198;35258 B10944.174;34948 B10\
    944.219;35258 B10944.175;35881 B10944.199;36005 B10944.176;32354 B10944.210;38470 B10944.177;3\
    9144 B10944.200;39222 B10944.178;39144 B10944.211;39222 B10944.179;39909 B10944.201;39970 B109\
    44.180;32354 B10944.216;38470 B10944.181;39144 B10944.202;39222 B10944.182;39144 B10944.217;39\
    222 B10944.183;39909 B10944.203;39970 B10944.184;35470 B10944.212;40355 B10944.185;40398 B1094\
    4.204;40453 B10944.186;40398 B10944.213;40453 B10944.187;40495 B10944.205;40541 B10944.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09130 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-374345) 33554432, degreeTerms% "09130 1;09134 \
    -1;17859 -1;19743 -2;21033 -1;22940 -2;27084 -4;31166 -2;30473 -1;36885 -2;38046 -1;34781 -1;3\
    5260 -2;36007 -1;38473 -2;39226 -4;39974 -2;40357 -1;40454 -2;40542 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09134 B10944.156;17859 B10944.157;19743 B10944.158;19743 B10944.159;21033 B10944.160;22940 B10\
    944.161;27084 B10944.162;27084 B10944.163;31166 B10944.164;22940 B10944.165;27084 B10944.166;2\
    7084 B10944.167;31166 B10944.168;30473 B10944.169;36885 B10944.170;36885 B10944.171;38046 B109\
    44.172;34781 B10944.173;35260 B10944.174;35260 B10944.175;36007 B10944.176;38473 B10944.177;39\
    226 B10944.178;39226 B10944.179;39974 B10944.180;38473 B10944.181;39226 B10944.182;39226 B1094\
    4.183;39974 B10944.184;40357 B10944.185;40454 B10944.186;40454 B10944.187;40542 B10944.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11056
end
end

/- ENReplay.Batches.Degree.B0173 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11072


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09130 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1719747) 67108864, degreeTerms% "09130 1;09133 \
    -1;18863 -1;19743 -1;20939 -1;21033 -1;26618 -2;27084 -2;30991 -2;31166 -2;35161 -1;36885 -1;3\
    8017 -1;38046 -1;34930 -1;35260 -1;35883 -1;36007 -1;39148 -2;39226 -2;39913 -2;39974 -2;4039\
    9 -1;40454 -1;40496 -1;40542 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09133 B10944.189;18863 B10944.190;19743 B10944.158;20939 B10944.191;21033 B10944.160;26618 B10\
    944.192;27084 B10944.162;30991 B10944.193;31166 B10944.164;26618 B10944.194;27084 B10944.166;3\
    0991 B10944.195;31166 B10944.168;35161 B10944.196;36885 B10944.170;38017 B10944.197;38046 B109\
    44.172;34930 B10944.198;35260 B10944.174;35883 B10944.199;36007 B10944.176;39148 B10944.200;39\
    226 B10944.178;39913 B10944.201;39974 B10944.180;39148 B10944.202;39226 B10944.182;39913 B1094\
    4.203;39974 B10944.184;40399 B10944.204;40454 B10944.186;40496 B10944.205;40542 B10944.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1719747) 67108864, degreeTerms% "09130 1;09133 \
    -1;18863 -1;19743 -1;20939 -1;21033 -1;26618 -2;27084 -2;30991 -2;31166 -2;35161 -1;36885 -1;3\
    8017 -1;38046 -1;34930 -1;35260 -1;35883 -1;36007 -1;39148 -2;39226 -2;39913 -2;39974 -2;4039\
    9 -1;40454 -1;40496 -1;40542 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09130 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-91671) 4194304, degreeTerms% "09130 1;0913\
    2 -1;21953 -1;22940 -1;26618 -2;27084 -2;30991 -1;31166 -1;25331 -1;30473 -1;35161 -2;3688\
    5 -2;38017 -1;38046 -1;32358 -1;38473 -1;39148 -2;39226 -2;39913 -1;39974 -1;35472 -1;4035\
    7 -1;40399 -2;40454 -2;40496 -1;40542 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09132 B10944.221;21953 B10944.206;22940 B10944.161;26618 B10944.192;27084 B10944.162;26618 B10\
    944.207;27084 B10944.163;30991 B10944.193;31166 B10944.164;25331 B10944.208;30473 B10944.169;3\
    5161 B10944.196;36885 B10944.170;35161 B10944.209;36885 B10944.171;38017 B10944.197;38046 B109\
    44.172;32358 B10944.210;38473 B10944.177;39148 B10944.200;39226 B10944.178;39148 B10944.211;39\
    226 B10944.179;39913 B10944.201;39974 B10944.180;35472 B10944.212;40357 B10944.185;40399 B1094\
    4.204;40454 B10944.186;40399 B10944.213;40454 B10944.187;40496 B10944.205;40542 B10944.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-91671) 4194304, degreeTerms% "09130 1;0913\
    2 -1;21953 -1;22940 -1;26618 -2;27084 -2;30991 -1;31166 -1;25331 -1;30473 -1;35161 -2;3688\
    5 -2;38017 -1;38046 -1;32358 -1;38473 -1;39148 -2;39226 -2;39913 -1;39974 -1;35472 -1;4035\
    7 -1;40399 -2;40454 -2;40496 -1;40542 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09130 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1173769) 67108864, degreeTerms% "09130 1;09131 \
    -1;30401 -1;34781 -1;34930 -2;35260 -2;35883 -1;36007 -1;32358 -2;38473 -2;39148 -4;39226 -4;3\
    9913 -2;39974 -2;35472 -1;40357 -1;40399 -2;40454 -2;40496 -1;40542 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09131 B10944.156;30401 B10944.218;34781 B10944.173;34930 B10944.198;35260 B10944.174;34930 B10\
    944.219;35260 B10944.175;35883 B10944.199;36007 B10944.176;32358 B10944.210;38473 B10944.177;3\
    9148 B10944.200;39226 B10944.178;39148 B10944.211;39226 B10944.179;39913 B10944.201;39974 B109\
    44.180;32358 B10944.216;38473 B10944.181;39148 B10944.202;39226 B10944.182;39148 B10944.217;39\
    226 B10944.183;39913 B10944.203;39974 B10944.184;35472 B10944.212;40357 B10944.185;40399 B1094\
    4.204;40454 B10944.186;40399 B10944.213;40454 B10944.187;40496 B10944.205;40542 B10944.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1215761) 67108864, degreeTerms% "09135 1;09\
    141 -1;17860 -1;19744 -1;19746 -1;21034 -1;22938 -1;27083 -1;27087 -1;31167 -1;22941 -1;27\
    085 -1;27089 -1;31168 -1;30471 -1;36883 -1;36887 -1;38047 -1;34782 -1;35262 -1;35263 -1;36\
    009 -1;38474 -1;39227 -1;39229 -1;39975 -1;38475 -1;39228 -1;39230 -1;39976 -1;40358 -1;40\
    455 -1;40456 -1;40543 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09141 B10944.156;17860 B10944.157;19744 B10944.158;19746 B10944.159;21034 B10944.160;22938 B10\
    944.161;27083 B10944.162;27087 B10944.163;31167 B10944.164;22941 B10944.165;27085 B10944.166;2\
    7089 B10944.167;31168 B10944.168;30471 B10944.169;36883 B10944.170;36887 B10944.171;38047 B109\
    44.172;34782 B10944.173;35262 B10944.174;35263 B10944.175;36009 B10944.176;38474 B10944.177;39\
    227 B10944.178;39229 B10944.179;39975 B10944.180;38475 B10944.181;39228 B10944.182;39230 B1094\
    4.183;39976 B10944.184;40358 B10944.185;40455 B10944.186;40456 B10944.187;40543 B10944.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-8711669) 67108864, degreeTerms% "09135 1;09\
    140 -1;18870 -1;19744 -1;20940 -1;21034 -1;26617 -1;27083 -1;30992 -1;31167 -1;26619 -1;27\
    085 -1;30994 -1;31168 -1;35145 -1;36883 -1;38018 -1;38047 -1;34942 -1;35262 -1;35885 -1;36\
    009 -1;39149 -1;39227 -1;39914 -1;39975 -1;39150 -1;39228 -1;39915 -1;39976 -1;40400 -1;40\
    455 -1;40497 -1;40543 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09140 B10944.156;18870 B10944.190;19744 B10944.158;20940 B10944.191;21034 B10944.160;26617 B10\
    944.192;27083 B10944.162;30992 B10944.193;31167 B10944.164;26619 B10944.194;27085 B10944.166;3\
    0994 B10944.195;31168 B10944.168;35145 B10944.196;36883 B10944.170;38018 B10944.197;38047 B109\
    44.172;34942 B10944.198;35262 B10944.174;35885 B10944.199;36009 B10944.176;39149 B10944.200;39\
    227 B10944.178;39914 B10944.201;39975 B10944.180;39150 B10944.202;39228 B10944.182;39915 B1094\
    4.203;39976 B10944.184;40400 B10944.204;40455 B10944.186;40497 B10944.205;40543 B10944.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2967651) 33554432, degreeTerms% "09135 1;09\
    139 -1;18883 -1;19746 -1;20940 -1;21034 -1;26621 -1;27087 -1;30992 -1;31167 -1;26623 -1;27\
    089 -1;30994 -1;31168 -1;35158 -1;36887 -1;38018 -1;38047 -1;34950 -1;35263 -1;35885 -1;36\
    009 -1;39151 -1;39229 -1;39914 -1;39975 -1;39152 -1;39230 -1;39915 -1;39976 -1;40401 -1;40\
    456 -1;40497 -1;40543 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09139 B10944.156;18883 B10944.229;19746 B10944.159;20940 B10944.191;21034 B10944.160;26621 B10\
    944.207;27087 B10944.163;30992 B10944.193;31167 B10944.164;26623 B10944.215;27089 B10944.167;3\
    0994 B10944.195;31168 B10944.168;35158 B10944.209;36887 B10944.171;38018 B10944.197;38047 B109\
    44.172;34950 B10944.219;35263 B10944.175;35885 B10944.199;36009 B10944.176;39151 B10944.211;39\
    229 B10944.179;39914 B10944.201;39975 B10944.180;39152 B10944.217;39230 B10944.183;39915 B1094\
    4.203;39976 B10944.184;40401 B10944.213;40456 B10944.187;40497 B10944.205;40543 B10944.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-4398487) 33554432, degreeTerms% "09135 1;09\
    138 -1;21938 -1;22938 -1;26617 -1;27083 -1;26621 -1;27087 -1;30992 -1;31167 -1;25324 -1;30\
    471 -1;35145 -1;36883 -1;35158 -1;36887 -1;38018 -1;38047 -1;32335 -1;38474 -1;39149 -1;39\
    227 -1;39151 -1;39229 -1;39914 -1;39975 -1;35461 -1;40358 -1;40400 -1;40455 -1;40401 -1;40\
    456 -1;40497 -1;40543 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09138 B10944.156;21938 B10944.206;22938 B10944.161;26617 B10944.192;27083 B10944.162;26621 B10\
    944.207;27087 B10944.163;30992 B10944.193;31167 B10944.164;25324 B10944.208;30471 B10944.169;3\
    5145 B10944.196;36883 B10944.170;35158 B10944.209;36887 B10944.171;38018 B10944.197;38047 B109\
    44.172;32335 B10944.210;38474 B10944.177;39149 B10944.200;39227 B10944.178;39151 B10944.211;39\
    229 B10944.179;39914 B10944.201;39975 B10944.180;35461 B10944.212;40358 B10944.185;40400 B1094\
    4.204;40455 B10944.186;40401 B10944.213;40456 B10944.187;40497 B10944.205;40543 B10944.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3875963) 33554432, degreeTerms% "09135 1;09\
    137 -1;21952 -1;22941 -1;26619 -1;27085 -1;26623 -1;27089 -1;30994 -1;31168 -1;25324 -1;30\
    471 -1;35145 -1;36883 -1;35158 -1;36887 -1;38018 -1;38047 -1;32356 -1;38475 -1;39150 -1;39\
    228 -1;39152 -1;39230 -1;39915 -1;39976 -1;35461 -1;40358 -1;40400 -1;40455 -1;40401 -1;40\
    456 -1;40497 -1;40543 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09137 B10944.156;21952 B10944.214;22941 B10944.165;26619 B10944.194;27085 B10944.166;26623 B10\
    944.215;27089 B10944.167;30994 B10944.195;31168 B10944.168;25324 B10944.208;30471 B10944.169;3\
    5145 B10944.196;36883 B10944.170;35158 B10944.209;36887 B10944.171;38018 B10944.197;38047 B109\
    44.172;32356 B10944.216;38475 B10944.181;39150 B10944.202;39228 B10944.182;39152 B10944.217;39\
    230 B10944.183;39915 B10944.203;39976 B10944.184;35461 B10944.212;40358 B10944.185;40400 B1094\
    4.204;40455 B10944.186;40401 B10944.213;40456 B10944.187;40497 B10944.205;40543 B10944.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09135 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-14232489) 67108864, degreeTerms% "09135 1;\
    09136 -1;30399 -1;34782 -1;34942 -1;35262 -1;34950 -1;35263 -1;35885 -1;36009 -1;32335 -1;\
    38474 -1;39149 -1;39227 -1;39151 -1;39229 -1;39914 -1;39975 -1;32356 -1;38475 -1;39150 -1;\
    39228 -1;39152 -1;39230 -1;39915 -1;39976 -1;35461 -1;40358 -1;40400 -1;40455 -1;40401 -1;\
    40456 -1;40497 -1;40543 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09136 B10944.156;30399 B10944.218;34782 B10944.173;34942 B10944.198;35262 B10944.174;34950 B10\
    944.219;35263 B10944.175;35885 B10944.199;36009 B10944.176;32335 B10944.210;38474 B10944.177;3\
    9149 B10944.200;39227 B10944.178;39151 B10944.211;39229 B10944.179;39914 B10944.201;39975 B109\
    44.180;32356 B10944.216;38475 B10944.181;39150 B10944.202;39228 B10944.182;39152 B10944.217;39\
    230 B10944.183;39915 B10944.203;39976 B10944.184;35461 B10944.212;40358 B10944.185;40400 B1094\
    4.204;40455 B10944.186;40401 B10944.213;40456 B10944.187;40497 B10944.205;40543 B10944.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03263 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-238043) 16777216, degreeTerms% "03263 1;03264 \
    -1;09146 -1;11080 -2;11774 -1;13028 -2;14784 -4;15425 -2;14534 -1;15252 -2;15695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03264 B10944.124;09146 B10944.125;13028 B10944.126;13028 B10944.127;14534 B10944.237;11080 B10\
    944.129;14784 B10944.238;14784 B10944.222;15252 B10944.132;11080 B10944.133;14784 B10944.239;1\
    4784 B10944.223;15252 B10944.136;11774 B10944.137;15425 B10944.224;15425 B10944.225;15695 B109\
    44.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03263 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-204889) 33554432, degreeTerms% "03263 1;03266 \
    -1;08394 -1;11080 -1;10974 -1;11774 -1;10658 -2;14784 -2;14026 -2;15425 -2;11596 -1;15252 -1;1\
    4390 -1;15695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03266 B10944.141;08394 B10944.142;10658 B10944.143;10658 B10944.144;11596 B10944.145;10974 B10\
    944.146;14026 B10944.147;14026 B10944.148;14390 B10944.149;11080 B10944.129;14784 B10944.238;1\
    4784 B10944.222;15252 B10944.132;11774 B10944.137;15425 B10944.224;15425 B10944.225;15695 B109\
    44.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-204889) 33554432, degreeTerms% "03263 1;03266 \
    -1;08394 -1;11080 -1;10974 -1;11774 -1;10658 -2;14784 -2;14026 -2;15425 -2;11596 -1;15252 -1;1\
    4390 -1;15695 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03263 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (12179) 67108864, degreeTerms% "03263 1;0327\
    0 -1;06807 -1;13028 -1;10658 -2;14784 -2;14026 -1;15425 -1;08134 -1;14534 -1;11596 -2;1525\
    2 -2;14390 -1;15695 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03270 B10944.220;06807 B10944.150;08134 B10944.240;10658 B10944.143;11596 B10944.145;10658 B10\
    944.152;11596 B10944.153;14026 B10944.147;14390 B10944.149;13028 B10944.126;14534 B10944.237;1\
    4784 B10944.238;15252 B10944.132;14784 B10944.239;15252 B10944.136;15425 B10944.224;15695 B109\
    44.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (12179) 67108864, degreeTerms% "03263 1;0327\
    0 -1;06807 -1;13028 -1;10658 -2;14784 -2;14026 -1;15425 -1;08134 -1;14534 -1;11596 -2;1525\
    2 -2;14390 -1;15695 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows11072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11088


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09142 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-224673) 33554432, degreeTerms% "09142 1;09146 -\
    1;17861 -1;19747 -2;21035 -1;22951 -2;27097 -4;31170 -2;30484 -1;36900 -2;38059 -1;34790 -1;35\
    274 -2;36018 -1;38485 -2;39252 -4;39995 -2;40359 -1;40457 -2;40544 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09146 B10944.156;17861 B10944.157;19747 B10944.158;19747 B10944.159;21035 B10944.160;22951 B10\
    944.161;27097 B10944.162;27097 B10944.163;31170 B10944.164;22951 B10944.165;27097 B10944.166;2\
    7097 B10944.167;31170 B10944.168;30484 B10944.169;36900 B10944.170;36900 B10944.171;38059 B109\
    44.172;34790 B10944.173;35274 B10944.174;35274 B10944.175;36018 B10944.176;38485 B10944.177;39\
    252 B10944.178;39252 B10944.179;39995 B10944.180;38485 B10944.181;39252 B10944.182;39252 B1094\
    4.183;39995 B10944.184;40359 B10944.185;40457 B10944.186;40457 B10944.187;40544 B10944.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09142 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-96385) 67108864, degreeTerms% "09142 1;0914\
    5 -1;18859 -1;19747 -1;20942 -1;21035 -1;26631 -2;27097 -2;30996 -2;31170 -2;35159 -1;3690\
    0 -1;38019 -1;38059 -1;34927 -1;35274 -1;35894 -1;36018 -1;39174 -2;39252 -2;39934 -2;3999\
    5 -2;40402 -1;40457 -1;40498 -1;40544 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09145 B10944.189;18859 B10944.190;19747 B10944.158;20942 B10944.191;21035 B10944.160;26631 B10\
    944.192;27097 B10944.162;30996 B10944.193;31170 B10944.164;26631 B10944.194;27097 B10944.166;3\
    0996 B10944.195;31170 B10944.168;35159 B10944.196;36900 B10944.170;38019 B10944.197;38059 B109\
    44.172;34927 B10944.198;35274 B10944.174;35894 B10944.199;36018 B10944.176;39174 B10944.200;39\
    252 B10944.178;39934 B10944.201;39995 B10944.180;39174 B10944.202;39252 B10944.182;39934 B1094\
    4.203;39995 B10944.184;40402 B10944.204;40457 B10944.186;40498 B10944.205;40544 B10944.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-96385) 67108864, degreeTerms% "09142 1;0914\
    5 -1;18859 -1;19747 -1;20942 -1;21035 -1;26631 -2;27097 -2;30996 -2;31170 -2;35159 -1;3690\
    0 -1;38019 -1;38059 -1;34927 -1;35274 -1;35894 -1;36018 -1;39174 -2;39252 -2;39934 -2;3999\
    5 -2;40402 -1;40457 -1;40498 -1;40544 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09142 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1737) 33554432, degreeTerms% "09142 1;09144 \
    -1;21957 -1;22951 -1;26631 -2;27097 -2;30996 -1;31170 -1;25332 -1;30484 -1;35159 -2;36900 \
    -2;38019 -1;38059 -1;32369 -1;38485 -1;39174 -2;39252 -2;39934 -1;39995 -1;35473 -1;40359 \
    -1;40402 -2;40457 -2;40498 -1;40544 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09144 B10944.221;21957 B10944.206;22951 B10944.161;26631 B10944.192;27097 B10944.162;26631 B10\
    944.207;27097 B10944.163;30996 B10944.193;31170 B10944.164;25332 B10944.208;30484 B10944.169;3\
    5159 B10944.196;36900 B10944.170;35159 B10944.209;36900 B10944.171;38019 B10944.197;38059 B109\
    44.172;32369 B10944.210;38485 B10944.177;39174 B10944.200;39252 B10944.178;39174 B10944.211;39\
    252 B10944.179;39934 B10944.201;39995 B10944.180;35473 B10944.212;40359 B10944.185;40402 B1094\
    4.204;40457 B10944.186;40402 B10944.213;40457 B10944.187;40498 B10944.205;40544 B10944.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1737) 33554432, degreeTerms% "09142 1;09144 \
    -1;21957 -1;22951 -1;26631 -2;27097 -2;30996 -1;31170 -1;25332 -1;30484 -1;35159 -2;36900 \
    -2;38019 -1;38059 -1;32369 -1;38485 -1;39174 -2;39252 -2;39934 -1;39995 -1;35473 -1;40359 \
    -1;40402 -2;40457 -2;40498 -1;40544 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09142 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (5943) 2097152, degreeTerms% "09142 1;09143 -1;30\
    416 -1;34790 -1;34927 -2;35274 -2;35894 -1;36018 -1;32369 -2;38485 -2;39174 -4;39252 -4;39934 \
    -2;39995 -2;35473 -1;40359 -1;40402 -2;40457 -2;40498 -1;40544 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09143 B10944.156;30416 B10944.218;34790 B10944.173;34927 B10944.198;35274 B10944.174;34927 B10\
    944.219;35274 B10944.175;35894 B10944.199;36018 B10944.176;32369 B10944.210;38485 B10944.177;3\
    9174 B10944.200;39252 B10944.178;39174 B10944.211;39252 B10944.179;39934 B10944.201;39995 B109\
    44.180;32369 B10944.216;38485 B10944.181;39174 B10944.202;39252 B10944.182;39174 B10944.217;39\
    252 B10944.183;39934 B10944.203;39995 B10944.184;35473 B10944.212;40359 B10944.185;40402 B1094\
    4.204;40457 B10944.186;40402 B10944.213;40457 B10944.187;40498 B10944.205;40544 B10944.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-394851) 8388608, degreeTerms% "03198 1;0319\
    9 -1;09153 -1;11087 -1;11113 -1;11779 -1;12927 -1;14699 -1;14798 -1;15431 -1;13022 -1;1473\
    1 -1;14823 -1;15437 -1;14522 -1;15185 -1;15234 -1;15671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03199 B10944.124;09153 B10944.125;12927 B10944.126;13022 B10944.127;14522 B10944.237;11087 B10\
    944.129;14699 B10944.238;14731 B10944.222;15185 B10944.132;11113 B10944.133;14798 B10944.239;1\
    4823 B10944.223;15234 B10944.227;11779 B10944.137;15431 B10944.224;15437 B10944.225;15671 B109\
    44.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-690519) 67108864, degreeTerms% "03198 1;03204 -\
    1;08352 -1;11087 -1;10980 -1;11779 -1;10448 -1;14699 -1;13875 -1;15431 -1;10630 -1;14731 -1;13\
    986 -1;15437 -1;11519 -1;15185 -1;14362 -1;15671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03204 B10944.124;08352 B10944.142;10448 B10944.143;10630 B10944.144;11519 B10944.145;10980 B10\
    944.146;13875 B10944.147;13986 B10944.148;14362 B10944.149;11087 B10944.129;14699 B10944.238;1\
    4731 B10944.222;15185 B10944.132;11779 B10944.137;15431 B10944.224;15437 B10944.225;15671 B109\
    44.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-86051) 8388608, degreeTerms% "03198 1;03201 -1;\
    08406 -1;11113 -1;10980 -1;11779 -1;10504 -1;14798 -1;13875 -1;15431 -1;10672 -1;14823 -1;1398\
    6 -1;15437 -1;11564 -1;15234 -1;14362 -1;15671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03201 B10944.124;08406 B10944.228;10504 B10944.152;10672 B10944.155;11564 B10944.153;10980 B10\
    944.146;13875 B10944.147;13986 B10944.148;14362 B10944.149;11113 B10944.133;14798 B10944.239;1\
    4823 B10944.223;15234 B10944.227;11779 B10944.137;15431 B10944.224;15437 B10944.225;15671 B109\
    44.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1054339) 67108864, degreeTerms% "03198 1;03213 \
    -1;06705 -1;12927 -1;10448 -1;14699 -1;10504 -1;14798 -1;13875 -1;15431 -1;08102 -1;14522 -1;1\
    1519 -1;15185 -1;11564 -1;15234 -1;14362 -1;15671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03213 B10944.124;06705 B10944.150;08102 B10944.240;10448 B10944.143;11519 B10944.145;10504 B10\
    944.152;11564 B10944.153;13875 B10944.147;14362 B10944.149;12927 B10944.126;14522 B10944.237;1\
    4699 B10944.238;15185 B10944.132;14798 B10944.239;15234 B10944.227;15431 B10944.224;15671 B109\
    44.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03198 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3065307) 67108864, degreeTerms% "03198 1;0\
    3208 -1;06788 -1;13022 -1;10630 -1;14731 -1;10672 -1;14823 -1;13986 -1;15437 -1;08102 -1;1\
    4522 -1;11519 -1;15185 -1;11564 -1;15234 -1;14362 -1;15671 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03208 B10944.124;06788 B10944.154;08102 B10944.240;10630 B10944.144;11519 B10944.145;10672 B10\
    944.155;11564 B10944.153;13986 B10944.148;14362 B10944.149;13022 B10944.127;14522 B10944.237;1\
    4731 B10944.222;15185 B10944.132;14823 B10944.223;15234 B10944.227;15437 B10944.225;15671 B109\
    44.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (250309) 33554432, degreeTerms% "09147 1;09153 -\
    1;17862 -1;19748 -1;19750 -1;21036 -1;22945 -1;27091 -1;27100 -1;31171 -1;22952 -1;27098 -1;27\
    102 -1;31172 -1;30480 -1;36891 -1;36902 -1;38060 -1;34791 -1;35276 -1;35277 -1;36020 -1;38486 \
    -1;39253 -1;39255 -1;39996 -1;38487 -1;39254 -1;39256 -1;39997 -1;40360 -1;40458 -1;40459 -1;4\
    0545 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09153 B10944.156;17862 B10944.157;19748 B10944.158;19750 B10944.159;21036 B10944.160;22945 B10\
    944.161;27091 B10944.162;27100 B10944.163;31171 B10944.164;22952 B10944.165;27098 B10944.166;2\
    7102 B10944.167;31172 B10944.168;30480 B10944.169;36891 B10944.170;36902 B10944.171;38060 B109\
    44.172;34791 B10944.173;35276 B10944.174;35277 B10944.175;36020 B10944.176;38486 B10944.177;39\
    253 B10944.178;39255 B10944.179;39996 B10944.180;38487 B10944.181;39254 B10944.182;39256 B1094\
    4.183;39997 B10944.184;40360 B10944.185;40458 B10944.186;40459 B10944.187;40545 B10944.188"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-531619) 67108864, degreeTerms% "09147 1;09\
    152 -1;18860 -1;19748 -1;20943 -1;21036 -1;26625 -1;27091 -1;30997 -1;31171 -1;26632 -1;27\
    098 -1;30999 -1;31172 -1;35144 -1;36891 -1;38021 -1;38060 -1;34929 -1;35276 -1;35896 -1;36\
    020 -1;39175 -1;39253 -1;39935 -1;39996 -1;39176 -1;39254 -1;39936 -1;39997 -1;40403 -1;40\
    458 -1;40499 -1;40545 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09152 B10944.156;18860 B10944.190;19748 B10944.158;20943 B10944.191;21036 B10944.160;26625 B10\
    944.192;27091 B10944.162;30997 B10944.193;31171 B10944.164;26632 B10944.194;27098 B10944.166;3\
    0999 B10944.195;31172 B10944.168;35144 B10944.196;36891 B10944.170;38021 B10944.197;38060 B109\
    44.172;34929 B10944.198;35276 B10944.174;35896 B10944.199;36020 B10944.176;39175 B10944.200;39\
    253 B10944.178;39935 B10944.201;39996 B10944.180;39176 B10944.202;39254 B10944.182;39936 B1094\
    4.203;39997 B10944.184;40403 B10944.204;40458 B10944.186;40499 B10944.205;40545 B10944.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-830507) 33554432, degreeTerms% "09147 1;09\
    151 -1;18864 -1;19750 -1;20943 -1;21036 -1;26634 -1;27100 -1;30997 -1;31171 -1;26636 -1;27\
    102 -1;30999 -1;31172 -1;35156 -1;36902 -1;38021 -1;38060 -1;34932 -1;35277 -1;35896 -1;36\
    020 -1;39177 -1;39255 -1;39935 -1;39996 -1;39178 -1;39256 -1;39936 -1;39997 -1;40404 -1;40\
    459 -1;40499 -1;40545 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09151 B10944.156;18864 B10944.229;19750 B10944.159;20943 B10944.191;21036 B10944.160;26634 B10\
    944.207;27100 B10944.163;30997 B10944.193;31171 B10944.164;26636 B10944.215;27102 B10944.167;3\
    0999 B10944.195;31172 B10944.168;35156 B10944.209;36902 B10944.171;38021 B10944.197;38060 B109\
    44.172;34932 B10944.219;35277 B10944.175;35896 B10944.199;36020 B10944.176;39177 B10944.211;39\
    255 B10944.179;39935 B10944.201;39996 B10944.180;39178 B10944.217;39256 B10944.183;39936 B1094\
    4.203;39997 B10944.184;40404 B10944.213;40459 B10944.187;40499 B10944.205;40545 B10944.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-46437) 67108864, degreeTerms% "09147 1;09150 -\
    1;21941 -1;22945 -1;26625 -1;27091 -1;26634 -1;27100 -1;30997 -1;31171 -1;25325 -1;30480 -1;35\
    144 -1;36891 -1;35156 -1;36902 -1;38021 -1;38060 -1;32340 -1;38486 -1;39175 -1;39253 -1;39177 \
    -1;39255 -1;39935 -1;39996 -1;35462 -1;40360 -1;40403 -1;40458 -1;40404 -1;40459 -1;40499 -1;4\
    0545 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09150 B10944.156;21941 B10944.206;22945 B10944.161;26625 B10944.192;27091 B10944.162;26634 B10\
    944.207;27100 B10944.163;30997 B10944.193;31171 B10944.164;25325 B10944.208;30480 B10944.169;3\
    5144 B10944.196;36891 B10944.170;35156 B10944.209;36902 B10944.171;38021 B10944.197;38060 B109\
    44.172;32340 B10944.210;38486 B10944.177;39175 B10944.200;39253 B10944.178;39177 B10944.211;39\
    255 B10944.179;39935 B10944.201;39996 B10944.180;35462 B10944.212;40360 B10944.185;40403 B1094\
    4.204;40458 B10944.186;40404 B10944.213;40459 B10944.187;40499 B10944.205;40545 B10944.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-160451) 67108864, degreeTerms% "09147 1;09\
    149 -1;21956 -1;22952 -1;26632 -1;27098 -1;26636 -1;27102 -1;30999 -1;31172 -1;25325 -1;30\
    480 -1;35144 -1;36891 -1;35156 -1;36902 -1;38021 -1;38060 -1;32366 -1;38487 -1;39176 -1;39\
    254 -1;39178 -1;39256 -1;39936 -1;39997 -1;35462 -1;40360 -1;40403 -1;40458 -1;40404 -1;40\
    459 -1;40499 -1;40545 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09149 B10944.156;21956 B10944.214;22952 B10944.165;26632 B10944.194;27098 B10944.166;26636 B10\
    944.215;27102 B10944.167;30999 B10944.195;31172 B10944.168;25325 B10944.208;30480 B10944.169;3\
    5144 B10944.196;36891 B10944.170;35156 B10944.209;36902 B10944.171;38021 B10944.197;38060 B109\
    44.172;32366 B10944.216;38487 B10944.181;39176 B10944.202;39254 B10944.182;39178 B10944.217;39\
    256 B10944.183;39936 B10944.203;39997 B10944.184;35462 B10944.212;40360 B10944.185;40403 B1094\
    4.204;40458 B10944.186;40404 B10944.213;40459 B10944.187;40499 B10944.205;40545 B10944.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11104


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09147 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-184395) 33554432, degreeTerms% "09147 1;09148 -\
    1;30412 -1;34791 -1;34929 -1;35276 -1;34932 -1;35277 -1;35896 -1;36020 -1;32340 -1;38486 -1;39\
    175 -1;39253 -1;39177 -1;39255 -1;39935 -1;39996 -1;32366 -1;38487 -1;39176 -1;39254 -1;39178 \
    -1;39256 -1;39936 -1;39997 -1;35462 -1;40360 -1;40403 -1;40458 -1;40404 -1;40459 -1;40499 -1;4\
    0545 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09148 B10944.156;30412 B10944.218;34791 B10944.173;34929 B10944.198;35276 B10944.174;34932 B10\
    944.219;35277 B10944.175;35896 B10944.199;36020 B10944.176;32340 B10944.210;38486 B10944.177;3\
    9175 B10944.200;39253 B10944.178;39177 B10944.211;39255 B10944.179;39935 B10944.201;39996 B109\
    44.180;32366 B10944.216;38487 B10944.181;39176 B10944.202;39254 B10944.182;39178 B10944.217;39\
    256 B10944.183;39936 B10944.203;39997 B10944.184;35462 B10944.212;40360 B10944.185;40403 B1094\
    4.204;40458 B10944.186;40404 B10944.213;40459 B10944.187;40499 B10944.205;40545 B10944.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1690165) 67108864, degreeTerms% "03090 1;03091 \
    -1;09160 -1;11120 -1;11248 -1;11790 -1;12879 -1;14686 -1;14829 -1;15455 -1;13009 -1;14724 -1;1\
    4872 -1;15488 -1;14493 -1;15128 -1;15198 -1;15633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03091 B10944.124;09160 B10944.125;12879 B10944.126;13009 B10944.127;14493 B10944.237;11120 B10\
    944.129;14686 B10944.130;14724 B10944.222;15128 B10944.132;11248 B10944.133;14829 B10944.134;1\
    4872 B10944.135;15198 B10944.227;11790 B10944.137;15455 B10944.138;15488 B10944.225;15633 B109\
    44.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2918779) 67108864, degreeTerms% "03090 1;03096 \
    -1;08339 -1;11120 -1;10999 -1;11790 -1;10413 -1;14686 -1;13827 -1;15455 -1;10623 -1;14724 -1;1\
    3966 -1;15488 -1;11482 -1;15128 -1;14328 -1;15633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03096 B10944.124;08339 B10944.142;10413 B10944.143;10623 B10944.144;11482 B10944.145;10999 B10\
    944.146;13827 B10944.147;13966 B10944.148;14328 B10944.149;11120 B10944.129;14686 B10944.130;1\
    4724 B10944.222;15128 B10944.132;11790 B10944.137;15455 B10944.138;15488 B10944.225;15633 B109\
    44.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-748893) 67108864, degreeTerms% "03090 1;03093 -\
    1;08440 -1;11248 -1;10999 -1;11790 -1;10476 -1;14829 -1;13827 -1;15455 -1;10707 -1;14872 -1;13\
    966 -1;15488 -1;11526 -1;15198 -1;14328 -1;15633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03093 B10944.124;08440 B10944.228;10476 B10944.152;10707 B10944.155;11526 B10944.153;10999 B10\
    944.146;13827 B10944.147;13966 B10944.148;14328 B10944.149;11248 B10944.133;14829 B10944.134;1\
    4872 B10944.135;15198 B10944.227;11790 B10944.137;15455 B10944.138;15488 B10944.225;15633 B109\
    44.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-482877) 16777216, degreeTerms% "03090 1;03105 -\
    1;06657 -1;12879 -1;10413 -1;14686 -1;10476 -1;14829 -1;13827 -1;15455 -1;08068 -1;14493 -1;11\
    482 -1;15128 -1;11526 -1;15198 -1;14328 -1;15633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03105 B10944.124;06657 B10944.150;08068 B10944.240;10413 B10944.143;11482 B10944.145;10476 B10\
    944.152;11526 B10944.153;13827 B10944.147;14328 B10944.149;12879 B10944.126;14493 B10944.237;1\
    4686 B10944.130;15128 B10944.132;14829 B10944.134;15198 B10944.227;15455 B10944.138;15633 B109\
    44.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03090 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-963379) 33554432, degreeTerms% "03090 1;03100 -\
    1;06768 -1;13009 -1;10623 -1;14724 -1;10707 -1;14872 -1;13966 -1;15488 -1;08068 -1;14493 -1;11\
    482 -1;15128 -1;11526 -1;15198 -1;14328 -1;15633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03100 B10944.124;06768 B10944.154;08068 B10944.240;10623 B10944.144;11482 B10944.145;10707 B10\
    944.155;11526 B10944.153;13966 B10944.148;14328 B10944.149;13009 B10944.127;14493 B10944.237;1\
    4724 B10944.222;15128 B10944.132;14872 B10944.135;15198 B10944.227;15488 B10944.225;15633 B109\
    44.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2288811) 33554432, degreeTerms% "09154 1;09\
    160 -1;17863 -1;19751 -1;19758 -1;21037 -1;22942 -1;27090 -1;27112 -1;31174 -1;22953 -1;27\
    103 -1;27117 -1;31181 -1;30474 -1;36888 -1;36907 -1;38061 -1;34793 -1;35283 -1;35288 -1;36\
    027 -1;38488 -1;39257 -1;39264 -1;39998 -1;38492 -1;39261 -1;39266 -1;40002 -1;40361 -1;40\
    460 -1;40464 -1;40546 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09160 B10944.156;17863 B10944.157;19751 B10944.158;19758 B10944.159;21037 B10944.160;22942 B10\
    944.161;27090 B10944.162;27112 B10944.163;31174 B10944.164;22953 B10944.165;27103 B10944.166;2\
    7117 B10944.167;31181 B10944.168;30474 B10944.169;36888 B10944.170;36907 B10944.171;38061 B109\
    44.172;34793 B10944.173;35283 B10944.174;35288 B10944.175;36027 B10944.176;38488 B10944.177;39\
    257 B10944.178;39264 B10944.179;39998 B10944.180;38492 B10944.181;39261 B10944.182;39266 B1094\
    4.183;40002 B10944.184;40361 B10944.185;40460 B10944.186;40464 B10944.187;40546 B10944.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1980615) 33554432, degreeTerms% "09154 1;09\
    159 -1;18865 -1;19751 -1;20945 -1;21037 -1;26624 -1;27090 -1;31001 -1;31174 -1;26637 -1;27\
    103 -1;31013 -1;31181 -1;35138 -1;36888 -1;38023 -1;38061 -1;34940 -1;35283 -1;35903 -1;36\
    027 -1;39179 -1;39257 -1;39937 -1;39998 -1;39183 -1;39261 -1;39941 -1;40002 -1;40405 -1;40\
    460 -1;40500 -1;40546 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09159 B10944.156;18865 B10944.190;19751 B10944.158;20945 B10944.191;21037 B10944.160;26624 B10\
    944.192;27090 B10944.162;31001 B10944.193;31174 B10944.164;26637 B10944.194;27103 B10944.166;3\
    1013 B10944.195;31181 B10944.168;35138 B10944.196;36888 B10944.170;38023 B10944.197;38061 B109\
    44.172;34940 B10944.198;35283 B10944.174;35903 B10944.199;36027 B10944.176;39179 B10944.200;39\
    257 B10944.178;39937 B10944.201;39998 B10944.180;39183 B10944.202;39261 B10944.182;39941 B1094\
    4.203;40002 B10944.184;40405 B10944.204;40460 B10944.186;40500 B10944.205;40546 B10944.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3237243) 67108864, degreeTerms% "09154 1;09\
    158 -1;18884 -1;19758 -1;20945 -1;21037 -1;26646 -1;27112 -1;31001 -1;31174 -1;26651 -1;27\
    117 -1;31013 -1;31181 -1;35152 -1;36907 -1;38023 -1;38061 -1;34957 -1;35288 -1;35903 -1;36\
    027 -1;39186 -1;39264 -1;39937 -1;39998 -1;39188 -1;39266 -1;39941 -1;40002 -1;40409 -1;40\
    464 -1;40500 -1;40546 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09158 B10944.156;18884 B10944.229;19758 B10944.159;20945 B10944.191;21037 B10944.160;26646 B10\
    944.207;27112 B10944.163;31001 B10944.193;31174 B10944.164;26651 B10944.215;27117 B10944.167;3\
    1013 B10944.195;31181 B10944.168;35152 B10944.209;36907 B10944.171;38023 B10944.197;38061 B109\
    44.172;34957 B10944.219;35288 B10944.175;35903 B10944.199;36027 B10944.176;39186 B10944.211;39\
    264 B10944.179;39937 B10944.201;39998 B10944.180;39188 B10944.217;39266 B10944.183;39941 B1094\
    4.203;40002 B10944.184;40409 B10944.213;40464 B10944.187;40500 B10944.205;40546 B10944.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-738089) 67108864, degreeTerms% "09154 1;09157 -\
    1;21934 -1;22942 -1;26624 -1;27090 -1;26646 -1;27112 -1;31001 -1;31174 -1;25318 -1;30474 -1;35\
    138 -1;36888 -1;35152 -1;36907 -1;38023 -1;38061 -1;32331 -1;38488 -1;39179 -1;39257 -1;39186 \
    -1;39264 -1;39937 -1;39998 -1;35455 -1;40361 -1;40405 -1;40460 -1;40409 -1;40464 -1;40500 -1;4\
    0546 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09157 B10944.156;21934 B10944.206;22942 B10944.161;26624 B10944.192;27090 B10944.162;26646 B10\
    944.207;27112 B10944.163;31001 B10944.193;31174 B10944.164;25318 B10944.208;30474 B10944.169;3\
    5138 B10944.196;36888 B10944.170;35152 B10944.209;36907 B10944.171;38023 B10944.197;38061 B109\
    44.172;32331 B10944.210;38488 B10944.177;39179 B10944.200;39257 B10944.178;39186 B10944.211;39\
    264 B10944.179;39937 B10944.201;39998 B10944.180;35455 B10944.212;40361 B10944.185;40405 B1094\
    4.204;40460 B10944.186;40409 B10944.213;40464 B10944.187;40500 B10944.205;40546 B10944.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1765383) 67108864, degreeTerms% "09154 1;0\
    9156 -1;21954 -1;22953 -1;26637 -1;27103 -1;26651 -1;27117 -1;31013 -1;31181 -1;25318 -1;3\
    0474 -1;35138 -1;36888 -1;35152 -1;36907 -1;38023 -1;38061 -1;32363 -1;38492 -1;39183 -1;3\
    9261 -1;39188 -1;39266 -1;39941 -1;40002 -1;35455 -1;40361 -1;40405 -1;40460 -1;40409 -1;4\
    0464 -1;40500 -1;40546 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09156 B10944.156;21954 B10944.214;22953 B10944.165;26637 B10944.194;27103 B10944.166;26651 B10\
    944.215;27117 B10944.167;31013 B10944.195;31181 B10944.168;25318 B10944.208;30474 B10944.169;3\
    5138 B10944.196;36888 B10944.170;35152 B10944.209;36907 B10944.171;38023 B10944.197;38061 B109\
    44.172;32363 B10944.216;38492 B10944.181;39183 B10944.202;39261 B10944.182;39188 B10944.217;39\
    266 B10944.183;39941 B10944.203;40002 B10944.184;35455 B10944.212;40361 B10944.185;40405 B1094\
    4.204;40460 B10944.186;40409 B10944.213;40464 B10944.187;40500 B10944.205;40546 B10944.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09154 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1890889) 67108864, degreeTerms% "09154 1;0\
    9155 -1;30406 -1;34793 -1;34940 -1;35283 -1;34957 -1;35288 -1;35903 -1;36027 -1;32331 -1;3\
    8488 -1;39179 -1;39257 -1;39186 -1;39264 -1;39937 -1;39998 -1;32363 -1;38492 -1;39183 -1;3\
    9261 -1;39188 -1;39266 -1;39941 -1;40002 -1;35455 -1;40361 -1;40405 -1;40460 -1;40409 -1;4\
    0464 -1;40500 -1;40546 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09155 B10944.156;30406 B10944.218;34793 B10944.173;34940 B10944.198;35283 B10944.174;34957 B10\
    944.219;35288 B10944.175;35903 B10944.199;36027 B10944.176;32331 B10944.210;38488 B10944.177;3\
    9179 B10944.200;39257 B10944.178;39186 B10944.211;39264 B10944.179;39937 B10944.201;39998 B109\
    44.180;32363 B10944.216;38492 B10944.181;39183 B10944.202;39261 B10944.182;39188 B10944.217;39\
    266 B10944.183;39941 B10944.203;40002 B10944.184;35455 B10944.212;40361 B10944.185;40405 B1094\
    4.204;40460 B10944.186;40409 B10944.213;40464 B10944.187;40500 B10944.205;40546 B10944.188"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2196667) 67108864, degreeTerms% "03148 1;0\
    3149 -1;09166 -1;11126 -1;11254 -1;11796 -1;12913 -2;14692 -2;14847 -2;15468 -2;14509 -1;1\
    5154 -1;15210 -1;15653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03149 B10944.124;09166 B10944.125;12913 B10944.126;12913 B10944.127;14509 B10944.237;11126 B10\
    944.129;14692 B10944.238;14692 B10944.222;15154 B10944.132;11254 B10944.133;14847 B10944.134;1\
    4847 B10944.135;15210 B10944.227;11796 B10944.137;15468 B10944.224;15468 B10944.225;15653 B109\
    44.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4133399) 67108864, degreeTerms% "03148 1;0\
    3154 -1;08346 -1;11126 -1;11005 -1;11796 -1;10441 -2;14692 -2;13854 -2;15468 -2;11501 -1;1\
    5154 -1;14346 -1;15653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03154 B10944.124;08346 B10944.142;10441 B10944.143;10441 B10944.144;11501 B10944.145;11005 B10\
    944.146;13854 B10944.147;13854 B10944.148;14346 B10944.149;11126 B10944.129;14692 B10944.238;1\
    4692 B10944.222;15154 B10944.132;11796 B10944.137;15468 B10944.224;15468 B10944.225;15653 B109\
    44.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-789081) 67108864, degreeTerms% "03148 1;03151 \
    -1;08454 -1;11254 -1;11005 -1;11796 -1;10518 -2;14847 -2;13854 -2;15468 -2;11546 -1;15210 -1;1\
    4346 -1;15653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03151 B10944.124;08454 B10944.228;10518 B10944.152;10518 B10944.155;11546 B10944.153;11005 B10\
    944.146;13854 B10944.147;13854 B10944.148;14346 B10944.149;11254 B10944.133;14847 B10944.134;1\
    4847 B10944.135;15210 B10944.227;11796 B10944.137;15468 B10944.224;15468 B10944.225;15653 B109\
    44.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-443869) 16777216, degreeTerms% "03148 1;03158 \
    -1;06684 -1;12913 -1;10441 -1;14692 -1;10518 -1;14847 -1;13854 -1;15468 -1;08086 -1;14509 -1;1\
    1501 -1;15154 -1;11546 -1;15210 -1;14346 -1;15653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03158 B10944.220;06684 B10944.150;08086 B10944.240;10441 B10944.143;11501 B10944.145;10518 B10\
    944.152;11546 B10944.153;13854 B10944.147;14346 B10944.149;12913 B10944.126;14509 B10944.237;1\
    4692 B10944.238;15154 B10944.132;14847 B10944.134;15210 B10944.227;15468 B10944.224;15653 B109\
    44.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11120


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03148 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-443869) 16777216, degreeTerms% "03148 1;03158 -\
    1;06684 -1;12913 -1;10441 -1;14692 -1;10518 -1;14847 -1;13854 -1;15468 -1;08086 -1;14509 -1;11\
    501 -1;15154 -1;11546 -1;15210 -1;14346 -1;15653 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03158 B10944.220;06684 B10944.150;08086 B10944.240;10441 B10944.143;11501 B10944.145;10518 B10\
    944.152;11546 B10944.153;13854 B10944.147;14346 B10944.149;12913 B10944.126;14509 B10944.237;1\
    4692 B10944.238;15154 B10944.132;14847 B10944.134;15210 B10944.227;15468 B10944.224;15653 B109\
    44.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3594415) 67108864, degreeTerms% "09161 1;09166 \
    -1;17864 -1;19752 -1;19759 -1;21038 -1;22946 -2;27092 -2;27114 -2;31176 -2;30477 -1;36889 -1;3\
    6908 -1;38062 -1;34794 -1;35284 -1;35289 -1;36028 -1;38489 -2;39258 -2;39265 -2;39999 -2;4036\
    2 -1;40461 -1;40465 -1;40547 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09166 B10944.156;17864 B10944.157;19752 B10944.158;19759 B10944.159;21038 B10944.160;22946 B10\
    944.161;27092 B10944.162;27114 B10944.163;31176 B10944.164;22946 B10944.165;27092 B10944.166;2\
    7114 B10944.167;31176 B10944.168;30477 B10944.169;36889 B10944.170;36908 B10944.171;38062 B109\
    44.172;34794 B10944.173;35284 B10944.174;35289 B10944.175;36028 B10944.176;38489 B10944.177;39\
    258 B10944.178;39265 B10944.179;39999 B10944.180;38489 B10944.181;39258 B10944.182;39265 B1094\
    4.183;39999 B10944.184;40362 B10944.185;40461 B10944.186;40465 B10944.187;40547 B10944.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-130447) 4194304, degreeTerms% "09161 1;0916\
    5 -1;18866 -1;19752 -1;20946 -1;21038 -1;26626 -2;27092 -2;31003 -2;31176 -2;35141 -1;3688\
    9 -1;38024 -1;38062 -1;34941 -1;35284 -1;35904 -1;36028 -1;39180 -2;39258 -2;39938 -2;3999\
    9 -2;40406 -1;40461 -1;40501 -1;40547 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09165 B10944.156;18866 B10944.190;19752 B10944.158;20946 B10944.191;21038 B10944.160;26626 B10\
    944.192;27092 B10944.162;31003 B10944.193;31176 B10944.164;26626 B10944.194;27092 B10944.166;3\
    1003 B10944.195;31176 B10944.168;35141 B10944.196;36889 B10944.170;38024 B10944.197;38062 B109\
    44.172;34941 B10944.198;35284 B10944.174;35904 B10944.199;36028 B10944.176;39180 B10944.200;39\
    258 B10944.178;39938 B10944.201;39999 B10944.180;39180 B10944.202;39258 B10944.182;39938 B1094\
    4.203;39999 B10944.184;40406 B10944.204;40461 B10944.186;40501 B10944.205;40547 B10944.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1644045) 67108864, degreeTerms% "09161 1;09164 \
    -1;18885 -1;19759 -1;20946 -1;21038 -1;26648 -2;27114 -2;31003 -2;31176 -2;35154 -1;36908 -1;3\
    8024 -1;38062 -1;34958 -1;35289 -1;35904 -1;36028 -1;39187 -2;39265 -2;39938 -2;39999 -2;4041\
    0 -1;40465 -1;40501 -1;40547 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09164 B10944.156;18885 B10944.229;19759 B10944.159;20946 B10944.191;21038 B10944.160;26648 B10\
    944.207;27114 B10944.163;31003 B10944.193;31176 B10944.164;26648 B10944.215;27114 B10944.167;3\
    1003 B10944.195;31176 B10944.168;35154 B10944.209;36908 B10944.171;38024 B10944.197;38062 B109\
    44.172;34958 B10944.219;35289 B10944.175;35904 B10944.199;36028 B10944.176;39187 B10944.211;39\
    265 B10944.179;39938 B10944.201;39999 B10944.180;39187 B10944.217;39265 B10944.183;39938 B1094\
    4.203;39999 B10944.184;40410 B10944.213;40465 B10944.187;40501 B10944.205;40547 B10944.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (177711) 33554432, degreeTerms% "09161 1;0916\
    3 -1;21939 -1;22946 -1;26626 -1;27092 -1;26648 -1;27114 -1;31003 -1;31176 -1;25321 -1;3047\
    7 -1;35141 -1;36889 -1;35154 -1;36908 -1;38024 -1;38062 -1;32337 -1;38489 -1;39180 -1;3925\
    8 -1;39187 -1;39265 -1;39938 -1;39999 -1;35458 -1;40362 -1;40406 -1;40461 -1;40410 -1;4046\
    5 -1;40501 -1;40547 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09163 B10944.221;21939 B10944.206;22946 B10944.161;26626 B10944.192;27092 B10944.162;26648 B10\
    944.207;27114 B10944.163;31003 B10944.193;31176 B10944.164;25321 B10944.208;30477 B10944.169;3\
    5141 B10944.196;36889 B10944.170;35154 B10944.209;36908 B10944.171;38024 B10944.197;38062 B109\
    44.172;32337 B10944.210;38489 B10944.177;39180 B10944.200;39258 B10944.178;39187 B10944.211;39\
    265 B10944.179;39938 B10944.201;39999 B10944.180;35458 B10944.212;40362 B10944.185;40406 B1094\
    4.204;40461 B10944.186;40410 B10944.213;40465 B10944.187;40501 B10944.205;40547 B10944.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (177711) 33554432, degreeTerms% "09161 1;0916\
    3 -1;21939 -1;22946 -1;26626 -1;27092 -1;26648 -1;27114 -1;31003 -1;31176 -1;25321 -1;3047\
    7 -1;35141 -1;36889 -1;35154 -1;36908 -1;38024 -1;38062 -1;32337 -1;38489 -1;39180 -1;3925\
    8 -1;39187 -1;39265 -1;39938 -1;39999 -1;35458 -1;40362 -1;40406 -1;40461 -1;40410 -1;4046\
    5 -1;40501 -1;40547 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09161 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1813937) 33554432, degreeTerms% "09161 1;09162 \
    -1;30409 -1;34794 -1;34941 -1;35284 -1;34958 -1;35289 -1;35904 -1;36028 -1;32337 -2;38489 -2;3\
    9180 -2;39258 -2;39187 -2;39265 -2;39938 -2;39999 -2;35458 -1;40362 -1;40406 -1;40461 -1;4041\
    0 -1;40465 -1;40501 -1;40547 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09162 B10944.156;30409 B10944.218;34794 B10944.173;34941 B10944.198;35284 B10944.174;34958 B10\
    944.219;35289 B10944.175;35904 B10944.199;36028 B10944.176;32337 B10944.210;38489 B10944.177;3\
    9180 B10944.200;39258 B10944.178;39187 B10944.211;39265 B10944.179;39938 B10944.201;39999 B109\
    44.180;32337 B10944.216;38489 B10944.181;39180 B10944.202;39258 B10944.182;39187 B10944.217;39\
    265 B10944.183;39938 B10944.203;39999 B10944.184;35458 B10944.212;40362 B10944.185;40406 B1094\
    4.204;40461 B10944.186;40410 B10944.213;40465 B10944.187;40501 B10944.205;40547 B10944.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03111 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2011991) 33554432, degreeTerms% "03111 1;03112 \
    -1;09172 -1;11161 -2;11802 -1;12885 -1;14705 -2;15459 -1;13015 -1;14777 -2;15494 -1;14504 -1;1\
    5147 -2;15640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03112 B10944.124;09172 B10944.125;12885 B10944.126;13015 B10944.127;14504 B10944.237;11161 B10\
    944.129;14705 B10944.130;14777 B10944.222;15147 B10944.132;11161 B10944.133;14705 B10944.134;1\
    4777 B10944.223;15147 B10944.136;11802 B10944.137;15459 B10944.138;15494 B10944.225;15640 B109\
    44.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03111 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1467453) 67108864, degreeTerms% "03111 1;03114 \
    -1;08366 -1;11161 -1;11019 -1;11802 -1;10420 -1;14705 -1;13834 -1;15459 -1;10644 -1;14777 -1;1\
    3973 -1;15494 -1;11488 -1;15147 -1;14334 -1;15640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03114 B10944.141;08366 B10944.142;10420 B10944.143;10644 B10944.144;11488 B10944.145;11019 B10\
    944.146;13834 B10944.147;13973 B10944.148;14334 B10944.149;11161 B10944.129;14705 B10944.130;1\
    4777 B10944.222;15147 B10944.132;11802 B10944.137;15459 B10944.138;15494 B10944.225;15640 B109\
    44.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1467453) 67108864, degreeTerms% "03111 1;03114 \
    -1;08366 -1;11161 -1;11019 -1;11802 -1;10420 -1;14705 -1;13834 -1;15459 -1;10644 -1;14777 -1;1\
    3973 -1;15494 -1;11488 -1;15147 -1;14334 -1;15640 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03111 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (271) 131072, degreeTerms% "03111 1;03122 -1;066\
    64 -1;12885 -1;10420 -2;14705 -2;13834 -1;15459 -1;08074 -1;14504 -1;11488 -2;15147 -2;14334 -\
    1;15640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03122 B10944.124;06664 B10944.150;08074 B10944.240;10420 B10944.143;11488 B10944.145;10420 B10\
    944.152;11488 B10944.153;13834 B10944.147;14334 B10944.149;12885 B10944.126;14504 B10944.237;1\
    4705 B10944.130;15147 B10944.132;14705 B10944.134;15147 B10944.136;15459 B10944.138;15640 B109\
    44.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03111 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-963561) 67108864, degreeTerms% "03111 1;03118 \
    -1;06775 -1;13015 -1;10644 -2;14777 -2;13973 -1;15494 -1;08074 -1;14504 -1;11488 -2;15147 -2;1\
    4334 -1;15640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03118 B10944.124;06775 B10944.154;08074 B10944.240;10644 B10944.144;11488 B10944.145;10644 B10\
    944.155;11488 B10944.153;13973 B10944.148;14334 B10944.149;13015 B10944.127;14504 B10944.237;1\
    4777 B10944.222;15147 B10944.132;14777 B10944.223;15147 B10944.136;15494 B10944.225;15640 B109\
    44.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-6402243) 67108864, degreeTerms% "09167 1;0\
    9172 -1;17865 -1;19754 -2;21039 -1;22943 -1;27094 -2;31177 -1;22954 -1;27107 -2;31182 -1;3\
    0475 -1;36893 -2;38063 -1;34795 -1;35285 -2;36029 -1;38490 -1;39259 -2;40000 -1;38493 -1;3\
    9263 -2;40003 -1;40363 -1;40462 -2;40548 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09172 B10944.156;17865 B10944.157;19754 B10944.158;19754 B10944.159;21039 B10944.160;22943 B10\
    944.161;27094 B10944.162;27094 B10944.163;31177 B10944.164;22954 B10944.165;27107 B10944.166;2\
    7107 B10944.167;31182 B10944.168;30475 B10944.169;36893 B10944.170;36893 B10944.171;38063 B109\
    44.172;34795 B10944.173;35285 B10944.174;35285 B10944.175;36029 B10944.176;38490 B10944.177;39\
    259 B10944.178;39259 B10944.179;40000 B10944.180;38493 B10944.181;39263 B10944.182;39263 B1094\
    4.183;40003 B10944.184;40363 B10944.185;40462 B10944.186;40462 B10944.187;40548 B10944.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-243887) 33554432, degreeTerms% "09167 1;09\
    171 -1;18871 -1;19754 -1;20948 -1;21039 -1;26628 -1;27094 -1;31004 -1;31177 -1;26641 -1;27\
    107 -1;31014 -1;31182 -1;35140 -1;36893 -1;38025 -1;38063 -1;34945 -1;35285 -1;35905 -1;36\
    029 -1;39181 -1;39259 -1;39939 -1;40000 -1;39185 -1;39263 -1;39942 -1;40003 -1;40407 -1;40\
    462 -1;40502 -1;40548 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09171 B10944.189;18871 B10944.190;19754 B10944.158;20948 B10944.191;21039 B10944.160;26628 B10\
    944.192;27094 B10944.162;31004 B10944.193;31177 B10944.164;26641 B10944.194;27107 B10944.166;3\
    1014 B10944.195;31182 B10944.168;35140 B10944.196;36893 B10944.170;38025 B10944.197;38063 B109\
    44.172;34945 B10944.198;35285 B10944.174;35905 B10944.199;36029 B10944.176;39181 B10944.200;39\
    259 B10944.178;39939 B10944.201;40000 B10944.180;39185 B10944.202;39263 B10944.182;39942 B1094\
    4.203;40003 B10944.184;40407 B10944.204;40462 B10944.186;40502 B10944.205;40548 B10944.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-243887) 33554432, degreeTerms% "09167 1;09\
    171 -1;18871 -1;19754 -1;20948 -1;21039 -1;26628 -1;27094 -1;31004 -1;31177 -1;26641 -1;27\
    107 -1;31014 -1;31182 -1;35140 -1;36893 -1;38025 -1;38063 -1;34945 -1;35285 -1;35905 -1;36\
    029 -1;39181 -1;39259 -1;39939 -1;40000 -1;39185 -1;39263 -1;39942 -1;40003 -1;40407 -1;40\
    462 -1;40502 -1;40548 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-4433745) 67108864, degreeTerms% "09167 1;0\
    9170 -1;21935 -1;22943 -1;26628 -2;27094 -2;31004 -1;31177 -1;25319 -1;30475 -1;35140 -2;3\
    6893 -2;38025 -1;38063 -1;32332 -1;38490 -1;39181 -2;39259 -2;39939 -1;40000 -1;35456 -1;4\
    0363 -1;40407 -2;40462 -2;40502 -1;40548 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09170 B10944.156;21935 B10944.206;22943 B10944.161;26628 B10944.192;27094 B10944.162;26628 B10\
    944.207;27094 B10944.163;31004 B10944.193;31177 B10944.164;25319 B10944.208;30475 B10944.169;3\
    5140 B10944.196;36893 B10944.170;35140 B10944.209;36893 B10944.171;38025 B10944.197;38063 B109\
    44.172;32332 B10944.210;38490 B10944.177;39181 B10944.200;39259 B10944.178;39181 B10944.211;39\
    259 B10944.179;39939 B10944.201;40000 B10944.180;35456 B10944.212;40363 B10944.185;40407 B1094\
    4.204;40462 B10944.186;40407 B10944.213;40462 B10944.187;40502 B10944.205;40548 B10944.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11120
end
end
end

/- ENReplay.Batches.Degree.B0174 -/
section
/- ENReplay.Batches.Degree.B0174 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11136


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-17823363) 67108864, degreeTerms% "09167 1;0\
    9169 -1;21955 -1;22954 -1;26641 -2;27107 -2;31014 -1;31182 -1;25319 -1;30475 -1;35140 -2;3\
    6893 -2;38025 -1;38063 -1;32364 -1;38493 -1;39185 -2;39263 -2;39942 -1;40003 -1;35456 -1;4\
    0363 -1;40407 -2;40462 -2;40502 -1;40548 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09169 B11136.0;21955 B11136.1;22954 B11136.2;26641 B11136.3;27107 B11136.4;26641 B11136.5;2710\
    7 B11136.6;31014 B11136.7;31182 B11136.8;25319 B11136.9;30475 B11136.10;35140 B11136.11;36893 \
    B11136.12;35140 B11136.13;36893 B11136.14;38025 B11136.15;38063 B11136.16;32364 B11136.17;3849\
    3 B11136.18;39185 B11136.19;39263 B11136.20;39185 B11136.21;39263 B11136.22;39942 B11136.23;40\
    003 B11136.24;35456 B11136.25;40363 B11136.26;40407 B11136.27;40462 B11136.28;40407 B11136.29;\
    40462 B11136.30;40502 B11136.31;40548 B11136.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3938679) 67108864, degreeTerms% "09167 1;09168 \
    -1;30407 -1;34795 -1;34945 -2;35285 -2;35905 -1;36029 -1;32332 -1;38490 -1;39181 -2;39259 -2;3\
    9939 -1;40000 -1;32364 -1;38493 -1;39185 -2;39263 -2;39942 -1;40003 -1;35456 -1;40363 -1;4040\
    7 -2;40462 -2;40502 -1;40548 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09168 B11136.0;30407 B11136.33;34795 B11136.34;34945 B11136.35;35285 B11136.36;34945 B111\
      36.37;35285 B11136.38;35905 B11136.39;36029 B11136.40;32332 B11136.41;38490 B11136.42;39\
      181 B11136.43;39259 B11136.44;39181 B11136.45;39259 B11136.46;39939 B11136.47;40000 B111\
      36.48;32364 B11136.17;38493 B11136.18;39185 B11136.19;39263 B11136.20;39185 B11136.21;39\
      263 B11136.22;39942 B11136.23;40003 B11136.24;35456 B11136.25;40363 B11136.26;40407 B111\
      36.27;40462 B11136.28;40407 B11136.29;40462 B11136.30;40502 B11136.31;40548 B11136.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2107067) 33554432, degreeTerms% "03164 1;03165 \
    -1;09177 -1;11168 -2;11807 -1;12920 -2;14716 -2;14749 -2;15478 -2;14518 -1;15171 -2;15659 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03165 B11136.49;09177 B11136.50;12920 B11136.51;12920 B11136.52;14518 B11136.53;11168 B11136.5\
    4;14716 B11136.55;14749 B11136.56;15171 B11136.57;11168 B11136.58;14749 B11136.59;14716 B11136\
    .60;15171 B11136.61;11807 B11136.62;15478 B11136.63;15478 B11136.64;15659 B11136.65"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3359677) 67108864, degreeTerms% "03164 1;03167 \
    -1;08380 -1;11168 -1;11024 -1;11807 -1;10462 -1;14716 -1;13861 -2;15478 -2;10497 -1;14749 -1;1\
    1506 -1;15171 -1;14351 -1;15659 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03167 B11136.66;08380 B11136.67;10462 B11136.68;10497 B11136.69;11506 B11136.70;11024 B11136.7\
    1;13861 B11136.72;13861 B11136.73;14351 B11136.74;11168 B11136.54;14716 B11136.55;14749 B11136\
    .56;15171 B11136.57;11807 B11136.62;15478 B11136.63;15478 B11136.64;15659 B11136.65"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3359677) 67108864, degreeTerms% "03164 1;03167 \
    -1;08380 -1;11168 -1;11024 -1;11807 -1;10497 -1;14749 -1;13861 -2;15478 -2;10462 -1;14716 -1;1\
    1506 -1;15171 -1;14351 -1;15659 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03167 B11136.66;08380 B11136.67;10462 B11136.68;10497 B11136.69;11506 B11136.70;11024 B11136.7\
    1;13861 B11136.72;13861 B11136.73;14351 B11136.74;11168 B11136.54;14716 B11136.55;14749 B11136\
    .56;15171 B11136.57;11807 B11136.62;15478 B11136.63;15478 B11136.64;15659 B11136.65"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-94553) 8388608, degreeTerms% "03164 1;03171 -1;\
    06691 -1;12920 -1;10462 -1;14716 -1;10497 -1;14749 -1;13861 -1;15478 -1;08091 -1;14518 -1;1150\
    6 -2;15171 -2;14351 -1;15659 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03171 B11136.66;06691 B11136.75;08091 B11136.76;10462 B11136.68;11506 B11136.70;10497 B11136.7\
    7;11506 B11136.78;13861 B11136.72;14351 B11136.74;12920 B11136.51;14518 B11136.53;14716 B11136\
    .55;15171 B11136.57;14749 B11136.59;15171 B11136.61;15478 B11136.63;15659 B11136.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-94553) 8388608, degreeTerms% "03164 1;03171 -1;\
    06691 -1;12920 -1;10497 -1;14749 -1;10462 -1;14716 -1;13861 -1;15478 -1;08091 -1;14518 -1;1150\
    6 -2;15171 -2;14351 -1;15659 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03171 B11136.66;06691 B11136.75;08091 B11136.76;10462 B11136.68;11506 B11136.70;10497 B11136.7\
    7;11506 B11136.78;13861 B11136.72;14351 B11136.74;12920 B11136.51;14518 B11136.53;14716 B11136\
    .55;15171 B11136.57;14749 B11136.59;15171 B11136.61;15478 B11136.63;15659 B11136.65"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2211499) 33554432, degreeTerms% "09173 1;09177 \
    -1;17866 -1;19755 -2;21040 -1;22947 -2;27096 -2;27105 -2;31179 -2;30478 -1;36895 -2;38064 -1;3\
    4796 -1;35286 -2;36030 -1;38491 -2;39260 -2;39262 -2;40001 -2;40364 -1;40463 -2;40549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09177 B11136.0;17866 B11136.79;19755 B11136.80;19755 B11136.81;21040 B11136.82;22947 B111\
      36.83;27096 B11136.84;27105 B11136.85;31179 B11136.86;22947 B11136.87;27105 B11136.4;270\
      96 B11136.6;31179 B11136.88;30478 B11136.10;36895 B11136.12;36895 B11136.89;38064 B11136\
      .16;34796 B11136.34;35286 B11136.36;35286 B11136.90;36030 B11136.40;38491 B11136.42;3926\
      0 B11136.44;39262 B11136.46;40001 B11136.48;38491 B11136.91;39262 B11136.20;39260 B11136\
      .22;40001 B11136.92;40364 B11136.26;40463 B11136.28;40463 B11136.93;40549 B11136.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-876263) 16777216, degreeTerms% "09173 1;09176 -\
    1;18872 -1;19755 -1;20949 -1;21040 -1;26630 -1;27096 -1;31006 -2;31179 -2;26639 -1;27105 -1;35\
    143 -1;36895 -1;38026 -1;38064 -1;34946 -1;35286 -1;35906 -1;36030 -1;39182 -1;39260 -1;39940 \
    -2;40001 -2;39184 -1;39262 -1;40408 -1;40463 -1;40503 -1;40549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09176 B11136.94;18872 B11136.95;19755 B11136.80;20949 B11136.96;21040 B11136.82;26630 B11136.9\
    7;27096 B11136.84;31006 B11136.98;31179 B11136.86;26639 B11136.3;27105 B11136.4;31006 B11136.9\
    9;31179 B11136.88;35143 B11136.11;36895 B11136.12;38026 B11136.15;38064 B11136.16;34946 B11136\
    .35;35286 B11136.36;35906 B11136.39;36030 B11136.40;39182 B11136.43;39260 B11136.44;39940 B111\
    36.47;40001 B11136.48;39184 B11136.19;39262 B11136.20;39940 B11136.100;40001 B11136.92;40408 B\
    11136.27;40463 B11136.28;40503 B11136.31;40549 B11136.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-876263) 16777216, degreeTerms% "09173 1;09176 -\
    1;18872 -1;19755 -1;20949 -1;21040 -1;26639 -1;27105 -1;31006 -2;31179 -2;26630 -1;27096 -1;35\
    143 -1;36895 -1;38026 -1;38064 -1;34946 -1;35286 -1;35906 -1;36030 -1;39184 -1;39262 -1;39940 \
    -2;40001 -2;39182 -1;39260 -1;40408 -1;40463 -1;40503 -1;40549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09176 B11136.94;18872 B11136.95;19755 B11136.80;20949 B11136.96;21040 B11136.82;26630 B11136.9\
    7;27096 B11136.84;31006 B11136.98;31179 B11136.86;26639 B11136.3;27105 B11136.4;31006 B11136.9\
    9;31179 B11136.88;35143 B11136.11;36895 B11136.12;38026 B11136.15;38064 B11136.16;34946 B11136\
    .35;35286 B11136.36;35906 B11136.39;36030 B11136.40;39182 B11136.43;39260 B11136.44;39940 B111\
    36.47;40001 B11136.48;39184 B11136.19;39262 B11136.20;39940 B11136.100;40001 B11136.92;40408 B\
    11136.27;40463 B11136.28;40503 B11136.31;40549 B11136.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2147695) 16777216, degreeTerms% "09173 1;0\
    9175 -1;21940 -1;22947 -1;26630 -1;27096 -1;26639 -1;27105 -1;31006 -1;31179 -1;25322 -1;3\
    0478 -1;35143 -2;36895 -2;38026 -1;38064 -1;32338 -1;38491 -1;39182 -1;39260 -1;39184 -1;3\
    9262 -1;39940 -1;40001 -1;35459 -1;40364 -1;40408 -2;40463 -2;40503 -1;40549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09175 B11136.94;21940 B11136.101;22947 B11136.83;26630 B11136.97;27096 B11136.84;26639 B11136.\
    102;27105 B11136.85;31006 B11136.98;31179 B11136.86;25322 B11136.9;30478 B11136.10;35143 B1113\
    6.11;36895 B11136.12;35143 B11136.103;36895 B11136.89;38026 B11136.15;38064 B11136.16;32338 B1\
    1136.41;38491 B11136.42;39182 B11136.43;39260 B11136.44;39184 B11136.45;39262 B11136.46;39940 \
    B11136.47;40001 B11136.48;35459 B11136.25;40364 B11136.26;40408 B11136.27;40463 B11136.28;4040\
    8 B11136.104;40463 B11136.93;40503 B11136.31;40549 B11136.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2147695) 16777216, degreeTerms% "09173 1;0\
    9175 -1;21940 -1;22947 -1;26639 -1;27105 -1;26630 -1;27096 -1;31006 -1;31179 -1;25322 -1;3\
    0478 -1;35143 -2;36895 -2;38026 -1;38064 -1;32338 -1;38491 -1;39184 -1;39262 -1;39182 -1;3\
    9260 -1;39940 -1;40001 -1;35459 -1;40364 -1;40408 -2;40463 -2;40503 -1;40549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09175 B11136.94;21940 B11136.101;22947 B11136.83;26630 B11136.97;27096 B11136.84;26639 B11136.\
    102;27105 B11136.85;31006 B11136.98;31179 B11136.86;25322 B11136.9;30478 B11136.10;35143 B1113\
    6.11;36895 B11136.12;35143 B11136.103;36895 B11136.89;38026 B11136.15;38064 B11136.16;32338 B1\
    1136.41;38491 B11136.42;39182 B11136.43;39260 B11136.44;39184 B11136.45;39262 B11136.46;39940 \
    B11136.47;40001 B11136.48;35459 B11136.25;40364 B11136.26;40408 B11136.27;40463 B11136.28;4040\
    8 B11136.104;40463 B11136.93;40503 B11136.31;40549 B11136.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-956979) 4194304, degreeTerms% "09173 1;09174 -\
    1;30410 -1;34796 -1;34946 -2;35286 -2;35906 -1;36030 -1;32338 -2;38491 -2;39182 -2;39260 -2;39\
    184 -2;39262 -2;39940 -2;40001 -2;35459 -1;40364 -1;40408 -2;40463 -2;40503 -1;40549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09174 B11136.0;30410 B11136.33;34796 B11136.34;34946 B11136.35;35286 B11136.36;34946 B11136.10\
    5;35286 B11136.90;35906 B11136.39;36030 B11136.40;32338 B11136.41;38491 B11136.42;39182 B11136\
    .43;39260 B11136.44;39184 B11136.45;39262 B11136.46;39940 B11136.47;40001 B11136.48;32338 B111\
    36.106;38491 B11136.91;39184 B11136.19;39262 B11136.20;39182 B11136.21;39260 B11136.22;39940 B\
    11136.100;40001 B11136.92;35459 B11136.25;40364 B11136.26;40408 B11136.27;40463 B11136.28;4040\
    8 B11136.104;40463 B11136.93;40503 B11136.31;40549 B11136.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03527 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-625161) 67108864, degreeTerms% "03527 1;03530 \
    -1;09183 -1;11260 -1;11486 -1;11835 -1;13667 -2;14885 -2;15132 -2;15513 -2;15242 -1;15568 -1;1\
    5801 -1;15835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03530 B11136.107;09183 B11136.108;11260 B11136.109;11486 B11136.110;11835 B11136.111;13667 B11\
    136.112;14885 B11136.113;15132 B11136.114;15513 B11136.115;13667 B11136.116;14885 B11136.117;1\
    5132 B11136.118;15513 B11136.119;15242 B11136.120;15568 B11136.121;15801 B11136.122;15835 B111\
    36.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03527 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-73081) 8388608, degreeTerms% "03527 1;0353\
    4 -1;08482 -1;11260 -1;11304 -1;11835 -1;11343 -2;14885 -2;14958 -2;15513 -2;11861 -1;1556\
    8 -1;15610 -1;15835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03534 B11136.107;08482 B11136.124;11260 B11136.109;11304 B11136.125;11835 B11136.111;11343 B11\
    136.126;14885 B11136.113;14958 B11136.127;15513 B11136.115;11343 B11136.128;14885 B11136.117;1\
    4958 B11136.129;15513 B11136.119;11861 B11136.130;15568 B11136.121;15610 B11136.131;15835 B111\
    36.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03527 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-499791) 33554432, degreeTerms% "03527 1;03529 \
    -1;09301 -1;11486 -1;11304 -1;11835 -1;13805 -2;15132 -2;14958 -2;15513 -2;15251 -1;15801 -1;1\
    5610 -1;15835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03529 B11136.107;09301 B11136.132;11304 B11136.125;11486 B11136.110;11835 B11136.111;13805 B11\
    136.133;14958 B11136.127;15132 B11136.114;15513 B11136.115;13805 B11136.134;14958 B11136.129;1\
    5132 B11136.118;15513 B11136.119;15251 B11136.135;15610 B11136.131;15801 B11136.122;15835 B111\
    36.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11152


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03527 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-454853) 67108864, degreeTerms% "03527 1;03528 -\
    1;09321 -1;13667 -1;11343 -1;14885 -1;13805 -1;15132 -1;14958 -1;15513 -1;11598 -1;15242 -1;11\
    861 -1;15568 -1;15251 -1;15801 -1;15610 -1;15835 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03528 B11136.136;09321 B11136.137;11343 B11136.126;13667 B11136.112;14885 B11136.113;13805 B11\
    136.133;14958 B11136.127;15132 B11136.114;15513 B11136.115;11598 B11136.138;11861 B11136.130;1\
    5242 B11136.120;15568 B11136.121;15251 B11136.135;15610 B11136.131;15801 B11136.122;15835 B111\
    36.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-454853) 67108864, degreeTerms% "03527 1;03528 -\
    1;09321 -1;13667 -1;11343 -1;14885 -1;13805 -1;15132 -1;14958 -1;15513 -1;11598 -1;15242 -1;11\
    861 -1;15568 -1;15251 -1;15801 -1;15610 -1;15835 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-585887) 67108864, degreeTerms% "09178 1;09183 -\
    1;17867 -1;19760 -1;19802 -1;21041 -1;23021 -2;27118 -2;27196 -2;31185 -2;30597 -1;36909 -1;36\
    964 -1;38065 -1;34799 -1;35292 -1;35343 -1;36033 -1;38544 -2;39358 -2;39527 -2;40109 -2;40420 \
    -1;40591 -1;40662 -1;40807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09183 B11136.139;17867 B11136.140;19760 B11136.141;19802 B11136.142;21041 B11136.143;23021 B11\
    136.144;27118 B11136.145;27196 B11136.146;31185 B11136.147;23021 B11136.148;27118 B11136.149;2\
    7196 B11136.150;31185 B11136.151;30597 B11136.152;36909 B11136.153;36964 B11136.154;38065 B111\
    36.155;34799 B11136.156;35292 B11136.157;35343 B11136.158;36033 B11136.159;38544 B11136.160;39\
    358 B11136.161;39527 B11136.162;40109 B11136.163;38544 B11136.164;39358 B11136.165;39527 B1113\
    6.166;40109 B11136.167;40420 B11136.168;40591 B11136.169;40662 B11136.170;40807 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1175111) 67108864, degreeTerms% "09178 1;09182 -\
    1;18886 -1;19760 -1;20953 -1;21041 -1;26652 -2;27118 -2;31017 -2;31185 -2;35649 -1;36909 -1;38\
    027 -1;38065 -1;34961 -1;35292 -1;35909 -1;36033 -1;39267 -2;39358 -2;40004 -2;40109 -2;40550 \
    -1;40591 -1;40731 -1;40807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09182 B11136.139;18886 B11136.172;19760 B11136.141;20953 B11136.173;21041 B11136.143;26652 B11\
    136.174;27118 B11136.145;31017 B11136.175;31185 B11136.147;26652 B11136.176;27118 B11136.149;3\
    1017 B11136.177;31185 B11136.151;35649 B11136.178;36909 B11136.153;38027 B11136.179;38065 B111\
    36.155;34961 B11136.180;35292 B11136.157;35909 B11136.181;36033 B11136.159;39267 B11136.182;39\
    358 B11136.161;40004 B11136.183;40109 B11136.163;39267 B11136.184;39358 B11136.165;40004 B1113\
    6.185;40109 B11136.167;40550 B11136.186;40591 B11136.169;40731 B11136.187;40807 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (23385) 33554432, degreeTerms% "09178 1;0918\
    1 -1;19335 -1;19802 -1;20953 -1;21041 -1;26850 -2;27196 -2;31017 -2;31185 -2;36875 -1;3696\
    4 -1;38027 -1;38065 -1;35194 -1;35343 -1;35909 -1;36033 -1;39436 -2;39527 -2;40004 -2;4010\
    9 -2;40625 -1;40662 -1;40731 -1;40807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09181 B11136.139;19335 B11136.188;19802 B11136.142;20953 B11136.173;21041 B11136.143;26850 B11\
    136.189;27196 B11136.146;31017 B11136.175;31185 B11136.147;26850 B11136.190;27196 B11136.150;3\
    1017 B11136.177;31185 B11136.151;36875 B11136.191;36964 B11136.154;38027 B11136.179;38065 B111\
    36.155;35194 B11136.192;35343 B11136.158;35909 B11136.181;36033 B11136.159;39436 B11136.193;39\
    527 B11136.162;40004 B11136.183;40109 B11136.163;39436 B11136.194;39527 B11136.166;40004 B1113\
    6.185;40109 B11136.167;40625 B11136.195;40662 B11136.170;40731 B11136.187;40807 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (563305) 67108864, degreeTerms% "09178 1;0918\
    0 -1;22553 -1;23021 -1;26652 -1;27118 -1;26850 -1;27196 -1;31017 -1;31185 -1;28951 -1;3059\
    7 -1;35649 -1;36909 -1;36875 -1;36964 -1;38027 -1;38065 -1;38494 -1;38544 -1;39267 -1;3935\
    8 -1;39436 -1;39527 -1;40004 -1;40109 -1;40365 -1;40420 -1;40550 -1;40591 -1;40625 -1;4066\
    2 -1;40731 -1;40807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09180 B11136.196;22553 B11136.197;23021 B11136.144;26652 B11136.174;27118 B11136.145;26850 B11\
    136.189;27196 B11136.146;31017 B11136.175;31185 B11136.147;28951 B11136.198;30597 B11136.152;3\
    5649 B11136.178;36909 B11136.153;36875 B11136.191;36964 B11136.154;38027 B11136.179;38065 B111\
    36.155;38494 B11136.199;38544 B11136.160;39267 B11136.182;39358 B11136.161;39436 B11136.193;39\
    527 B11136.162;40004 B11136.183;40109 B11136.163;40365 B11136.200;40420 B11136.168;40550 B1113\
    6.186;40591 B11136.169;40625 B11136.195;40662 B11136.170;40731 B11136.187;40807 B11136.171"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (563305) 67108864, degreeTerms% "09178 1;0918\
    0 -1;22553 -1;23021 -1;26652 -1;27118 -1;26850 -1;27196 -1;31017 -1;31185 -1;28951 -1;3059\
    7 -1;35649 -1;36909 -1;36875 -1;36964 -1;38027 -1;38065 -1;38494 -1;38544 -1;39267 -1;3935\
    8 -1;39436 -1;39527 -1;40004 -1;40109 -1;40365 -1;40420 -1;40550 -1;40591 -1;40625 -1;4066\
    2 -1;40731 -1;40807 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-64821) 8388608, degreeTerms% "09178 1;0917\
    9 -1;34716 -1;34799 -1;34961 -1;35292 -1;35194 -1;35343 -1;35909 -1;36033 -1;38494 -2;3854\
    4 -2;39267 -2;39358 -2;39436 -2;39527 -2;40004 -2;40109 -2;40365 -1;40420 -1;40550 -1;4059\
    1 -1;40625 -1;40662 -1;40731 -1;40807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09179 B11136.139;34716 B11136.201;34799 B11136.156;34961 B11136.180;35292 B11136.157;35194 B11\
    136.192;35343 B11136.158;35909 B11136.181;36033 B11136.159;38494 B11136.199;38544 B11136.160;3\
    9267 B11136.182;39358 B11136.161;39436 B11136.193;39527 B11136.162;40004 B11136.183;40109 B111\
    36.163;38494 B11136.202;38544 B11136.164;39267 B11136.184;39358 B11136.165;39436 B11136.194;39\
    527 B11136.166;40004 B11136.185;40109 B11136.167;40365 B11136.200;40420 B11136.168;40550 B1113\
    6.186;40591 B11136.169;40625 B11136.195;40662 B11136.170;40731 B11136.187;40807 B11136.171"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1533653) 67108864, degreeTerms% "03571 1;03575 \
    -1;09190 -1;11286 -1;11493 -1;11851 -1;13634 -1;14918 -1;15137 -1;15538 -1;13674 -1;14925 -1;1\
    5151 -1;15544 -1;15180 -1;15585 -1;15811 -1;15865 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03575 B11136.107;09190 B11136.108;11286 B11136.109;11493 B11136.110;11851 B11136.111;13634 B11\
    136.112;14918 B11136.113;15137 B11136.114;15538 B11136.115;13674 B11136.116;14925 B11136.117;1\
    5151 B11136.118;15544 B11136.119;15180 B11136.203;15585 B11136.121;15811 B11136.204;15865 B111\
    36.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1030873) 67108864, degreeTerms% "03571 1;03580 \
    -1;08505 -1;11286 -1;11337 -1;11851 -1;11363 -1;14918 -1;14998 -1;15538 -1;11384 -1;14925 -1;1\
    5012 -1;15544 -1;11871 -1;15585 -1;15622 -1;15865 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03580 B11136.107;08505 B11136.124;11286 B11136.109;11337 B11136.125;11851 B11136.111;11363 B11\
    136.126;14918 B11136.113;14998 B11136.127;15538 B11136.115;11384 B11136.128;14925 B11136.117;1\
    5012 B11136.129;15544 B11136.119;11871 B11136.130;15585 B11136.121;15622 B11136.131;15865 B111\
    36.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-23341) 4194304, degreeTerms% "03571 1;0357\
    4 -1;09315 -1;11493 -1;11337 -1;11851 -1;13757 -1;15137 -1;14998 -1;15538 -1;13817 -1;1515\
    1 -1;15012 -1;15544 -1;15235 -1;15811 -1;15622 -1;15865 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03574 B11136.107;09315 B11136.132;11337 B11136.125;11493 B11136.110;11851 B11136.111;13757 B11\
    136.205;14998 B11136.127;15137 B11136.114;15538 B11136.115;13817 B11136.134;15012 B11136.129;1\
    5151 B11136.118;15544 B11136.119;15235 B11136.206;15622 B11136.131;15811 B11136.204;15865 B111\
    36.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-85863) 33554432, degreeTerms% "03571 1;03573 -\
    1;09247 -1;13634 -1;11363 -1;14918 -1;13757 -1;15137 -1;14998 -1;15538 -1;11566 -1;15180 -1;11\
    871 -1;15585 -1;15235 -1;15811 -1;15622 -1;15865 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03573 B11136.107;09247 B11136.137;11363 B11136.126;13634 B11136.112;14918 B11136.113;13757 B11\
    136.205;14998 B11136.127;15137 B11136.114;15538 B11136.115;11566 B11136.138;11871 B11136.130;1\
    5180 B11136.203;15585 B11136.121;15235 B11136.206;15622 B11136.131;15811 B11136.204;15865 B111\
    36.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-466203) 16777216, degreeTerms% "03571 1;03572 \
    -1;09334 -1;13674 -1;11384 -1;14925 -1;13817 -1;15151 -1;15012 -1;15544 -1;11566 -1;15180 -1;1\
    1871 -1;15585 -1;15235 -1;15811 -1;15622 -1;15865 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03572 B11136.107;09334 B11136.207;11384 B11136.128;13674 B11136.116;14925 B11136.117;13817 B11\
    136.134;15012 B11136.129;15151 B11136.118;15544 B11136.119;11566 B11136.138;11871 B11136.130;1\
    5180 B11136.203;15585 B11136.121;15235 B11136.206;15622 B11136.131;15811 B11136.204;15865 B111\
    36.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-385051) 16777216, degreeTerms% "09184 1;09\
    190 -1;17868 -1;19761 -1;19803 -1;21042 -1;23011 -1;27119 -1;27197 -1;31186 -1;23022 -1;27\
    120 -1;27199 -1;31187 -1;30587 -1;36910 -1;36966 -1;38067 -1;34801 -1;35295 -1;35346 -1;36\
    036 -1;38545 -1;39359 -1;39528 -1;40110 -1;38546 -1;39360 -1;39529 -1;40111 -1;40421 -1;40\
    592 -1;40663 -1;40808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09190 B11136.139;17868 B11136.140;19761 B11136.141;19803 B11136.142;21042 B11136.143;23011 B11\
    136.144;27119 B11136.145;27197 B11136.146;31186 B11136.147;23022 B11136.148;27120 B11136.149;2\
    7199 B11136.150;31187 B11136.151;30587 B11136.152;36910 B11136.153;36966 B11136.208;38067 B111\
    36.155;34801 B11136.156;35295 B11136.157;35346 B11136.158;36036 B11136.159;38545 B11136.160;39\
    359 B11136.161;39528 B11136.162;40110 B11136.163;38546 B11136.164;39360 B11136.165;39529 B1113\
    6.166;40111 B11136.167;40421 B11136.168;40592 B11136.169;40663 B11136.170;40808 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-556537) 67108864, degreeTerms% "09184 1;09\
    189 -1;18890 -1;19761 -1;20954 -1;21042 -1;26653 -1;27119 -1;31018 -1;31186 -1;26654 -1;27\
    120 -1;31019 -1;31187 -1;35651 -1;36910 -1;38028 -1;38067 -1;34966 -1;35295 -1;35911 -1;36\
    036 -1;39268 -1;39359 -1;40005 -1;40110 -1;39269 -1;39360 -1;40006 -1;40111 -1;40551 -1;40\
    592 -1;40732 -1;40808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09189 B11136.139;18890 B11136.172;19761 B11136.141;20954 B11136.173;21042 B11136.143;26653 B11\
    136.174;27119 B11136.145;31018 B11136.175;31186 B11136.147;26654 B11136.176;27120 B11136.149;3\
    1019 B11136.177;31187 B11136.151;35651 B11136.178;36910 B11136.153;38028 B11136.179;38067 B111\
    36.155;34966 B11136.180;35295 B11136.157;35911 B11136.181;36036 B11136.159;39268 B11136.182;39\
    359 B11136.161;40005 B11136.183;40110 B11136.163;39269 B11136.184;39360 B11136.165;40006 B1113\
    6.185;40111 B11136.167;40551 B11136.186;40592 B11136.169;40732 B11136.187;40808 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1045269) 67108864, degreeTerms% "09184 1;0\
    9188 -1;19336 -1;19803 -1;20954 -1;21042 -1;26840 -1;27197 -1;31018 -1;31186 -1;26851 -1;2\
    7199 -1;31019 -1;31187 -1;36865 -1;36966 -1;38028 -1;38067 -1;35196 -1;35346 -1;35911 -1;3\
    6036 -1;39437 -1;39528 -1;40005 -1;40110 -1;39438 -1;39529 -1;40006 -1;40111 -1;40626 -1;4\
    0663 -1;40732 -1;40808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09188 B11136.139;19336 B11136.188;19803 B11136.142;20954 B11136.173;21042 B11136.143;26840 B11\
    136.189;27197 B11136.146;31018 B11136.175;31186 B11136.147;26851 B11136.190;27199 B11136.150;3\
    1019 B11136.177;31187 B11136.151;36865 B11136.191;36966 B11136.208;38028 B11136.179;38067 B111\
    36.155;35196 B11136.192;35346 B11136.158;35911 B11136.181;36036 B11136.159;39437 B11136.193;39\
    528 B11136.162;40005 B11136.183;40110 B11136.163;39438 B11136.194;39529 B11136.166;40006 B1113\
    6.185;40111 B11136.167;40626 B11136.195;40663 B11136.170;40732 B11136.187;40808 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11168


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1516041) 67108864, degreeTerms% "09184 1;09\
    187 -1;22548 -1;23011 -1;26653 -1;27119 -1;26840 -1;27197 -1;31018 -1;31186 -1;28927 -1;30\
    587 -1;35651 -1;36910 -1;36865 -1;36966 -1;38028 -1;38067 -1;38495 -1;38545 -1;39268 -1;39\
    359 -1;39437 -1;39528 -1;40005 -1;40110 -1;40366 -1;40421 -1;40551 -1;40592 -1;40626 -1;40\
    663 -1;40732 -1;40808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09187 B11136.139;22548 B11136.197;23011 B11136.144;26653 B11136.174;27119 B11136.145;26840 B11\
    136.189;27197 B11136.146;31018 B11136.175;31186 B11136.147;28927 B11136.198;30587 B11136.152;3\
    5651 B11136.178;36910 B11136.153;36865 B11136.191;36966 B11136.208;38028 B11136.179;38067 B111\
    36.155;38495 B11136.199;38545 B11136.160;39268 B11136.182;39359 B11136.161;39437 B11136.193;39\
    528 B11136.162;40005 B11136.183;40110 B11136.163;40366 B11136.200;40421 B11136.168;40551 B1113\
    6.186;40592 B11136.169;40626 B11136.195;40663 B11136.170;40732 B11136.187;40808 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2355989) 67108864, degreeTerms% "09184 1;09\
    186 -1;22554 -1;23022 -1;26654 -1;27120 -1;26851 -1;27199 -1;31019 -1;31187 -1;28927 -1;30\
    587 -1;35651 -1;36910 -1;36865 -1;36966 -1;38028 -1;38067 -1;38496 -1;38546 -1;39269 -1;39\
    360 -1;39438 -1;39529 -1;40006 -1;40111 -1;40366 -1;40421 -1;40551 -1;40592 -1;40626 -1;40\
    663 -1;40732 -1;40808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09186 B11136.139;22554 B11136.209;23022 B11136.148;26654 B11136.176;27120 B11136.149;26851 B11\
    136.190;27199 B11136.150;31019 B11136.177;31187 B11136.151;28927 B11136.198;30587 B11136.152;3\
    5651 B11136.178;36910 B11136.153;36865 B11136.191;36966 B11136.208;38028 B11136.179;38067 B111\
    36.155;38496 B11136.202;38546 B11136.164;39269 B11136.184;39360 B11136.165;39438 B11136.194;39\
    529 B11136.166;40006 B11136.185;40111 B11136.167;40366 B11136.200;40421 B11136.168;40551 B1113\
    6.186;40592 B11136.169;40626 B11136.195;40663 B11136.170;40732 B11136.187;40808 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1940857) 67108864, degreeTerms% "09184 1;09\
    185 -1;34718 -1;34801 -1;34966 -1;35295 -1;35196 -1;35346 -1;35911 -1;36036 -1;38495 -1;38\
    545 -1;39268 -1;39359 -1;39437 -1;39528 -1;40005 -1;40110 -1;38496 -1;38546 -1;39269 -1;39\
    360 -1;39438 -1;39529 -1;40006 -1;40111 -1;40366 -1;40421 -1;40551 -1;40592 -1;40626 -1;40\
    663 -1;40732 -1;40808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09185 B11136.139;34718 B11136.201;34801 B11136.156;34966 B11136.180;35295 B11136.157;35196 B11\
    136.192;35346 B11136.158;35911 B11136.181;36036 B11136.159;38495 B11136.199;38545 B11136.160;3\
    9268 B11136.182;39359 B11136.161;39437 B11136.193;39528 B11136.162;40005 B11136.183;40110 B111\
    36.163;38496 B11136.202;38546 B11136.164;39269 B11136.184;39360 B11136.165;39438 B11136.194;39\
    529 B11136.166;40006 B11136.185;40111 B11136.167;40366 B11136.200;40421 B11136.168;40551 B1113\
    6.186;40592 B11136.169;40626 B11136.195;40663 B11136.170;40732 B11136.187;40808 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-973385) 67108864, degreeTerms% "09191 1;09196 -\
    1;17869 -1;19763 -1;19805 -1;21043 -1;23024 -2;27122 -2;27200 -2;31188 -2;30599 -1;36912 -1;36\
    967 -1;38068 -1;34800 -1;35294 -1;35345 -1;36035 -1;38547 -2;39361 -2;39530 -2;40112 -2;40422 \
    -1;40593 -1;40664 -1;40809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09196 B11136.139;17869 B11136.140;19763 B11136.141;19805 B11136.142;21043 B11136.143;23024 B11\
    136.144;27122 B11136.145;27200 B11136.146;31188 B11136.147;23024 B11136.148;27122 B11136.149;2\
    7200 B11136.150;31188 B11136.151;30599 B11136.152;36912 B11136.153;36967 B11136.154;38068 B111\
    36.155;34800 B11136.156;35294 B11136.157;35345 B11136.158;36035 B11136.159;38547 B11136.160;39\
    361 B11136.161;39530 B11136.162;40112 B11136.163;38547 B11136.164;39361 B11136.165;39530 B1113\
    6.166;40112 B11136.167;40422 B11136.168;40593 B11136.169;40664 B11136.170;40809 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-181975) 33554432, degreeTerms% "09191 1;09195 -\
    1;18891 -1;19763 -1;20955 -1;21043 -1;26655 -2;27122 -2;31020 -2;31188 -2;35653 -1;36912 -1;38\
    029 -1;38068 -1;34965 -1;35294 -1;35910 -1;36035 -1;39270 -2;39361 -2;40007 -2;40112 -2;40552 \
    -1;40593 -1;40733 -1;40809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09195 B11136.139;18891 B11136.172;19763 B11136.141;20955 B11136.173;21043 B11136.143;26655 B11\
    136.174;27122 B11136.145;31020 B11136.175;31188 B11136.147;26655 B11136.176;27122 B11136.149;3\
    1020 B11136.177;31188 B11136.151;35653 B11136.178;36912 B11136.153;38029 B11136.179;38068 B111\
    36.155;34965 B11136.180;35294 B11136.157;35910 B11136.181;36035 B11136.159;39270 B11136.182;39\
    361 B11136.161;40007 B11136.183;40112 B11136.163;39270 B11136.184;39361 B11136.165;40007 B1113\
    6.185;40112 B11136.167;40552 B11136.186;40593 B11136.169;40733 B11136.187;40809 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-636819) 67108864, degreeTerms% "09191 1;09194 -\
    1;19337 -1;19805 -1;20955 -1;21043 -1;26852 -2;27200 -2;31020 -2;31188 -2;36876 -1;36967 -1;38\
    029 -1;38068 -1;35195 -1;35345 -1;35910 -1;36035 -1;39439 -2;39530 -2;40007 -2;40112 -2;40627 \
    -1;40664 -1;40733 -1;40809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09194 B11136.139;19337 B11136.188;19805 B11136.142;20955 B11136.173;21043 B11136.143;26852 B11\
    136.189;27200 B11136.146;31020 B11136.175;31188 B11136.147;26852 B11136.190;27200 B11136.150;3\
    1020 B11136.177;31188 B11136.151;36876 B11136.191;36967 B11136.154;38029 B11136.179;38068 B111\
    36.155;35195 B11136.192;35345 B11136.158;35910 B11136.181;36035 B11136.159;39439 B11136.193;39\
    530 B11136.162;40007 B11136.183;40112 B11136.163;39439 B11136.194;39530 B11136.166;40007 B1113\
    6.185;40112 B11136.167;40627 B11136.195;40664 B11136.170;40733 B11136.187;40809 B11136.171"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (36657) 16777216, degreeTerms% "09191 1;0919\
    3 -1;22555 -1;23024 -1;26655 -1;27122 -1;26852 -1;27200 -1;31020 -1;31188 -1;28952 -1;3059\
    9 -1;35653 -1;36912 -1;36876 -1;36967 -1;38029 -1;38068 -1;38497 -1;38547 -1;39270 -1;3936\
    1 -1;39439 -1;39530 -1;40007 -1;40112 -1;40367 -1;40422 -1;40552 -1;40593 -1;40627 -1;4066\
    4 -1;40733 -1;40809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09193 B11136.196;22555 B11136.197;23024 B11136.144;26655 B11136.174;27122 B11136.145;26852 B11\
    136.189;27200 B11136.146;31020 B11136.175;31188 B11136.147;28952 B11136.198;30599 B11136.152;3\
    5653 B11136.178;36912 B11136.153;36876 B11136.191;36967 B11136.154;38029 B11136.179;38068 B111\
    36.155;38497 B11136.199;38547 B11136.160;39270 B11136.182;39361 B11136.161;39439 B11136.193;39\
    530 B11136.162;40007 B11136.183;40112 B11136.163;40367 B11136.200;40422 B11136.168;40552 B1113\
    6.186;40593 B11136.169;40627 B11136.195;40664 B11136.170;40733 B11136.187;40809 B11136.171"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (36657) 16777216, degreeTerms% "09191 1;0919\
    3 -1;22555 -1;23024 -1;26655 -1;27122 -1;26852 -1;27200 -1;31020 -1;31188 -1;28952 -1;3059\
    9 -1;35653 -1;36912 -1;36876 -1;36967 -1;38029 -1;38068 -1;38497 -1;38547 -1;39270 -1;3936\
    1 -1;39439 -1;39530 -1;40007 -1;40112 -1;40367 -1;40422 -1;40552 -1;40593 -1;40627 -1;4066\
    4 -1;40733 -1;40809 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-940405) 33554432, degreeTerms% "09191 1;09192 -\
    1;34717 -1;34800 -1;34965 -1;35294 -1;35195 -1;35345 -1;35910 -1;36035 -1;38497 -2;38547 -2;39\
    270 -2;39361 -2;39439 -2;39530 -2;40007 -2;40112 -2;40367 -1;40422 -1;40552 -1;40593 -1;40627 \
    -1;40664 -1;40733 -1;40809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09192 B11136.139;34717 B11136.201;34800 B11136.156;34965 B11136.180;35294 B11136.157;35195 B11\
    136.192;35345 B11136.158;35910 B11136.181;36035 B11136.159;38497 B11136.199;38547 B11136.160;3\
    9270 B11136.182;39361 B11136.161;39439 B11136.193;39530 B11136.162;40007 B11136.183;40112 B111\
    36.163;38497 B11136.202;38547 B11136.164;39270 B11136.184;39361 B11136.165;39439 B11136.194;39\
    530 B11136.166;40007 B11136.185;40112 B11136.167;40367 B11136.200;40422 B11136.168;40552 B1113\
    6.186;40593 B11136.169;40627 B11136.195;40664 B11136.170;40733 B11136.187;40809 B11136.171"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03540 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-585487) 67108864, degreeTerms% "03540 1;03542 -\
    1;09202 -1;11266 -1;11504 -1;11839 -1;13707 -2;14897 -2;15157 -2;15518 -2;15247 -1;15579 -1;15\
    804 -1;15840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03542 B11136.107;09202 B11136.132;11266 B11136.125;11504 B11136.110;11839 B11136.111;13707 B11\
    136.133;14897 B11136.127;15157 B11136.114;15518 B11136.115;13707 B11136.134;14897 B11136.129;1\
    5157 B11136.118;15518 B11136.119;15247 B11136.135;15579 B11136.131;15804 B11136.122;15840 B111\
    36.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03540 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-463391) 33554432, degreeTerms% "03540 1;03546 \
    -1;08487 -1;11266 -1;11265 -1;11839 -1;11349 -2;14897 -2;14895 -2;15518 -2;11866 -1;15579 -1;1\
    5577 -1;15840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03546 B11136.107;08487 B11136.124;11265 B11136.109;11266 B11136.125;11839 B11136.111;11349 B11\
    136.126;14895 B11136.113;14897 B11136.127;15518 B11136.115;11349 B11136.128;14895 B11136.117;1\
    4897 B11136.129;15518 B11136.119;11866 B11136.130;15577 B11136.121;15579 B11136.131;15840 B111\
    36.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03540 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-363417) 67108864, degreeTerms% "03540 1;03543 \
    -1;09200 -1;11504 -1;11265 -1;11839 -1;13704 -2;15157 -2;14895 -2;15518 -2;15245 -1;15804 -1;1\
    5577 -1;15840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03543 B11136.107;09200 B11136.108;11265 B11136.109;11504 B11136.110;11839 B11136.111;13704 B11\
    136.112;14895 B11136.113;15157 B11136.114;15518 B11136.115;13704 B11136.116;14895 B11136.117;1\
    5157 B11136.118;15518 B11136.119;15245 B11136.120;15577 B11136.121;15804 B11136.122;15840 B111\
    36.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03540 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-142037) 16777216, degreeTerms% "03540 1;03541 \
    -1;09327 -1;13707 -1;11349 -1;14897 -1;13704 -1;15157 -1;14895 -1;15518 -1;11603 -1;15247 -1;1\
    1866 -1;15579 -1;15245 -1;15804 -1;15577 -1;15840 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03541 B11136.136;09327 B11136.137;11349 B11136.126;13704 B11136.112;14895 B11136.113;13707 B11\
    136.133;14897 B11136.127;15157 B11136.114;15518 B11136.115;11603 B11136.138;11866 B11136.130;1\
    5245 B11136.120;15577 B11136.121;15247 B11136.135;15579 B11136.131;15804 B11136.122;15840 B111\
    36.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-142037) 16777216, degreeTerms% "03540 1;03541 \
    -1;09327 -1;13707 -1;11349 -1;14897 -1;13704 -1;15157 -1;14895 -1;15518 -1;11603 -1;15247 -1;1\
    1866 -1;15579 -1;15245 -1;15804 -1;15577 -1;15840 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-611511) 67108864, degreeTerms% "09197 1;09202 \
    -1;17870 -1;19764 -1;19806 -1;21044 -1;23028 -2;27124 -2;27201 -2;31189 -2;30603 -1;36915 -1;3\
    6968 -1;38070 -1;34802 -1;35296 -1;35347 -1;36037 -1;38550 -2;39365 -2;39534 -2;40117 -2;4042\
    5 -1;40597 -1;40668 -1;40810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09202 B11136.139;17870 B11136.140;19764 B11136.141;19806 B11136.142;21044 B11136.143;23028 B11\
    136.144;27124 B11136.145;27201 B11136.146;31189 B11136.147;23028 B11136.148;27124 B11136.149;2\
    7201 B11136.150;31189 B11136.151;30603 B11136.152;36915 B11136.153;36968 B11136.154;38070 B111\
    36.155;34802 B11136.156;35296 B11136.157;35347 B11136.158;36037 B11136.159;38550 B11136.160;39\
    365 B11136.161;39534 B11136.162;40117 B11136.163;38550 B11136.164;39365 B11136.165;39534 B1113\
    6.166;40117 B11136.167;40425 B11136.168;40597 B11136.169;40668 B11136.170;40810 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-156231) 33554432, degreeTerms% "09197 1;09201 \
    -1;18887 -1;19764 -1;20956 -1;21044 -1;26657 -2;27124 -2;31021 -2;31189 -2;35650 -1;36915 -1;3\
    8030 -1;38070 -1;34962 -1;35296 -1;35912 -1;36037 -1;39274 -2;39365 -2;40012 -2;40117 -2;4055\
    6 -1;40597 -1;40734 -1;40810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09201 B11136.139;18887 B11136.172;19764 B11136.141;20956 B11136.173;21044 B11136.143;26657 B11\
    136.174;27124 B11136.145;31021 B11136.175;31189 B11136.147;26657 B11136.176;27124 B11136.149;3\
    1021 B11136.177;31189 B11136.151;35650 B11136.178;36915 B11136.153;38030 B11136.179;38070 B111\
    36.155;34962 B11136.180;35296 B11136.157;35912 B11136.181;36037 B11136.159;39274 B11136.182;39\
    365 B11136.161;40012 B11136.183;40117 B11136.163;39274 B11136.184;39365 B11136.165;40012 B1113\
    6.185;40117 B11136.167;40556 B11136.186;40597 B11136.169;40734 B11136.187;40810 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11184


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (482589) 67108864, degreeTerms% "09197 1;0920\
    0 -1;19338 -1;19806 -1;20956 -1;21044 -1;26854 -2;27201 -2;31021 -2;31189 -2;36878 -1;3696\
    8 -1;38030 -1;38070 -1;35197 -1;35347 -1;35912 -1;36037 -1;39443 -2;39534 -2;40012 -2;4011\
    7 -2;40631 -1;40668 -1;40734 -1;40810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09200 B11136.139;19338 B11136.188;19806 B11136.142;20956 B11136.173;21044 B11136.143;26854 B11\
    136.189;27201 B11136.146;31021 B11136.175;31189 B11136.147;26854 B11136.190;27201 B11136.150;3\
    1021 B11136.177;31189 B11136.151;36878 B11136.191;36968 B11136.154;38030 B11136.179;38070 B111\
    36.155;35197 B11136.192;35347 B11136.158;35912 B11136.181;36037 B11136.159;39443 B11136.193;39\
    534 B11136.162;40012 B11136.183;40117 B11136.163;39443 B11136.194;39534 B11136.166;40012 B1113\
    6.185;40117 B11136.167;40631 B11136.195;40668 B11136.170;40734 B11136.187;40810 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (69069) 33554432, degreeTerms% "09197 1;0919\
    9 -1;22559 -1;23028 -1;26657 -1;27124 -1;26854 -1;27201 -1;31021 -1;31189 -1;28953 -1;3060\
    3 -1;35650 -1;36915 -1;36878 -1;36968 -1;38030 -1;38070 -1;38500 -1;38550 -1;39274 -1;3936\
    5 -1;39443 -1;39534 -1;40012 -1;40117 -1;40370 -1;40425 -1;40556 -1;40597 -1;40631 -1;4066\
    8 -1;40734 -1;40810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09199 B11136.196;22559 B11136.197;23028 B11136.144;26657 B11136.174;27124 B11136.145;26854 B11\
    136.189;27201 B11136.146;31021 B11136.175;31189 B11136.147;28953 B11136.198;30603 B11136.152;3\
    5650 B11136.178;36915 B11136.153;36878 B11136.191;36968 B11136.154;38030 B11136.179;38070 B111\
    36.155;38500 B11136.199;38550 B11136.160;39274 B11136.182;39365 B11136.161;39443 B11136.193;39\
    534 B11136.162;40012 B11136.183;40117 B11136.163;40370 B11136.200;40425 B11136.168;40556 B1113\
    6.186;40597 B11136.169;40631 B11136.195;40668 B11136.170;40734 B11136.187;40810 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (69069) 33554432, degreeTerms% "09197 1;0919\
    9 -1;22559 -1;23028 -1;26657 -1;27124 -1;26854 -1;27201 -1;31021 -1;31189 -1;28953 -1;3060\
    3 -1;35650 -1;36915 -1;36878 -1;36968 -1;38030 -1;38070 -1;38500 -1;38550 -1;39274 -1;3936\
    5 -1;39443 -1;39534 -1;40012 -1;40117 -1;40370 -1;40425 -1;40556 -1;40597 -1;40631 -1;4066\
    8 -1;40734 -1;40810 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-253) 16384, degreeTerms% "09197 1;09198 -1;\
    34719 -1;34802 -1;34962 -1;35296 -1;35197 -1;35347 -1;35912 -1;36037 -1;38500 -2;38550 -2;\
    39274 -2;39365 -2;39443 -2;39534 -2;40012 -2;40117 -2;40370 -1;40425 -1;40556 -1;40597 -1;\
    40631 -1;40668 -1;40734 -1;40810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09198 B11136.139;34719 B11136.201;34802 B11136.156;34962 B11136.180;35296 B11136.157;35197 B11\
    136.192;35347 B11136.158;35912 B11136.181;36037 B11136.159;38500 B11136.199;38550 B11136.160;3\
    9274 B11136.182;39365 B11136.161;39443 B11136.193;39534 B11136.162;40012 B11136.183;40117 B111\
    36.163;38500 B11136.202;38550 B11136.164;39274 B11136.184;39365 B11136.165;39443 B11136.194;39\
    534 B11136.166;40012 B11136.185;40117 B11136.167;40370 B11136.200;40425 B11136.168;40556 B1113\
    6.186;40597 B11136.169;40631 B11136.195;40668 B11136.170;40734 B11136.187;40810 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-187785) 8388608, degreeTerms% "03551 1;0355\
    3 -1;09209 -1;11273 -1;11524 -1;11845 -1;13686 -1;14890 -1;15182 -1;15525 -1;13714 -1;1490\
    4 -1;15189 -1;15531 -1;15179 -1;15523 -1;15809 -1;15845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03553 B11136.107;09209 B11136.137;11273 B11136.126;13686 B11136.112;14890 B11136.113;13714 B11\
    136.205;14904 B11136.210;15179 B11136.114;15523 B11136.115;11524 B11136.138;11845 B11136.130;1\
    5182 B11136.120;15525 B11136.121;15189 B11136.135;15531 B11136.131;15809 B11136.122;15845 B111\
    36.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-385905) 67108864, degreeTerms% "03551 1;03559 -\
    1;08492 -1;11273 -1;11311 -1;11845 -1;11271 -1;14890 -1;14901 -1;15525 -1;11310 -1;14904 -1;14\
    964 -1;15531 -1;11843 -1;15523 -1;15528 -1;15845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03559 B11136.107;08492 B11136.124;11271 B11136.109;11310 B11136.125;11843 B11136.111;11273 B11\
    136.126;14890 B11136.113;14904 B11136.210;15523 B11136.115;11311 B11136.128;14901 B11136.117;1\
    4964 B11136.129;15528 B11136.119;11845 B11136.130;15525 B11136.121;15531 B11136.131;15845 B111\
    36.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-72505) 4194304, degreeTerms% "03551 1;03552 -1;\
    09308 -1;11524 -1;11311 -1;11845 -1;13710 -1;15182 -1;14901 -1;15525 -1;13811 -1;15189 -1;1496\
    4 -1;15531 -1;15184 -1;15809 -1;15528 -1;15845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03552 B11136.107;09308 B11136.207;11311 B11136.128;13710 B11136.116;14901 B11136.117;13811 B11\
    136.134;14964 B11136.129;15184 B11136.118;15528 B11136.119;11524 B11136.138;11845 B11136.130;1\
    5182 B11136.120;15525 B11136.121;15189 B11136.135;15531 B11136.131;15809 B11136.122;15845 B111\
    36.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-875493) 67108864, degreeTerms% "03551 1;03556 -\
    1;09206 -1;13686 -1;11271 -1;14890 -1;13710 -1;15182 -1;14901 -1;15525 -1;11521 -1;15179 -1;11\
    843 -1;15523 -1;15184 -1;15809 -1;15528 -1;15845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03556 B11136.107;09206 B11136.108;11271 B11136.109;11521 B11136.110;11843 B11136.111;13686 B11\
    136.112;14890 B11136.113;15179 B11136.114;15523 B11136.115;13710 B11136.116;14901 B11136.117;1\
    5184 B11136.118;15528 B11136.119;15182 B11136.120;15525 B11136.121;15809 B11136.122;15845 B111\
    36.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-410671) 33554432, degreeTerms% "03551 1;03555 -\
    1;09307 -1;13714 -1;11310 -1;14904 -1;13811 -1;15189 -1;14964 -1;15531 -1;11521 -1;15179 -1;11\
    843 -1;15523 -1;15184 -1;15809 -1;15528 -1;15845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03555 B11136.107;09307 B11136.132;11310 B11136.125;11521 B11136.110;11843 B11136.111;13714 B11\
    136.205;14904 B11136.210;15179 B11136.114;15523 B11136.115;13811 B11136.134;14964 B11136.129;1\
    5184 B11136.118;15528 B11136.119;15189 B11136.135;15531 B11136.131;15809 B11136.122;15845 B111\
    36.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-248073) 67108864, degreeTerms% "09203 1;09209 -\
    1;17871 -1;19765 -1;19809 -1;21045 -1;23025 -1;27123 -1;27205 -1;31190 -1;23029 -1;27125 -1;27\
    206 -1;31191 -1;30600 -1;36913 -1;36971 -1;38071 -1;34803 -1;35298 -1;35350 -1;36039 -1;38551 \
    -1;39366 -1;39537 -1;40118 -1;38552 -1;39367 -1;39538 -1;40119 -1;40426 -1;40598 -1;40670 -1;4\
    0811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09209 B11136.139;17871 B11136.140;19765 B11136.141;19809 B11136.142;21045 B11136.143;23025 B11\
    136.144;27123 B11136.145;27205 B11136.146;31190 B11136.147;23029 B11136.148;27125 B11136.149;2\
    7206 B11136.150;31191 B11136.151;30600 B11136.152;36913 B11136.153;36971 B11136.154;38071 B111\
    36.155;34803 B11136.156;35298 B11136.157;35350 B11136.158;36039 B11136.159;38551 B11136.160;39\
    366 B11136.161;39537 B11136.162;40118 B11136.163;38552 B11136.164;39367 B11136.165;39538 B1113\
    6.166;40119 B11136.167;40426 B11136.168;40598 B11136.169;40670 B11136.170;40811 B11136.171"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (116943) 33554432, degreeTerms% "09203 1;09208 -\
    1;18888 -1;19765 -1;20957 -1;21045 -1;26656 -1;27123 -1;31022 -1;31190 -1;26658 -1;27125 -1;31\
    024 -1;31191 -1;35642 -1;36913 -1;38031 -1;38071 -1;34964 -1;35298 -1;35914 -1;36039 -1;39275 \
    -1;39366 -1;40013 -1;40118 -1;39276 -1;39367 -1;40014 -1;40119 -1;40557 -1;40598 -1;40735 -1;4\
    0811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09208 B11136.139;18888 B11136.172;19765 B11136.141;20957 B11136.173;21045 B11136.143;26656 B11\
    136.174;27123 B11136.145;31022 B11136.175;31190 B11136.147;26658 B11136.176;27125 B11136.149;3\
    1024 B11136.177;31191 B11136.151;35642 B11136.178;36913 B11136.153;38031 B11136.179;38071 B111\
    36.155;34964 B11136.180;35298 B11136.157;35914 B11136.181;36039 B11136.159;39275 B11136.182;39\
    366 B11136.161;40013 B11136.183;40118 B11136.163;39276 B11136.184;39367 B11136.165;40014 B1113\
    6.185;40119 B11136.167;40557 B11136.186;40598 B11136.169;40735 B11136.187;40811 B11136.171"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (21639) 33554432, degreeTerms% "09203 1;0920\
    7 -1;19341 -1;19809 -1;20957 -1;21045 -1;26857 -1;27205 -1;31022 -1;31190 -1;26859 -1;2720\
    6 -1;31024 -1;31191 -1;36880 -1;36971 -1;38031 -1;38071 -1;35200 -1;35350 -1;35914 -1;3603\
    9 -1;39446 -1;39537 -1;40013 -1;40118 -1;39447 -1;39538 -1;40014 -1;40119 -1;40633 -1;4067\
    0 -1;40735 -1;40811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09207 B11136.139;19341 B11136.188;19809 B11136.142;20957 B11136.173;21045 B11136.143;26857 B11\
    136.189;27205 B11136.146;31022 B11136.175;31190 B11136.147;26859 B11136.190;27206 B11136.150;3\
    1024 B11136.177;31191 B11136.151;36880 B11136.191;36971 B11136.154;38031 B11136.179;38071 B111\
    36.155;35200 B11136.192;35350 B11136.158;35914 B11136.181;36039 B11136.159;39446 B11136.193;39\
    537 B11136.162;40013 B11136.183;40118 B11136.163;39447 B11136.194;39538 B11136.166;40014 B1113\
    6.185;40119 B11136.167;40633 B11136.195;40670 B11136.170;40735 B11136.187;40811 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (334165) 67108864, degreeTerms% "09203 1;09206 -\
    1;22556 -1;23025 -1;26656 -1;27123 -1;26857 -1;27205 -1;31022 -1;31190 -1;28936 -1;30600 -1;35\
    642 -1;36913 -1;36880 -1;36971 -1;38031 -1;38071 -1;38501 -1;38551 -1;39275 -1;39366 -1;39446 \
    -1;39537 -1;40013 -1;40118 -1;40371 -1;40426 -1;40557 -1;40598 -1;40633 -1;40670 -1;40735 -1;4\
    0811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09206 B11136.139;22556 B11136.197;23025 B11136.144;26656 B11136.174;27123 B11136.145;26857 B11\
    136.189;27205 B11136.146;31022 B11136.175;31190 B11136.147;28936 B11136.198;30600 B11136.152;3\
    5642 B11136.178;36913 B11136.153;36880 B11136.191;36971 B11136.154;38031 B11136.179;38071 B111\
    36.155;38501 B11136.211;38551 B11136.160;39275 B11136.182;39366 B11136.161;39446 B11136.193;39\
    537 B11136.162;40013 B11136.183;40118 B11136.163;40371 B11136.200;40426 B11136.168;40557 B1113\
    6.186;40598 B11136.169;40633 B11136.195;40670 B11136.170;40735 B11136.187;40811 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (117) 16384, degreeTerms% "09203 1;09205 -1;\
    22560 -1;23029 -1;26658 -1;27125 -1;26859 -1;27206 -1;31024 -1;31191 -1;28936 -1;30600 -1;\
    35642 -1;36913 -1;36880 -1;36971 -1;38031 -1;38071 -1;38502 -1;38552 -1;39276 -1;39367 -1;\
    39447 -1;39538 -1;40014 -1;40119 -1;40371 -1;40426 -1;40557 -1;40598 -1;40633 -1;40670 -1;\
    40735 -1;40811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09205 B11136.139;22560 B11136.209;23029 B11136.148;26658 B11136.176;27125 B11136.149;26859 B11\
    136.190;27206 B11136.150;31024 B11136.177;31191 B11136.151;28936 B11136.198;30600 B11136.152;3\
    5642 B11136.178;36913 B11136.153;36880 B11136.191;36971 B11136.154;38031 B11136.179;38071 B111\
    36.155;38502 B11136.202;38552 B11136.164;39276 B11136.184;39367 B11136.165;39447 B11136.194;39\
    538 B11136.166;40014 B11136.185;40119 B11136.167;40371 B11136.200;40426 B11136.168;40557 B1113\
    6.186;40598 B11136.169;40633 B11136.195;40670 B11136.170;40735 B11136.187;40811 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (597905) 67108864, degreeTerms% "09203 1;09204 -\
    1;34720 -1;34803 -1;34964 -1;35298 -1;35200 -1;35350 -1;35914 -1;36039 -1;38501 -1;38551 -1;39\
    275 -1;39366 -1;39446 -1;39537 -1;40013 -1;40118 -1;38502 -1;38552 -1;39276 -1;39367 -1;39447 \
    -1;39538 -1;40014 -1;40119 -1;40371 -1;40426 -1;40557 -1;40598 -1;40633 -1;40670 -1;40735 -1;4\
    0811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09204 B11136.139;34720 B11136.201;34803 B11136.156;34964 B11136.180;35298 B11136.157;35200 B11\
    136.192;35350 B11136.158;35914 B11136.181;36039 B11136.159;38501 B11136.211;38551 B11136.160;3\
    9275 B11136.182;39366 B11136.161;39446 B11136.193;39537 B11136.162;40013 B11136.183;40118 B111\
    36.163;38502 B11136.202;38552 B11136.164;39276 B11136.184;39367 B11136.165;39447 B11136.194;39\
    538 B11136.166;40014 B11136.185;40119 B11136.167;40371 B11136.200;40426 B11136.168;40557 B1113\
    6.186;40598 B11136.169;40633 B11136.195;40670 B11136.170;40735 B11136.187;40811 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3444311) 67108864, degreeTerms% "03592 1;0\
    3596 -1;09216 -1;11299 -1;11511 -1;11857 -1;13693 -1;14939 -1;15161 -1;15551 -1;13721 -1;1\
    4953 -1;15175 -1;15557 -1;15223 -1;15599 -1;15818 -1;15872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03596 B11136.107;09216 B11136.108;11299 B11136.109;11511 B11136.110;11857 B11136.111;13693 B11\
    136.112;14939 B11136.113;15161 B11136.212;15551 B11136.115;13721 B11136.116;14953 B11136.117;1\
    5175 B11136.118;15557 B11136.119;15223 B11136.203;15599 B11136.121;15818 B11136.213;15872 B111\
    36.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11184
end
end

/- ENReplay.Batches.Degree.B0175 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11200


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5961543) 67108864, degreeTerms% "03592 1;03601 \
    -1;08512 -1;11299 -1;11324 -1;11857 -1;11370 -1;14939 -1;14977 -1;15551 -1;11391 -1;14953 -1;1\
    4984 -1;15557 -1;11878 -1;15599 -1;15615 -1;15872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03601 B11136.107;08512 B11136.124;11299 B11136.109;11324 B11136.125;11857 B11136.111;11370 B11\
    136.126;14939 B11136.113;14977 B11136.127;15551 B11136.115;11391 B11136.128;14953 B11136.117;1\
    4984 B11136.129;15557 B11136.119;11878 B11136.130;15599 B11136.121;15615 B11136.131;15872 B111\
    36.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-331721) 33554432, degreeTerms% "03592 1;03595 -\
    1;09241 -1;11511 -1;11324 -1;11857 -1;13652 -1;15161 -1;14977 -1;15551 -1;13751 -1;15175 -1;14\
    984 -1;15557 -1;15192 -1;15818 -1;15615 -1;15872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03595 B11136.107;09241 B11136.132;11324 B11136.125;11511 B11136.110;11857 B11136.111;13652 B11\
    136.133;14977 B11136.127;15161 B11136.212;15551 B11136.115;13751 B11136.134;14984 B11136.129;1\
    5175 B11136.118;15557 B11136.119;15192 B11136.206;15615 B11136.131;15818 B11136.213;15872 B111\
    36.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-417991) 33554432, degreeTerms% "03592 1;03594 -\
    1;09253 -1;13693 -1;11370 -1;14939 -1;13652 -1;15161 -1;14977 -1;15551 -1;11572 -1;15223 -1;11\
    878 -1;15599 -1;15192 -1;15818 -1;15615 -1;15872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03594 B11136.107;09253 B11136.214;11370 B11136.126;13693 B11136.112;14939 B11136.113;13652 B11\
    136.133;14977 B11136.127;15161 B11136.212;15551 B11136.115;11572 B11136.215;11878 B11136.130;1\
    5223 B11136.203;15599 B11136.121;15192 B11136.206;15615 B11136.131;15818 B11136.213;15872 B111\
    36.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1280687) 67108864, degreeTerms% "03592 1;03593 \
    -1;09341 -1;13721 -1;11391 -1;14953 -1;13751 -1;15175 -1;14984 -1;15557 -1;11572 -1;15223 -1;1\
    1878 -1;15599 -1;15192 -1;15818 -1;15615 -1;15872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03593 B11136.107;09341 B11136.207;11391 B11136.128;13721 B11136.116;14953 B11136.117;13751 B11\
    136.134;14984 B11136.129;15175 B11136.118;15557 B11136.119;11572 B11136.215;11878 B11136.130;1\
    5223 B11136.203;15599 B11136.121;15192 B11136.206;15615 B11136.131;15818 B11136.213;15872 B111\
    36.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2020605) 67108864, degreeTerms% "09210 1;09\
    216 -1;17872 -1;19767 -1;19807 -1;21046 -1;23026 -1;27127 -1;27202 -1;31192 -1;23030 -1;27\
    129 -1;27204 -1;31193 -1;30601 -1;36917 -1;36970 -1;38074 -1;34804 -1;35299 -1;35349 -1;36\
    041 -1;38553 -1;39368 -1;39535 -1;40120 -1;38554 -1;39369 -1;39536 -1;40121 -1;40427 -1;40\
    599 -1;40669 -1;40812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09216 B11136.139;17872 B11136.140;19767 B11136.141;19807 B11136.142;21046 B11136.143;23026 B11\
    136.144;27127 B11136.145;27202 B11136.146;31192 B11136.147;23030 B11136.148;27129 B11136.149;2\
    7204 B11136.150;31193 B11136.151;30601 B11136.152;36917 B11136.153;36970 B11136.154;38074 B111\
    36.155;34804 B11136.156;35299 B11136.157;35349 B11136.158;36041 B11136.159;38553 B11136.160;39\
    368 B11136.161;39535 B11136.162;40120 B11136.163;38554 B11136.164;39369 B11136.165;39536 B1113\
    6.166;40121 B11136.167;40427 B11136.168;40599 B11136.169;40669 B11136.170;40812 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-262561) 67108864, degreeTerms% "09210 1;09215 -\
    1;18892 -1;19767 -1;20959 -1;21046 -1;26660 -1;27127 -1;31025 -1;31192 -1;26662 -1;27129 -1;31\
    027 -1;31193 -1;35652 -1;36917 -1;38033 -1;38074 -1;34967 -1;35299 -1;35916 -1;36041 -1;39277 \
    -1;39368 -1;40015 -1;40120 -1;39278 -1;39369 -1;40016 -1;40121 -1;40558 -1;40599 -1;40736 -1;4\
    0812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09215 B11136.139;18892 B11136.172;19767 B11136.141;20959 B11136.173;21046 B11136.143;26660 B11\
    136.174;27127 B11136.145;31025 B11136.175;31192 B11136.147;26662 B11136.176;27129 B11136.149;3\
    1027 B11136.177;31193 B11136.151;35652 B11136.178;36917 B11136.153;38033 B11136.179;38074 B111\
    36.155;34967 B11136.180;35299 B11136.157;35916 B11136.181;36041 B11136.159;39277 B11136.182;39\
    368 B11136.161;40015 B11136.183;40120 B11136.163;39278 B11136.184;39369 B11136.165;40016 B1113\
    6.185;40121 B11136.167;40558 B11136.186;40599 B11136.169;40736 B11136.187;40812 B11136.171"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-630755) 33554432, degreeTerms% "09210 1;09214 -\
    1;19339 -1;19807 -1;20959 -1;21046 -1;26853 -1;27202 -1;31025 -1;31192 -1;26855 -1;27204 -1;31\
    027 -1;31193 -1;36877 -1;36970 -1;38033 -1;38074 -1;35199 -1;35349 -1;35916 -1;36041 -1;39444 \
    -1;39535 -1;40015 -1;40120 -1;39445 -1;39536 -1;40016 -1;40121 -1;40632 -1;40669 -1;40736 -1;4\
    0812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09214 B11136.139;19339 B11136.188;19807 B11136.142;20959 B11136.173;21046 B11136.143;26853 B11\
    136.189;27202 B11136.146;31025 B11136.175;31192 B11136.147;26855 B11136.190;27204 B11136.150;3\
    1027 B11136.177;31193 B11136.151;36877 B11136.191;36970 B11136.154;38033 B11136.179;38074 B111\
    36.155;35199 B11136.192;35349 B11136.158;35916 B11136.181;36041 B11136.159;39444 B11136.193;39\
    535 B11136.162;40015 B11136.183;40120 B11136.163;39445 B11136.194;39536 B11136.166;40016 B1113\
    6.185;40121 B11136.167;40632 B11136.195;40669 B11136.170;40736 B11136.187;40812 B11136.171"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1409375) 67108864, degreeTerms% "09210 1;09\
    213 -1;22557 -1;23026 -1;26660 -1;27127 -1;26853 -1;27202 -1;31025 -1;31192 -1;28943 -1;30\
    601 -1;35652 -1;36917 -1;36877 -1;36970 -1;38033 -1;38074 -1;38503 -1;38553 -1;39277 -1;39\
    368 -1;39444 -1;39535 -1;40015 -1;40120 -1;40372 -1;40427 -1;40558 -1;40599 -1;40632 -1;40\
    669 -1;40736 -1;40812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09213 B11136.139;22557 B11136.197;23026 B11136.144;26660 B11136.174;27127 B11136.145;26853 B11\
    136.189;27202 B11136.146;31025 B11136.175;31192 B11136.147;28943 B11136.198;30601 B11136.152;3\
    5652 B11136.178;36917 B11136.153;36877 B11136.191;36970 B11136.154;38033 B11136.179;38074 B111\
    36.155;38503 B11136.199;38553 B11136.160;39277 B11136.182;39368 B11136.161;39444 B11136.193;39\
    535 B11136.162;40015 B11136.183;40120 B11136.163;40372 B11136.200;40427 B11136.168;40558 B1113\
    6.186;40599 B11136.169;40632 B11136.195;40669 B11136.170;40736 B11136.187;40812 B11136.171"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1128075) 67108864, degreeTerms% "09210 1;09\
    212 -1;22561 -1;23030 -1;26662 -1;27129 -1;26855 -1;27204 -1;31027 -1;31193 -1;28943 -1;30\
    601 -1;35652 -1;36917 -1;36877 -1;36970 -1;38033 -1;38074 -1;38504 -1;38554 -1;39278 -1;39\
    369 -1;39445 -1;39536 -1;40016 -1;40121 -1;40372 -1;40427 -1;40558 -1;40599 -1;40632 -1;40\
    669 -1;40736 -1;40812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09212 B11136.139;22561 B11136.209;23030 B11136.148;26662 B11136.176;27129 B11136.149;26855 B11\
    136.190;27204 B11136.150;31027 B11136.177;31193 B11136.151;28943 B11136.198;30601 B11136.152;3\
    5652 B11136.178;36917 B11136.153;36877 B11136.191;36970 B11136.154;38033 B11136.179;38074 B111\
    36.155;38504 B11136.202;38554 B11136.164;39278 B11136.184;39369 B11136.165;39445 B11136.194;39\
    536 B11136.166;40016 B11136.185;40121 B11136.167;40372 B11136.200;40427 B11136.168;40558 B1113\
    6.186;40599 B11136.169;40632 B11136.195;40669 B11136.170;40736 B11136.187;40812 B11136.171"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-350655) 67108864, degreeTerms% "09210 1;09211 -\
    1;34721 -1;34804 -1;34967 -1;35299 -1;35199 -1;35349 -1;35916 -1;36041 -1;38503 -1;38553 -1;39\
    277 -1;39368 -1;39444 -1;39535 -1;40015 -1;40120 -1;38504 -1;38554 -1;39278 -1;39369 -1;39445 \
    -1;39536 -1;40016 -1;40121 -1;40372 -1;40427 -1;40558 -1;40599 -1;40632 -1;40669 -1;40736 -1;4\
    0812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09211 B11136.139;34721 B11136.201;34804 B11136.156;34967 B11136.180;35299 B11136.157;35199 B11\
    136.192;35349 B11136.158;35916 B11136.181;36041 B11136.159;38503 B11136.199;38553 B11136.160;3\
    9277 B11136.182;39368 B11136.161;39444 B11136.193;39535 B11136.162;40015 B11136.183;40120 B111\
    36.163;38504 B11136.202;38554 B11136.164;39278 B11136.184;39369 B11136.165;39445 B11136.194;39\
    536 B11136.166;40016 B11136.185;40121 B11136.167;40372 B11136.200;40427 B11136.168;40558 B1113\
    6.186;40599 B11136.169;40632 B11136.195;40669 B11136.170;40736 B11136.187;40812 B11136.171"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1793535) 67108864, degreeTerms% "03606 1;0\
    3608 -1;09223 -1;11426 -1;11531 -1;11886 -1;13627 -1;15048 -1;15132 -1;15637 -1;13728 -1;1\
    5074 -1;15203 -1;15681 -1;15130 -1;15635 -1;15801 -1;15877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03608 B11136.107;09223 B11136.137;11426 B11136.126;13627 B11136.112;15048 B11136.113;13728 B11\
    136.205;15074 B11136.210;15130 B11136.216;15635 B11136.115;11531 B11136.138;11886 B11136.130;1\
    5132 B11136.203;15637 B11136.121;15203 B11136.206;15681 B11136.131;15801 B11136.204;15877 B111\
    36.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-362663) 33554432, degreeTerms% "03606 1;03614 \
    -1;08526 -1;11426 -1;11472 -1;11886 -1;11424 -1;15048 -1;15071 -1;15637 -1;11471 -1;15074 -1;1\
    5123 -1;15681 -1;11884 -1;15635 -1;15678 -1;15877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03614 B11136.107;08526 B11136.124;11424 B11136.109;11471 B11136.125;11884 B11136.111;11426 B11\
    136.126;15048 B11136.113;15074 B11136.210;15635 B11136.115;11472 B11136.128;15071 B11136.117;1\
    5123 B11136.129;15678 B11136.119;11886 B11136.130;15637 B11136.121;15681 B11136.131;15877 B111\
    36.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-631937) 67108864, degreeTerms% "03606 1;03607 \
    -1;09349 -1;11531 -1;11472 -1;11886 -1;13724 -1;15132 -1;15071 -1;15637 -1;13823 -1;15203 -1;1\
    5123 -1;15681 -1;15199 -1;15801 -1;15678 -1;15877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03607 B11136.107;09349 B11136.207;11472 B11136.128;13724 B11136.116;15071 B11136.117;13823 B11\
    136.134;15123 B11136.129;15199 B11136.217;15678 B11136.119;11531 B11136.138;11886 B11136.130;1\
    5132 B11136.203;15637 B11136.121;15203 B11136.206;15681 B11136.131;15801 B11136.204;15877 B111\
    36.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-34953) 2097152, degreeTerms% "03606 1;0361\
    1 -1;09220 -1;13627 -1;11424 -1;15048 -1;13724 -1;15132 -1;15071 -1;15637 -1;11528 -1;1513\
    0 -1;11884 -1;15635 -1;15199 -1;15801 -1;15678 -1;15877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03611 B11136.107;09220 B11136.108;11424 B11136.109;11528 B11136.110;11884 B11136.111;13627 B11\
    136.112;15048 B11136.113;15130 B11136.216;15635 B11136.115;13724 B11136.116;15071 B11136.117;1\
    5199 B11136.217;15678 B11136.119;15132 B11136.203;15637 B11136.121;15801 B11136.204;15877 B111\
    36.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1210465) 67108864, degreeTerms% "03606 1;0\
    3610 -1;09348 -1;13728 -1;11471 -1;15074 -1;13823 -1;15203 -1;15123 -1;15681 -1;11528 -1;1\
    5130 -1;11884 -1;15635 -1;15199 -1;15801 -1;15678 -1;15877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03610 B11136.107;09348 B11136.132;11471 B11136.125;11528 B11136.110;11884 B11136.111;13728 B11\
    136.205;15074 B11136.210;15130 B11136.216;15635 B11136.115;13823 B11136.134;15123 B11136.129;1\
    5199 B11136.217;15678 B11136.119;15203 B11136.206;15681 B11136.131;15801 B11136.204;15877 B111\
    36.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-388979) 33554432, degreeTerms% "09217 1;09\
    223 -1;17873 -1;19768 -1;19810 -1;21047 -1;23010 -1;27130 -1;27196 -1;31195 -1;23031 -1;27\
    141 -1;27208 -1;31207 -1;30585 -1;36918 -1;36964 -1;38075 -1;34813 -1;35316 -1;35367 -1;36\
    060 -1;38555 -1;39370 -1;39539 -1;40122 -1;38565 -1;39381 -1;39550 -1;40134 -1;40428 -1;40\
    600 -1;40671 -1;40813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09223 B11136.139;17873 B11136.140;19768 B11136.141;19810 B11136.142;21047 B11136.143;23010 B11\
    136.144;27130 B11136.145;27196 B11136.218;31195 B11136.147;23031 B11136.148;27141 B11136.149;2\
    7208 B11136.219;31207 B11136.151;30585 B11136.152;36918 B11136.153;36964 B11136.208;38075 B111\
    36.155;34813 B11136.156;35316 B11136.157;35367 B11136.158;36060 B11136.159;38555 B11136.160;39\
    370 B11136.161;39539 B11136.162;40122 B11136.163;38565 B11136.164;39381 B11136.165;39550 B1113\
    6.166;40134 B11136.167;40428 B11136.168;40600 B11136.169;40671 B11136.170;40813 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11216


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-308645) 16777216, degreeTerms% "09217 1;09222 -\
    1;18911 -1;19768 -1;20961 -1;21047 -1;26663 -1;27130 -1;31029 -1;31195 -1;26673 -1;27141 -1;31\
    040 -1;31207 -1;35660 -1;36918 -1;38034 -1;38075 -1;34994 -1;35316 -1;35926 -1;36060 -1;39279 \
    -1;39370 -1;40017 -1;40122 -1;39290 -1;39381 -1;40029 -1;40134 -1;40559 -1;40600 -1;40737 -1;4\
    0813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09222 B11136.139;18911 B11136.172;19768 B11136.141;20961 B11136.173;21047 B11136.143;26663 B11\
    136.174;27130 B11136.145;31029 B11136.175;31195 B11136.147;26673 B11136.176;27141 B11136.149;3\
    1040 B11136.177;31207 B11136.151;35660 B11136.178;36918 B11136.153;38034 B11136.179;38075 B111\
    36.155;34994 B11136.180;35316 B11136.157;35926 B11136.181;36060 B11136.159;39279 B11136.182;39\
    370 B11136.161;40017 B11136.183;40122 B11136.163;39290 B11136.184;39381 B11136.165;40029 B1113\
    6.185;40134 B11136.167;40559 B11136.186;40600 B11136.169;40737 B11136.187;40813 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-183643) 33554432, degreeTerms% "09217 1;09221 -\
    1;19342 -1;19810 -1;20961 -1;21047 -1;26839 -1;27196 -1;31029 -1;31195 -1;26860 -1;27208 -1;31\
    040 -1;31207 -1;36863 -1;36964 -1;38034 -1;38075 -1;35208 -1;35367 -1;35926 -1;36060 -1;39448 \
    -1;39539 -1;40017 -1;40122 -1;39459 -1;39550 -1;40029 -1;40134 -1;40634 -1;40671 -1;40737 -1;4\
    0813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09221 B11136.139;19342 B11136.188;19810 B11136.142;20961 B11136.173;21047 B11136.143;26839 B11\
    136.189;27196 B11136.218;31029 B11136.175;31195 B11136.147;26860 B11136.190;27208 B11136.219;3\
    1040 B11136.177;31207 B11136.151;36863 B11136.191;36964 B11136.208;38034 B11136.179;38075 B111\
    36.155;35208 B11136.192;35367 B11136.158;35926 B11136.181;36060 B11136.159;39448 B11136.193;39\
    539 B11136.162;40017 B11136.183;40122 B11136.163;39459 B11136.194;39550 B11136.166;40029 B1113\
    6.185;40134 B11136.167;40634 B11136.195;40671 B11136.170;40737 B11136.187;40813 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-359121) 67108864, degreeTerms% "09217 1;09220 -\
    1;22547 -1;23010 -1;26663 -1;27130 -1;26839 -1;27196 -1;31029 -1;31195 -1;28919 -1;30585 -1;35\
    660 -1;36918 -1;36863 -1;36964 -1;38034 -1;38075 -1;38505 -1;38555 -1;39279 -1;39370 -1;39448 \
    -1;39539 -1;40017 -1;40122 -1;40373 -1;40428 -1;40559 -1;40600 -1;40634 -1;40671 -1;40737 -1;4\
    0813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09220 B11136.139;22547 B11136.197;23010 B11136.144;26663 B11136.174;27130 B11136.145;26839 B11\
    136.189;27196 B11136.218;31029 B11136.175;31195 B11136.147;28919 B11136.198;30585 B11136.152;3\
    5660 B11136.178;36918 B11136.153;36863 B11136.191;36964 B11136.208;38034 B11136.179;38075 B111\
    36.155;38505 B11136.211;38555 B11136.160;39279 B11136.182;39370 B11136.161;39448 B11136.193;39\
    539 B11136.162;40017 B11136.183;40122 B11136.163;40373 B11136.200;40428 B11136.168;40559 B1113\
    6.186;40600 B11136.169;40634 B11136.195;40671 B11136.170;40737 B11136.187;40813 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-59893) 16777216, degreeTerms% "09217 1;0921\
    9 -1;22562 -1;23031 -1;26673 -1;27141 -1;26860 -1;27208 -1;31040 -1;31207 -1;28919 -1;3058\
    5 -1;35660 -1;36918 -1;36863 -1;36964 -1;38034 -1;38075 -1;38511 -1;38565 -1;39290 -1;3938\
    1 -1;39459 -1;39550 -1;40029 -1;40134 -1;40373 -1;40428 -1;40559 -1;40600 -1;40634 -1;4067\
    1 -1;40737 -1;40813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09219 B11136.139;22562 B11136.209;23031 B11136.148;26673 B11136.176;27141 B11136.149;26860 B11\
    136.190;27208 B11136.219;31040 B11136.177;31207 B11136.151;28919 B11136.198;30585 B11136.152;3\
    5660 B11136.178;36918 B11136.153;36863 B11136.191;36964 B11136.208;38034 B11136.179;38075 B111\
    36.155;38511 B11136.202;38565 B11136.164;39290 B11136.184;39381 B11136.165;39459 B11136.194;39\
    550 B11136.166;40029 B11136.185;40134 B11136.167;40373 B11136.200;40428 B11136.168;40559 B1113\
    6.186;40600 B11136.169;40634 B11136.195;40671 B11136.170;40737 B11136.187;40813 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1638173) 67108864, degreeTerms% "09217 1;09\
    218 -1;34729 -1;34813 -1;34994 -1;35316 -1;35208 -1;35367 -1;35926 -1;36060 -1;38505 -1;38\
    555 -1;39279 -1;39370 -1;39448 -1;39539 -1;40017 -1;40122 -1;38511 -1;38565 -1;39290 -1;39\
    381 -1;39459 -1;39550 -1;40029 -1;40134 -1;40373 -1;40428 -1;40559 -1;40600 -1;40634 -1;40\
    671 -1;40737 -1;40813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09218 B11136.139;34729 B11136.201;34813 B11136.156;34994 B11136.180;35316 B11136.157;35208 B11\
    136.192;35367 B11136.158;35926 B11136.181;36060 B11136.159;38505 B11136.211;38555 B11136.160;3\
    9279 B11136.182;39370 B11136.161;39448 B11136.193;39539 B11136.162;40017 B11136.183;40122 B111\
    36.163;38511 B11136.202;38565 B11136.164;39290 B11136.184;39381 B11136.165;39459 B11136.194;39\
    550 B11136.166;40029 B11136.185;40134 B11136.167;40373 B11136.200;40428 B11136.168;40559 B1113\
    6.186;40600 B11136.169;40634 B11136.195;40671 B11136.170;40737 B11136.187;40813 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03623 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-169675) 16777216, degreeTerms% "03623 1;03626 -\
    1;09229 -1;11432 -1;11537 -1;11892 -1;13641 -2;15055 -2;15144 -2;15650 -2;15156 -1;15655 -1;15\
    806 -1;15882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03626 B11136.107;09229 B11136.108;11432 B11136.109;11537 B11136.110;11892 B11136.111;13641 B11\
    136.112;15055 B11136.113;15144 B11136.216;15650 B11136.115;13641 B11136.116;15055 B11136.117;1\
    5144 B11136.217;15650 B11136.119;15156 B11136.203;15655 B11136.121;15806 B11136.204;15882 B111\
    36.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03623 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-739515) 67108864, degreeTerms% "03623 1;03630 -\
    1;08532 -1;11432 -1;11478 -1;11892 -1;11444 -2;15055 -2;15097 -2;15650 -2;11896 -1;15655 -1;15\
    684 -1;15882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03630 B11136.107;08532 B11136.124;11432 B11136.109;11478 B11136.125;11892 B11136.111;11444 B11\
    136.126;15055 B11136.113;15097 B11136.210;15650 B11136.115;11444 B11136.128;15055 B11136.117;1\
    5097 B11136.220;15650 B11136.119;11896 B11136.130;15655 B11136.121;15684 B11136.131;15882 B111\
    36.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03623 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-685951) 33554432, degreeTerms% "03623 1;03625 -\
    1;09355 -1;11537 -1;11478 -1;11892 -1;13764 -2;15144 -2;15097 -2;15650 -2;15211 -1;15806 -1;15\
    684 -1;15882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03625 B11136.107;09355 B11136.132;11478 B11136.125;11537 B11136.110;11892 B11136.111;13764 B11\
    136.205;15097 B11136.210;15144 B11136.216;15650 B11136.115;13764 B11136.221;15097 B11136.220;1\
    5144 B11136.217;15650 B11136.119;15211 B11136.206;15684 B11136.131;15806 B11136.204;15882 B111\
    36.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03623 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2045331) 67108864, degreeTerms% "03623 1;03624 \
    -1;09261 -1;13641 -1;11444 -1;15055 -1;13764 -1;15144 -1;15097 -1;15650 -1;11548 -1;15156 -1;1\
    1896 -1;15655 -1;15211 -1;15806 -1;15684 -1;15882 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03624 B11136.136;09261 B11136.137;11444 B11136.126;13641 B11136.112;15055 B11136.113;13764 B11\
    136.205;15097 B11136.210;15144 B11136.216;15650 B11136.115;11548 B11136.138;11896 B11136.130;1\
    5156 B11136.203;15655 B11136.121;15211 B11136.206;15684 B11136.131;15806 B11136.204;15882 B111\
    36.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2045331) 67108864, degreeTerms% "03623 1;03624 \
    -1;09261 -1;13641 -1;11444 -1;15055 -1;13764 -1;15144 -1;15097 -1;15650 -1;11548 -1;15156 -1;1\
    1896 -1;15655 -1;15211 -1;15806 -1;15684 -1;15882 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-584385) 67108864, degreeTerms% "09224 1;09229 \
    -1;17874 -1;19769 -1;19811 -1;21048 -1;23012 -2;27131 -2;27198 -2;31197 -2;30586 -1;36919 -1;3\
    6965 -1;38076 -1;34814 -1;35317 -1;35368 -1;36061 -1;38556 -2;39371 -2;39540 -2;40123 -2;4042\
    9 -1;40601 -1;40672 -1;40814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09229 B11136.139;17874 B11136.140;19769 B11136.141;19811 B11136.142;21048 B11136.143;23012 B11\
    136.144;27131 B11136.145;27198 B11136.218;31197 B11136.147;23012 B11136.148;27131 B11136.149;2\
    7198 B11136.219;31197 B11136.151;30586 B11136.152;36919 B11136.153;36965 B11136.208;38076 B111\
    36.155;34814 B11136.156;35317 B11136.157;35368 B11136.158;36061 B11136.159;38556 B11136.160;39\
    371 B11136.161;39540 B11136.162;40123 B11136.163;38556 B11136.164;39371 B11136.165;39540 B1113\
    6.166;40123 B11136.167;40429 B11136.168;40601 B11136.169;40672 B11136.170;40814 B11136.171"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-750601) 33554432, degreeTerms% "09224 1;09228 \
    -1;18912 -1;19769 -1;20962 -1;21048 -1;26664 -2;27131 -2;31030 -2;31197 -2;35662 -1;36919 -1;3\
    8035 -1;38076 -1;34995 -1;35317 -1;35927 -1;36061 -1;39280 -2;39371 -2;40018 -2;40123 -2;4056\
    0 -1;40601 -1;40738 -1;40814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09228 B11136.139;18912 B11136.172;19769 B11136.141;20962 B11136.173;21048 B11136.143;26664 B11\
    136.174;27131 B11136.145;31030 B11136.175;31197 B11136.147;26664 B11136.176;27131 B11136.149;3\
    1030 B11136.177;31197 B11136.151;35662 B11136.178;36919 B11136.153;38035 B11136.179;38076 B111\
    36.155;34995 B11136.180;35317 B11136.157;35927 B11136.181;36061 B11136.159;39280 B11136.182;39\
    371 B11136.161;40018 B11136.183;40123 B11136.163;39280 B11136.184;39371 B11136.165;40018 B1113\
    6.185;40123 B11136.167;40560 B11136.186;40601 B11136.169;40738 B11136.187;40814 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-695205) 67108864, degreeTerms% "09224 1;09227 \
    -1;19343 -1;19811 -1;20962 -1;21048 -1;26841 -2;27198 -2;31030 -2;31197 -2;36864 -1;36965 -1;3\
    8035 -1;38076 -1;35209 -1;35368 -1;35927 -1;36061 -1;39449 -2;39540 -2;40018 -2;40123 -2;4063\
    5 -1;40672 -1;40738 -1;40814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09227 B11136.139;19343 B11136.188;19811 B11136.142;20962 B11136.173;21048 B11136.143;26841 B11\
    136.189;27198 B11136.218;31030 B11136.175;31197 B11136.147;26841 B11136.190;27198 B11136.219;3\
    1030 B11136.177;31197 B11136.151;36864 B11136.191;36965 B11136.208;38035 B11136.179;38076 B111\
    36.155;35209 B11136.192;35368 B11136.158;35927 B11136.181;36061 B11136.159;39449 B11136.193;39\
    540 B11136.162;40018 B11136.183;40123 B11136.163;39449 B11136.194;39540 B11136.166;40018 B1113\
    6.185;40123 B11136.167;40635 B11136.195;40672 B11136.170;40738 B11136.187;40814 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-405775) 67108864, degreeTerms% "09224 1;09\
    226 -1;22549 -1;23012 -1;26664 -1;27131 -1;26841 -1;27198 -1;31030 -1;31197 -1;28923 -1;30\
    586 -1;35662 -1;36919 -1;36864 -1;36965 -1;38035 -1;38076 -1;38506 -1;38556 -1;39280 -1;39\
    371 -1;39449 -1;39540 -1;40018 -1;40123 -1;40374 -1;40429 -1;40560 -1;40601 -1;40635 -1;40\
    672 -1;40738 -1;40814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09226 B11136.196;22549 B11136.197;23012 B11136.144;26664 B11136.174;27131 B11136.145;26841 B11\
    136.189;27198 B11136.218;31030 B11136.175;31197 B11136.147;28923 B11136.198;30586 B11136.152;3\
    5662 B11136.178;36919 B11136.153;36864 B11136.191;36965 B11136.208;38035 B11136.179;38076 B111\
    36.155;38506 B11136.199;38556 B11136.160;39280 B11136.182;39371 B11136.161;39449 B11136.193;39\
    540 B11136.162;40018 B11136.183;40123 B11136.163;40374 B11136.200;40429 B11136.168;40560 B1113\
    6.186;40601 B11136.169;40635 B11136.195;40672 B11136.170;40738 B11136.187;40814 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-405775) 67108864, degreeTerms% "09224 1;09\
    226 -1;22549 -1;23012 -1;26664 -1;27131 -1;26841 -1;27198 -1;31030 -1;31197 -1;28923 -1;30\
    586 -1;35662 -1;36919 -1;36864 -1;36965 -1;38035 -1;38076 -1;38506 -1;38556 -1;39280 -1;39\
    371 -1;39449 -1;39540 -1;40018 -1;40123 -1;40374 -1;40429 -1;40560 -1;40601 -1;40635 -1;40\
    672 -1;40738 -1;40814 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3205497) 67108864, degreeTerms% "09224 1;0\
    9225 -1;34730 -1;34814 -1;34995 -1;35317 -1;35209 -1;35368 -1;35927 -1;36061 -1;38506 -2;3\
    8556 -2;39280 -2;39371 -2;39449 -2;39540 -2;40018 -2;40123 -2;40374 -1;40429 -1;40560 -1;4\
    0601 -1;40635 -1;40672 -1;40738 -1;40814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09225 B11136.139;34730 B11136.201;34814 B11136.156;34995 B11136.180;35317 B11136.157;35209 B11\
    136.192;35368 B11136.158;35927 B11136.181;36061 B11136.159;38506 B11136.199;38556 B11136.160;3\
    9280 B11136.182;39371 B11136.161;39449 B11136.193;39540 B11136.162;40018 B11136.183;40123 B111\
    36.163;38506 B11136.202;38556 B11136.164;39280 B11136.184;39371 B11136.165;39449 B11136.194;39\
    540 B11136.166;40018 B11136.185;40123 B11136.167;40374 B11136.200;40429 B11136.168;40560 B1113\
    6.186;40601 B11136.169;40635 B11136.195;40672 B11136.170;40738 B11136.187;40814 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11232


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-359247) 67108864, degreeTerms% "09230 1;09236 -\
    1;17875 -1;19771 -1;19813 -1;21049 -1;23014 -1;27133 -1;27200 -1;31198 -1;23033 -1;27143 -1;27\
    210 -1;31208 -1;30589 -1;36921 -1;36967 -1;38077 -1;34808 -1;35310 -1;35361 -1;36053 -1;38557 \
    -1;39372 -1;39541 -1;40124 -1;38566 -1;39382 -1;39551 -1;40135 -1;40430 -1;40602 -1;40673 -1;4\
    0815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09236 B11136.139;17875 B11136.140;19771 B11136.141;19813 B11136.142;21049 B11136.143;23014 B11\
    136.144;27133 B11136.145;27200 B11136.218;31198 B11136.147;23033 B11136.148;27143 B11136.149;2\
    7210 B11136.219;31208 B11136.151;30589 B11136.152;36921 B11136.153;36967 B11136.208;38077 B111\
    36.155;34808 B11136.156;35310 B11136.157;35361 B11136.158;36053 B11136.159;38557 B11136.160;39\
    372 B11136.161;39541 B11136.162;40124 B11136.163;38566 B11136.164;39382 B11136.165;39551 B1113\
    6.166;40135 B11136.167;40430 B11136.168;40602 B11136.169;40673 B11136.170;40815 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-692475) 33554432, degreeTerms% "09230 1;09235 -\
    1;18913 -1;19771 -1;20963 -1;21049 -1;26665 -1;27133 -1;31031 -1;31198 -1;26674 -1;27143 -1;31\
    041 -1;31208 -1;35664 -1;36921 -1;38036 -1;38077 -1;34991 -1;35310 -1;35919 -1;36053 -1;39281 \
    -1;39372 -1;40019 -1;40124 -1;39291 -1;39382 -1;40030 -1;40135 -1;40561 -1;40602 -1;40739 -1;4\
    0815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09235 B11136.139;18913 B11136.172;19771 B11136.141;20963 B11136.173;21049 B11136.143;26665 B11\
    136.174;27133 B11136.145;31031 B11136.175;31198 B11136.147;26674 B11136.176;27143 B11136.149;3\
    1041 B11136.177;31208 B11136.151;35664 B11136.178;36921 B11136.153;38036 B11136.179;38077 B111\
    36.155;34991 B11136.180;35310 B11136.157;35919 B11136.181;36053 B11136.159;39281 B11136.182;39\
    372 B11136.161;40019 B11136.183;40124 B11136.163;39291 B11136.184;39382 B11136.165;40030 B1113\
    6.185;40135 B11136.167;40561 B11136.186;40602 B11136.169;40739 B11136.187;40815 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2243659) 67108864, degreeTerms% "09230 1;09\
    234 -1;19344 -1;19813 -1;20963 -1;21049 -1;26842 -1;27200 -1;31031 -1;31198 -1;26861 -1;27\
    210 -1;31041 -1;31208 -1;36866 -1;36967 -1;38036 -1;38077 -1;35203 -1;35361 -1;35919 -1;36\
    053 -1;39450 -1;39541 -1;40019 -1;40124 -1;39460 -1;39551 -1;40030 -1;40135 -1;40636 -1;40\
    673 -1;40739 -1;40815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09234 B11136.139;19344 B11136.188;19813 B11136.142;20963 B11136.173;21049 B11136.143;26842 B11\
    136.189;27200 B11136.218;31031 B11136.175;31198 B11136.147;26861 B11136.190;27210 B11136.219;3\
    1041 B11136.177;31208 B11136.151;36866 B11136.191;36967 B11136.208;38036 B11136.179;38077 B111\
    36.155;35203 B11136.192;35361 B11136.158;35919 B11136.181;36053 B11136.159;39450 B11136.193;39\
    541 B11136.162;40019 B11136.183;40124 B11136.163;39460 B11136.194;39551 B11136.166;40030 B1113\
    6.185;40135 B11136.167;40636 B11136.195;40673 B11136.170;40739 B11136.187;40815 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-41237) 67108864, degreeTerms% "09230 1;0923\
    3 -1;22550 -1;23014 -1;26665 -1;27133 -1;26842 -1;27200 -1;31031 -1;31198 -1;28928 -1;3058\
    9 -1;35664 -1;36921 -1;36866 -1;36967 -1;38036 -1;38077 -1;38507 -1;38557 -1;39281 -1;3937\
    2 -1;39450 -1;39541 -1;40019 -1;40124 -1;40375 -1;40430 -1;40561 -1;40602 -1;40636 -1;4067\
    3 -1;40739 -1;40815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09233 B11136.139;22550 B11136.197;23014 B11136.144;26665 B11136.174;27133 B11136.145;26842 B11\
    136.189;27200 B11136.218;31031 B11136.175;31198 B11136.147;28928 B11136.198;30589 B11136.152;3\
    5664 B11136.178;36921 B11136.153;36866 B11136.191;36967 B11136.208;38036 B11136.179;38077 B111\
    36.155;38507 B11136.199;38557 B11136.160;39281 B11136.182;39372 B11136.161;39450 B11136.193;39\
    541 B11136.162;40019 B11136.183;40124 B11136.163;40375 B11136.200;40430 B11136.168;40561 B1113\
    6.186;40602 B11136.169;40636 B11136.195;40673 B11136.170;40739 B11136.187;40815 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-78885) 67108864, degreeTerms% "09230 1;0923\
    2 -1;22563 -1;23033 -1;26674 -1;27143 -1;26861 -1;27210 -1;31041 -1;31208 -1;28928 -1;3058\
    9 -1;35664 -1;36921 -1;36866 -1;36967 -1;38036 -1;38077 -1;38512 -1;38566 -1;39291 -1;3938\
    2 -1;39460 -1;39551 -1;40030 -1;40135 -1;40375 -1;40430 -1;40561 -1;40602 -1;40636 -1;4067\
    3 -1;40739 -1;40815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09232 B11136.139;22563 B11136.209;23033 B11136.148;26674 B11136.176;27143 B11136.149;26861 B11\
    136.190;27210 B11136.219;31041 B11136.177;31208 B11136.151;28928 B11136.198;30589 B11136.152;3\
    5664 B11136.178;36921 B11136.153;36866 B11136.191;36967 B11136.208;38036 B11136.179;38077 B111\
    36.155;38512 B11136.202;38566 B11136.164;39291 B11136.184;39382 B11136.165;39460 B11136.194;39\
    551 B11136.166;40030 B11136.185;40135 B11136.167;40375 B11136.200;40430 B11136.168;40561 B1113\
    6.186;40602 B11136.169;40636 B11136.195;40673 B11136.170;40739 B11136.187;40815 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3309565) 67108864, degreeTerms% "09230 1;09\
    231 -1;34724 -1;34808 -1;34991 -1;35310 -1;35203 -1;35361 -1;35919 -1;36053 -1;38507 -1;38\
    557 -1;39281 -1;39372 -1;39450 -1;39541 -1;40019 -1;40124 -1;38512 -1;38566 -1;39291 -1;39\
    382 -1;39460 -1;39551 -1;40030 -1;40135 -1;40375 -1;40430 -1;40561 -1;40602 -1;40636 -1;40\
    673 -1;40739 -1;40815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09231 B11136.139;34724 B11136.201;34808 B11136.156;34991 B11136.180;35310 B11136.157;35203 B11\
    136.192;35361 B11136.158;35919 B11136.181;36053 B11136.159;38507 B11136.199;38557 B11136.160;3\
    9281 B11136.182;39372 B11136.161;39450 B11136.193;39541 B11136.162;40019 B11136.183;40124 B111\
    36.163;38512 B11136.202;38566 B11136.164;39291 B11136.184;39382 B11136.165;39460 B11136.194;39\
    551 B11136.166;40030 B11136.185;40135 B11136.167;40375 B11136.200;40430 B11136.168;40561 B1113\
    6.186;40602 B11136.169;40636 B11136.195;40673 B11136.170;40739 B11136.187;40815 B11136.171"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2439043) 67108864, degreeTerms% "03588 1;03591 \
    -1;09243 -1;11325 -1;11510 -1;11856 -1;13655 -1;14979 -1;15161 -1;15550 -1;13754 -1;14986 -1;1\
    5174 -1;15556 -1;15194 -1;15617 -1;15818 -1;15871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03591 B11136.107;09243 B11136.132;11325 B11136.125;11510 B11136.110;11856 B11136.111;13655 B11\
    136.133;14979 B11136.127;15161 B11136.114;15550 B11136.115;13754 B11136.134;14986 B11136.129;1\
    5174 B11136.118;15556 B11136.119;15194 B11136.206;15617 B11136.131;15818 B11136.222;15871 B111\
    36.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (199649) 16777216, degreeTerms% "03588 1;0360\
    0 -1;08511 -1;11325 -1;11298 -1;11856 -1;11369 -1;14979 -1;14937 -1;15550 -1;11390 -1;1498\
    6 -1;14951 -1;15556 -1;11877 -1;15617 -1;15597 -1;15871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03600 B11136.107;08511 B11136.124;11298 B11136.109;11325 B11136.125;11856 B11136.111;11369 B11\
    136.126;14937 B11136.113;14979 B11136.127;15550 B11136.115;11390 B11136.128;14951 B11136.117;1\
    4986 B11136.129;15556 B11136.119;11877 B11136.130;15597 B11136.121;15617 B11136.131;15871 B111\
    36.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (247441) 33554432, degreeTerms% "03588 1;0359\
    5 -1;09214 -1;11510 -1;11298 -1;11856 -1;13690 -1;15161 -1;14937 -1;15550 -1;13718 -1;1517\
    4 -1;14951 -1;15556 -1;15221 -1;15818 -1;15597 -1;15871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03595 B11136.107;09214 B11136.108;11298 B11136.109;11510 B11136.110;11856 B11136.111;13690 B11\
    136.112;14937 B11136.113;15161 B11136.114;15550 B11136.115;13718 B11136.116;14951 B11136.117;1\
    5174 B11136.118;15556 B11136.119;15221 B11136.203;15597 B11136.121;15818 B11136.222;15871 B111\
    36.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5126615) 67108864, degreeTerms% "03588 1;03590 \
    -1;09254 -1;13655 -1;11369 -1;14979 -1;13690 -1;15161 -1;14937 -1;15550 -1;11573 -1;15194 -1;1\
    1877 -1;15617 -1;15221 -1;15818 -1;15597 -1;15871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03590 B11136.107;09254 B11136.214;11369 B11136.126;13690 B11136.112;14937 B11136.113;13655 B11\
    136.133;14979 B11136.127;15161 B11136.114;15550 B11136.115;11573 B11136.215;11877 B11136.130;1\
    5221 B11136.203;15597 B11136.121;15194 B11136.206;15617 B11136.131;15818 B11136.222;15871 B111\
    36.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-246783) 67108864, degreeTerms% "03588 1;03589 \
    -1;09340 -1;13754 -1;11390 -1;14986 -1;13718 -1;15174 -1;14951 -1;15556 -1;11573 -1;15194 -1;1\
    1877 -1;15617 -1;15221 -1;15818 -1;15597 -1;15871 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03589 B11136.107;09340 B11136.207;11390 B11136.128;13718 B11136.116;14951 B11136.117;13754 B11\
    136.134;14986 B11136.129;15174 B11136.118;15556 B11136.119;11573 B11136.215;11877 B11136.130;1\
    5221 B11136.203;15597 B11136.121;15194 B11136.206;15617 B11136.131;15818 B11136.222;15871 B111\
    36.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-85937) 8388608, degreeTerms% "09237 1;0924\
    3 -1;17876 -1;19772 -1;19814 -1;21050 -1;23018 -1;27135 -1;27202 -1;31199 -1;23037 -1;2714\
    5 -1;27212 -1;31209 -1;30596 -1;36925 -1;36970 -1;38079 -1;34815 -1;35318 -1;35369 -1;3606\
    2 -1;38560 -1;39376 -1;39545 -1;40129 -1;38569 -1;39386 -1;39555 -1;40140 -1;40434 -1;4060\
    6 -1;40677 -1;40816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09243 B11136.139;17876 B11136.140;19772 B11136.141;19814 B11136.142;21050 B11136.143;23018 B11\
    136.144;27135 B11136.145;27202 B11136.218;31199 B11136.147;23037 B11136.148;27145 B11136.149;2\
    7212 B11136.219;31209 B11136.151;30596 B11136.152;36925 B11136.153;36970 B11136.208;38079 B111\
    36.155;34815 B11136.156;35318 B11136.157;35369 B11136.158;36062 B11136.159;38560 B11136.160;39\
    376 B11136.161;39545 B11136.162;40129 B11136.163;38569 B11136.164;39386 B11136.165;39555 B1113\
    6.166;40140 B11136.167;40434 B11136.168;40606 B11136.169;40677 B11136.170;40816 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (226669) 33554432, degreeTerms% "09237 1;09242 -\
    1;18896 -1;19772 -1;20964 -1;21050 -1;26667 -1;27135 -1;31032 -1;31199 -1;26676 -1;27145 -1;31\
    042 -1;31209 -1;35656 -1;36925 -1;38037 -1;38079 -1;34973 -1;35318 -1;35928 -1;36062 -1;39285 \
    -1;39376 -1;40024 -1;40129 -1;39295 -1;39386 -1;40035 -1;40140 -1;40565 -1;40606 -1;40740 -1;4\
    0816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09242 B11136.139;18896 B11136.172;19772 B11136.141;20964 B11136.173;21050 B11136.143;26667 B11\
    136.174;27135 B11136.145;31032 B11136.175;31199 B11136.147;26676 B11136.176;27145 B11136.149;3\
    1042 B11136.177;31209 B11136.151;35656 B11136.178;36925 B11136.153;38037 B11136.179;38079 B111\
    36.155;34973 B11136.180;35318 B11136.157;35928 B11136.181;36062 B11136.159;39285 B11136.182;39\
    376 B11136.161;40024 B11136.183;40129 B11136.163;39295 B11136.184;39386 B11136.165;40035 B1113\
    6.185;40140 B11136.167;40565 B11136.186;40606 B11136.169;40740 B11136.187;40816 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (560273) 16777216, degreeTerms% "09237 1;09241 -\
    1;19339 -1;19814 -1;20964 -1;21050 -1;26844 -1;27202 -1;31032 -1;31199 -1;26863 -1;27212 -1;31\
    042 -1;31209 -1;36869 -1;36970 -1;38037 -1;38079 -1;35199 -1;35369 -1;35928 -1;36062 -1;39454 \
    -1;39545 -1;40024 -1;40129 -1;39464 -1;39555 -1;40035 -1;40140 -1;40640 -1;40677 -1;40740 -1;4\
    0816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09241 B11136.139;19339 B11136.223;19814 B11136.142;20964 B11136.173;21050 B11136.143;26844 B11\
    136.189;27202 B11136.218;31032 B11136.175;31199 B11136.147;26863 B11136.190;27212 B11136.219;3\
    1042 B11136.177;31209 B11136.151;36869 B11136.191;36970 B11136.208;38037 B11136.179;38079 B111\
    36.155;35199 B11136.224;35369 B11136.158;35928 B11136.181;36062 B11136.159;39454 B11136.193;39\
    545 B11136.162;40024 B11136.183;40129 B11136.163;39464 B11136.194;39555 B11136.166;40035 B1113\
    6.185;40140 B11136.167;40640 B11136.195;40677 B11136.170;40740 B11136.187;40816 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1107) 2097152, degreeTerms% "09237 1;09240 \
    -1;22551 -1;23018 -1;26667 -1;27135 -1;26844 -1;27202 -1;31032 -1;31199 -1;28929 -1;30596 \
    -1;35656 -1;36925 -1;36869 -1;36970 -1;38037 -1;38079 -1;38509 -1;38560 -1;39285 -1;39376 \
    -1;39454 -1;39545 -1;40024 -1;40129 -1;40379 -1;40434 -1;40565 -1;40606 -1;40640 -1;40677 \
    -1;40740 -1;40816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09240 B11136.139;22551 B11136.197;23018 B11136.144;26667 B11136.174;27135 B11136.145;26844 B11\
    136.189;27202 B11136.218;31032 B11136.175;31199 B11136.147;28929 B11136.198;30596 B11136.152;3\
    5656 B11136.178;36925 B11136.153;36869 B11136.191;36970 B11136.208;38037 B11136.179;38079 B111\
    36.155;38509 B11136.199;38560 B11136.160;39285 B11136.182;39376 B11136.161;39454 B11136.193;39\
    545 B11136.162;40024 B11136.183;40129 B11136.163;40379 B11136.200;40434 B11136.168;40565 B1113\
    6.186;40606 B11136.169;40640 B11136.195;40677 B11136.170;40740 B11136.187;40816 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-5469) 33554432, degreeTerms% "09237 1;0923\
    9 -1;22566 -1;23037 -1;26676 -1;27145 -1;26863 -1;27212 -1;31042 -1;31209 -1;28929 -1;3059\
    6 -1;35656 -1;36925 -1;36869 -1;36970 -1;38037 -1;38079 -1;38515 -1;38569 -1;39295 -1;3938\
    6 -1;39464 -1;39555 -1;40035 -1;40140 -1;40379 -1;40434 -1;40565 -1;40606 -1;40640 -1;4067\
    7 -1;40740 -1;40816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09239 B11136.139;22566 B11136.209;23037 B11136.148;26676 B11136.176;27145 B11136.149;26863 B11\
    136.190;27212 B11136.219;31042 B11136.177;31209 B11136.151;28929 B11136.198;30596 B11136.152;3\
    5656 B11136.178;36925 B11136.153;36869 B11136.191;36970 B11136.208;38037 B11136.179;38079 B111\
    36.155;38515 B11136.202;38569 B11136.164;39295 B11136.184;39386 B11136.165;39464 B11136.194;39\
    555 B11136.166;40035 B11136.185;40140 B11136.167;40379 B11136.200;40434 B11136.168;40565 B1113\
    6.186;40606 B11136.169;40640 B11136.195;40677 B11136.170;40740 B11136.187;40816 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11248


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (889573) 67108864, degreeTerms% "09237 1;0923\
    8 -1;34731 -1;34815 -1;34973 -1;35318 -1;35199 -1;35369 -1;35928 -1;36062 -1;38509 -1;3856\
    0 -1;39285 -1;39376 -1;39454 -1;39545 -1;40024 -1;40129 -1;38515 -1;38569 -1;39295 -1;3938\
    6 -1;39464 -1;39555 -1;40035 -1;40140 -1;40379 -1;40434 -1;40565 -1;40606 -1;40640 -1;4067\
    7 -1;40740 -1;40816 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09238 B11136.139;34731 B11136.201;34815 B11136.156;34973 B11136.180;35318 B11136.157;35199 B11\
    136.224;35369 B11136.158;35928 B11136.181;36062 B11136.159;38509 B11136.199;38560 B11136.160;3\
    9285 B11136.182;39376 B11136.161;39454 B11136.193;39545 B11136.162;40024 B11136.183;40129 B111\
    36.163;38515 B11136.202;38569 B11136.164;39295 B11136.184;39386 B11136.165;39464 B11136.194;39\
    555 B11136.166;40035 B11136.185;40140 B11136.167;40379 B11136.200;40434 B11136.168;40565 B1113\
    6.186;40606 B11136.169;40640 B11136.195;40677 B11136.170;40740 B11136.187;40816 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-17881) 33554432, degreeTerms% "03564 1;0356\
    6 -1;09250 -1;11365 -1;11569 -1;11873 -1;13633 -1;14917 -1;15182 -1;15587 -1;13761 -1;1499\
    9 -1;15239 -1;15625 -1;15135 -1;15536 -1;15809 -1;15863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03566 B11136.107;09250 B11136.137;11365 B11136.126;13633 B11136.112;14917 B11136.113;13761 B11\
    136.205;14999 B11136.127;15135 B11136.114;15536 B11136.115;11569 B11136.138;11873 B11136.130;1\
    5182 B11136.203;15587 B11136.121;15239 B11136.206;15625 B11136.131;15809 B11136.222;15863 B111\
    36.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-693685) 67108864, degreeTerms% "03564 1;03578 -\
    1;08503 -1;11365 -1;11385 -1;11873 -1;11284 -1;14917 -1;14922 -1;15587 -1;11336 -1;14999 -1;15\
    011 -1;15625 -1;11849 -1;15536 -1;15541 -1;15863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03578 B11136.107;08503 B11136.124;11284 B11136.109;11336 B11136.125;11849 B11136.111;11365 B11\
    136.126;14917 B11136.113;14999 B11136.127;15536 B11136.115;11385 B11136.128;14922 B11136.117;1\
    5011 B11136.129;15541 B11136.119;11873 B11136.130;15587 B11136.121;15625 B11136.131;15863 B111\
    36.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (99105) 33554432, degreeTerms% "03564 1;03565 -1;\
    09335 -1;11569 -1;11385 -1;11873 -1;13670 -1;15182 -1;14922 -1;15587 -1;13816 -1;15239 -1;1501\
    1 -1;15625 -1;15146 -1;15809 -1;15541 -1;15863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03565 B11136.107;09335 B11136.207;11385 B11136.128;13670 B11136.116;14922 B11136.117;13816 B11\
    136.134;15011 B11136.129;15146 B11136.118;15541 B11136.119;11569 B11136.138;11873 B11136.130;1\
    5182 B11136.203;15587 B11136.121;15239 B11136.206;15625 B11136.131;15809 B11136.222;15863 B111\
    36.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (41141) 16777216, degreeTerms% "03564 1;03573 -1;\
    09187 -1;13633 -1;11284 -1;14917 -1;13670 -1;15182 -1;14922 -1;15587 -1;11490 -1;15135 -1;1184\
    9 -1;15536 -1;15146 -1;15809 -1;15541 -1;15863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03573 B11136.107;09187 B11136.108;11284 B11136.109;11490 B11136.110;11849 B11136.111;13633 B11\
    136.112;14917 B11136.113;15135 B11136.114;15536 B11136.115;13670 B11136.116;14922 B11136.117;1\
    5146 B11136.118;15541 B11136.119;15182 B11136.203;15587 B11136.121;15809 B11136.222;15863 B111\
    36.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-635) 67108864, degreeTerms% "03564 1;03569 -1;0\
    9314 -1;13761 -1;11336 -1;14999 -1;13816 -1;15239 -1;15011 -1;15625 -1;11490 -1;15135 -1;1184\
    9 -1;15536 -1;15146 -1;15809 -1;15541 -1;15863 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03569 B11136.107;09314 B11136.132;11336 B11136.125;11490 B11136.110;11849 B11136.111;13761 B11\
    136.205;14999 B11136.127;15135 B11136.114;15536 B11136.115;13816 B11136.134;15011 B11136.129;1\
    5146 B11136.118;15541 B11136.119;15239 B11136.206;15625 B11136.131;15809 B11136.222;15863 B111\
    36.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1085809) 67108864, degreeTerms% "09244 1;09\
    250 -1;17877 -1;19773 -1;19818 -1;21051 -1;23015 -1;27134 -1;27205 -1;31200 -1;23038 -1;27\
    146 -1;27217 -1;31211 -1;30590 -1;36922 -1;36971 -1;38080 -1;34816 -1;35320 -1;35373 -1;36\
    064 -1;38561 -1;39377 -1;39548 -1;40130 -1;38571 -1;39388 -1;39559 -1;40142 -1;40435 -1;40\
    607 -1;40680 -1;40817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09250 B11136.139;17877 B11136.140;19773 B11136.141;19818 B11136.142;21051 B11136.143;23015 B11\
    136.144;27134 B11136.145;27205 B11136.218;31200 B11136.147;23038 B11136.148;27146 B11136.149;2\
    7217 B11136.219;31211 B11136.151;30590 B11136.152;36922 B11136.153;36971 B11136.208;38080 B111\
    36.155;34816 B11136.156;35320 B11136.157;35373 B11136.158;36064 B11136.159;38561 B11136.160;39\
    377 B11136.161;39548 B11136.162;40130 B11136.163;38571 B11136.164;39388 B11136.165;39559 B1113\
    6.166;40142 B11136.167;40435 B11136.168;40607 B11136.169;40680 B11136.170;40817 B11136.171"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (540955) 67108864, degreeTerms% "09244 1;0924\
    9 -1;18902 -1;19773 -1;20965 -1;21051 -1;26666 -1;27134 -1;31033 -1;31200 -1;26677 -1;2714\
    6 -1;31045 -1;31211 -1;35644 -1;36922 -1;38038 -1;38080 -1;34985 -1;35320 -1;35930 -1;3606\
    4 -1;39286 -1;39377 -1;40025 -1;40130 -1;39297 -1;39388 -1;40037 -1;40142 -1;40566 -1;4060\
    7 -1;40741 -1;40817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09249 B11136.139;18902 B11136.172;19773 B11136.141;20965 B11136.173;21051 B11136.143;26666 B11\
    136.174;27134 B11136.145;31033 B11136.175;31200 B11136.147;26677 B11136.176;27146 B11136.149;3\
    1045 B11136.177;31211 B11136.151;35644 B11136.178;36922 B11136.153;38038 B11136.179;38080 B111\
    36.155;34985 B11136.180;35320 B11136.157;35930 B11136.181;36064 B11136.159;39286 B11136.182;39\
    377 B11136.161;40025 B11136.183;40130 B11136.163;39297 B11136.184;39388 B11136.165;40037 B1113\
    6.185;40142 B11136.167;40566 B11136.186;40607 B11136.169;40741 B11136.187;40817 B11136.171"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-188783) 67108864, degreeTerms% "09244 1;09248 -\
    1;19348 -1;19818 -1;20965 -1;21051 -1;26847 -1;27205 -1;31033 -1;31200 -1;26868 -1;27217 -1;31\
    045 -1;31211 -1;36871 -1;36971 -1;38038 -1;38080 -1;35212 -1;35373 -1;35930 -1;36064 -1;39457 \
    -1;39548 -1;40025 -1;40130 -1;39468 -1;39559 -1;40037 -1;40142 -1;40643 -1;40680 -1;40741 -1;4\
    0817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09248 B11136.139;19348 B11136.188;19818 B11136.142;20965 B11136.173;21051 B11136.143;26847 B11\
    136.189;27205 B11136.218;31033 B11136.175;31200 B11136.147;26868 B11136.190;27217 B11136.219;3\
    1045 B11136.177;31211 B11136.151;36871 B11136.191;36971 B11136.208;38038 B11136.179;38080 B111\
    36.155;35212 B11136.192;35373 B11136.158;35930 B11136.181;36064 B11136.159;39457 B11136.193;39\
    548 B11136.162;40025 B11136.183;40130 B11136.163;39468 B11136.194;39559 B11136.166;40037 B1113\
    6.185;40142 B11136.167;40643 B11136.195;40680 B11136.170;40741 B11136.187;40817 B11136.171"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-329331) 67108864, degreeTerms% "09244 1;09247 -\
    1;22548 -1;23015 -1;26666 -1;27134 -1;26847 -1;27205 -1;31033 -1;31200 -1;28920 -1;30590 -1;35\
    644 -1;36922 -1;36871 -1;36971 -1;38038 -1;38080 -1;38495 -1;38561 -1;39286 -1;39377 -1;39457 \
    -1;39548 -1;40025 -1;40130 -1;40380 -1;40435 -1;40566 -1;40607 -1;40643 -1;40680 -1;40741 -1;4\
    0817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09247 B11136.139;22548 B11136.225;23015 B11136.144;26666 B11136.174;27134 B11136.145;26847 B11\
    136.189;27205 B11136.218;31033 B11136.175;31200 B11136.147;28920 B11136.198;30590 B11136.152;3\
    5644 B11136.178;36922 B11136.153;36871 B11136.191;36971 B11136.208;38038 B11136.179;38080 B111\
    36.155;38495 B11136.211;38561 B11136.160;39286 B11136.182;39377 B11136.161;39457 B11136.193;39\
    548 B11136.162;40025 B11136.183;40130 B11136.163;40380 B11136.200;40435 B11136.168;40566 B1113\
    6.186;40607 B11136.169;40643 B11136.195;40680 B11136.170;40741 B11136.187;40817 B11136.171"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-470279) 67108864, degreeTerms% "09244 1;09\
    246 -1;22567 -1;23038 -1;26677 -1;27146 -1;26868 -1;27217 -1;31045 -1;31211 -1;28920 -1;30\
    590 -1;35644 -1;36922 -1;36871 -1;36971 -1;38038 -1;38080 -1;38516 -1;38571 -1;39297 -1;39\
    388 -1;39468 -1;39559 -1;40037 -1;40142 -1;40380 -1;40435 -1;40566 -1;40607 -1;40643 -1;40\
    680 -1;40741 -1;40817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09246 B11136.139;22567 B11136.209;23038 B11136.148;26677 B11136.176;27146 B11136.149;26868 B11\
    136.190;27217 B11136.219;31045 B11136.177;31211 B11136.151;28920 B11136.198;30590 B11136.152;3\
    5644 B11136.178;36922 B11136.153;36871 B11136.191;36971 B11136.208;38038 B11136.179;38080 B111\
    36.155;38516 B11136.202;38571 B11136.164;39297 B11136.184;39388 B11136.165;39468 B11136.194;39\
    559 B11136.166;40037 B11136.185;40142 B11136.167;40380 B11136.200;40435 B11136.168;40566 B1113\
    6.186;40607 B11136.169;40643 B11136.195;40680 B11136.170;40741 B11136.187;40817 B11136.171"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-611061) 67108864, degreeTerms% "09244 1;09\
    245 -1;34732 -1;34816 -1;34985 -1;35320 -1;35212 -1;35373 -1;35930 -1;36064 -1;38495 -1;38\
    561 -1;39286 -1;39377 -1;39457 -1;39548 -1;40025 -1;40130 -1;38516 -1;38571 -1;39297 -1;39\
    388 -1;39468 -1;39559 -1;40037 -1;40142 -1;40380 -1;40435 -1;40566 -1;40607 -1;40643 -1;40\
    680 -1;40741 -1;40817 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09245 B11136.139;34732 B11136.201;34816 B11136.156;34985 B11136.180;35320 B11136.157;35212 B11\
    136.192;35373 B11136.158;35930 B11136.181;36064 B11136.159;38495 B11136.211;38561 B11136.160;3\
    9286 B11136.182;39377 B11136.161;39457 B11136.193;39548 B11136.162;40025 B11136.183;40130 B111\
    36.163;38516 B11136.202;38571 B11136.164;39297 B11136.184;39388 B11136.165;39468 B11136.194;39\
    559 B11136.166;40037 B11136.185;40142 B11136.167;40380 B11136.200;40435 B11136.168;40566 B1113\
    6.186;40607 B11136.169;40643 B11136.195;40680 B11136.170;40741 B11136.187;40817 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3218321) 67108864, degreeTerms% "03585 1;0\
    3587 -1;09257 -1;11372 -1;11576 -1;11880 -1;13654 -1;14978 -1;15196 -1;15619 -1;13692 -1;1\
    4938 -1;15225 -1;15601 -1;15160 -1;15549 -1;15817 -1;15870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03587 B11136.107;09257 B11136.214;11372 B11136.126;13692 B11136.112;14938 B11136.113;13654 B11\
    136.133;14978 B11136.127;15160 B11136.114;15549 B11136.115;11576 B11136.215;11880 B11136.130;1\
    5225 B11136.203;15601 B11136.121;15196 B11136.206;15619 B11136.131;15817 B11136.222;15870 B111\
    36.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (309147) 67108864, degreeTerms% "03585 1;03599 -\
    1;08510 -1;11372 -1;11392 -1;11880 -1;11323 -1;14978 -1;14983 -1;15619 -1;11297 -1;14938 -1;14\
    950 -1;15601 -1;11855 -1;15549 -1;15554 -1;15870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03599 B11136.107;08510 B11136.124;11297 B11136.109;11323 B11136.125;11855 B11136.111;11372 B11\
    136.126;14938 B11136.113;14978 B11136.127;15549 B11136.115;11392 B11136.128;14950 B11136.117;1\
    4983 B11136.129;15554 B11136.119;11880 B11136.130;15601 B11136.121;15619 B11136.131;15870 B111\
    36.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1199751) 67108864, degreeTerms% "03585 1;0\
    3586 -1;09342 -1;11576 -1;11392 -1;11880 -1;13750 -1;15196 -1;14983 -1;15619 -1;13717 -1;1\
    5225 -1;14950 -1;15601 -1;15170 -1;15817 -1;15554 -1;15870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03586 B11136.107;09342 B11136.207;11392 B11136.128;13717 B11136.116;14950 B11136.117;13750 B11\
    136.134;14983 B11136.129;15170 B11136.118;15554 B11136.119;11576 B11136.215;11880 B11136.130;1\
    5225 B11136.203;15601 B11136.121;15196 B11136.206;15619 B11136.131;15817 B11136.222;15870 B111\
    36.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-6300283) 67108864, degreeTerms% "03585 1;0\
    3590 -1;09240 -1;13654 -1;11323 -1;14978 -1;13750 -1;15196 -1;14983 -1;15619 -1;11508 -1;1\
    5160 -1;11855 -1;15549 -1;15170 -1;15817 -1;15554 -1;15870 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03590 B11136.107;09240 B11136.132;11323 B11136.125;11508 B11136.110;11855 B11136.111;13654 B11\
    136.133;14978 B11136.127;15160 B11136.114;15549 B11136.115;13750 B11136.134;14983 B11136.129;1\
    5170 B11136.118;15554 B11136.119;15196 B11136.206;15619 B11136.131;15817 B11136.222;15870 B111\
    36.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11248
end
end
end
