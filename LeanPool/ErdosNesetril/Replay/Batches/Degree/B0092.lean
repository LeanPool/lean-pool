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
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P000
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R003
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008


public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeDirect
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Certificate.ReplayIndexedTargets

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0092 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05888


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05553 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (164465) 4194304, degreeTerms% "05553 1;0555\
    9 -1;16356 -1;17144 -1;17181 -1;18757 -1;18256 -1;19156 -1;22368 -1;23033 -1;18317 -1;2241\
    4 -1;19276 -1;23095 -1;25699 -1;26239 -1;26347 -1;27143 -1;24572 -1;24951 -1;24998 -1;2734\
    8 -1;27575 -1;27890 -1;28611 -1;29294 -1;27663 -1;28740 -1;27996 -1;29447 -1;29777 -1;2996\
    3 -1;30052 -1;30217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05559 P000.0025;16356 P000.0301;17144 P000.0302;17181 P000.0303;18757 P000.0304;18256 P000.030\
    5;19156 P000.0306;22368 P000.0307;23033 P000.0308;18317 P000.0309;22414 P000.0310;19276 P000.0\
    311;23095 P000.0312;25699 P001.0364;26239 P000.0314;26347 P000.0315;27143 P000.0316;24572 P000\
    .0317;24951 P000.0318;24998 P000.0319;27348 P001.0320;27575 P001.0321;27890 P001.0322;28611 P0\
    01.0323;29294 P001.0324;27663 P001.0325;28740 P001.0326;27996 P001.0327;29447 P001.0328;29777 \
    P001.0329;29963 P001.0330;30052 P001.0331;30217 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05553 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-310105) 8388608, degreeTerms% "05553 1;0555\
    8 -1;16919 -1;17144 -1;18644 -1;18757 -1;18995 -1;19156 -1;22926 -1;23033 -1;22244 -1;2241\
    4 -1;22975 -1;23095 -1;26118 -1;26239 -1;27065 -1;27143 -1;24874 -1;24951 -1;27310 -1;2734\
    8 -1;27789 -1;27890 -1;29216 -1;29294 -1;28674 -1;28740 -1;29369 -1;29447 -1;29917 -1;2996\
    3 -1;30126 -1;30217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05558 P000.0025;16919 P001.0365;17144 P000.0302;18644 P001.0334;18757 P000.0304;18995 P001.033\
    5;19156 P000.0306;22926 P001.0336;23033 P000.0308;22244 P001.0337;22414 P000.0310;22975 P001.0\
    338;23095 P000.0312;26118 P001.0339;26239 P000.0314;27065 P001.0340;27143 P000.0316;24874 P001\
    .0366;24951 P000.0318;27310 P001.0342;27348 P001.0320;27789 R003.1108;27890 P001.0322;29216 P0\
    01.0344;29294 P001.0324;28674 P001.0345;28740 P001.0326;29369 P001.0346;29447 P001.0328;29917 \
    P001.0347;29963 P001.0330;30126 P001.0348;30217 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05553 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1887207) 67108864, degreeTerms% "05553 1;05\
    557 -1;16949 -1;17181 -1;18644 -1;18757 -1;22192 -1;22368 -1;22926 -1;23033 -1;19116 -1;19\
    276 -1;22975 -1;23095 -1;26293 -1;26347 -1;27065 -1;27143 -1;24897 -1;24998 -1;27310 -1;27\
    348 -1;28545 -1;28611 -1;29216 -1;29294 -1;27945 -1;27996 -1;29369 -1;29447 -1;30009 -1;30\
    052 -1;30126 -1;30217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05557 P000.0025;16949 P001.0349;17181 P000.0303;18644 P001.0334;18757 P000.0304;22192 P001.035\
    0;22368 P000.0307;22926 P001.0336;23033 P000.0308;19116 P001.0351;19276 P000.0311;22975 P001.0\
    338;23095 P000.0312;26293 P001.0352;26347 P000.0315;27065 P001.0340;27143 P000.0316;24897 P001\
    .0353;24998 P000.0319;27310 P001.0342;27348 P001.0320;28545 P001.0354;28611 P001.0323;29216 P0\
    01.0344;29294 P001.0324;27945 P001.0355;27996 P001.0327;29369 P001.0346;29447 P001.0328;30009 \
    P001.0356;30052 P001.0331;30126 P001.0348;30217 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05553 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (2055425) 67108864, degreeTerms% "05553 1;05556 -\
    1;18022 -1;18256 -1;18995 -1;19156 -1;22192 -1;22368 -1;22926 -1;23033 -1;25643 -1;25699 -1;26\
    118 -1;26239 -1;26293 -1;26347 -1;27065 -1;27143 -1;27475 -1;27575 -1;27789 -1;27890 -1;28545 \
    -1;28611 -1;29216 -1;29294 -1;29711 -1;29777 -1;29917 -1;29963 -1;30009 -1;30052 -1;30126 -1;3\
    0217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05556 P000.0025;18022 P001.0357;18256 P000.0305;18995 P001.0335;19156 P000.0306;22192 P001.035\
    0;22368 P000.0307;22926 P001.0336;23033 P000.0308;25643 R003.1111;25699 P001.0364;26118 P001.0\
    339;26239 P000.0314;26293 P001.0352;26347 P000.0315;27065 P001.0340;27143 P000.0316;27475 P001\
    .0359;27575 P001.0321;27789 R003.1108;27890 P001.0322;28545 P001.0354;28611 P001.0323;29216 P0\
    01.0344;29294 P001.0324;29711 P001.0360;29777 P001.0329;29917 P001.0347;29963 P001.0330;30009 \
    P001.0356;30052 P001.0331;30126 P001.0348;30217 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05553 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-447259) 16777216, degreeTerms% "05553 1;05555 -\
    1;18099 -1;18317 -1;22244 -1;22414 -1;19116 -1;19276 -1;22975 -1;23095 -1;25643 -1;25699 -1;26\
    118 -1;26239 -1;26293 -1;26347 -1;27065 -1;27143 -1;27620 -1;27663 -1;28674 -1;28740 -1;27945 \
    -1;27996 -1;29369 -1;29447 -1;29711 -1;29777 -1;29917 -1;29963 -1;30009 -1;30052 -1;30126 -1;3\
    0217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05555 P000.0025;18099 P001.0361;18317 P000.0309;22244 P001.0337;22414 P000.0310;19116 P001.035\
    1;19276 P000.0311;22975 P001.0338;23095 P000.0312;25643 R003.1111;25699 P001.0364;26118 P001.0\
    339;26239 P000.0314;26293 P001.0352;26347 P000.0315;27065 P001.0340;27143 P000.0316;27620 P001\
    .0362;27663 P001.0325;28674 P001.0345;28740 P001.0326;27945 P001.0355;27996 P001.0327;29369 P0\
    01.0346;29447 P001.0328;29711 P001.0360;29777 P001.0329;29917 P001.0347;29963 P001.0330;30009 \
    P001.0356;30052 P001.0331;30126 P001.0348;30217 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05553 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-955071) 16777216, degreeTerms% "05553 1;05554 -\
    1;24489 -1;24572 -1;24874 -1;24951 -1;24897 -1;24998 -1;27310 -1;27348 -1;27475 -1;27575 -1;27\
    789 -1;27890 -1;28545 -1;28611 -1;29216 -1;29294 -1;27620 -1;27663 -1;28674 -1;28740 -1;27945 \
    -1;27996 -1;29369 -1;29447 -1;29711 -1;29777 -1;29917 -1;29963 -1;30009 -1;30052 -1;30126 -1;3\
    0217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05554 P000.0025;24489 P001.0363;24572 P000.0317;24874 P001.0366;24951 P000.0318;24897 P001.035\
    3;24998 P000.0319;27310 P001.0342;27348 P001.0320;27475 P001.0359;27575 P001.0321;27789 R003.1\
    108;27890 P001.0322;28545 P001.0354;28611 P001.0323;29216 P001.0344;29294 P001.0324;27620 P001\
    .0362;27663 P001.0325;28674 P001.0345;28740 P001.0326;27945 P001.0355;27996 P001.0327;29369 P0\
    01.0346;29447 P001.0328;29711 P001.0360;29777 P001.0329;29917 P001.0347;29963 P001.0330;30009 \
    P001.0356;30052 P001.0331;30126 P001.0348;30217 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02669 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1890203) 67108864, degreeTerms% "02669 1;02673 \
    -1;05566 -1;07664 -1;07800 -1;10550 -1;09658 -1;10549 -1;12900 -1;13740 -1;09938 -1;13114 -1;1\
    1182 -1;13945 -1;13495 -1;13943 -1;14843 -1;15086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02673 P000.0000;05566 P000.0029;07664 P000.0026;09658 P000.0036;10549 P000.0028;07800 P000.000\
    3;10550 P000.0004;12900 P000.0007;13740 P000.0008;09938 P000.0019;13114 P000.0020;13495 P000.0\
    037;13943 P000.0024;11182 P000.0011;13945 P000.0012;14843 P000.0015;15086 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02669 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-254851) 16777216, degreeTerms% "02669 1;02674 -\
    1;05565 -1;07664 -1;09656 -1;10550 -1;07798 -1;10549 -1;12899 -1;13740 -1;09935 -1;13114 -1;13\
    496 -1;13945 -1;11179 -1;13943 -1;14840 -1;15086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02674 P000.0000;05565 P000.0025;07664 P000.0026;07798 P000.0027;10549 P000.0028;09656 P000.000\
    2;10550 P000.0004;12899 P000.0006;13740 P000.0008;09935 P000.0018;13114 P000.0020;11179 P000.0\
    022;13943 P000.0024;13496 P000.0010;13945 P000.0012;14840 P000.0014;15086 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02669 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (300797) 33554432, degreeTerms% "02669 1;0267\
    1 -1;06247 -1;07800 -1;09656 -1;10550 -1;12558 -1;12900 -1;12899 -1;13740 -1;10305 -1;1118\
    2 -1;13496 -1;13945 -1;14682 -1;14843 -1;14840 -1;15086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02671 P000.0000;06247 P000.0001;09656 P000.0002;07800 P000.0003;10550 P000.0004;12558 P000.004\
    6;12899 P000.0006;12900 P000.0007;13740 P000.0008;10305 P000.0009;13496 P000.0010;11182 P000.0\
    011;13945 P000.0012;14682 P000.0038;14840 P000.0014;14843 P000.0015;15086 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02669 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-972357) 8388608, degreeTerms% "02669 1;0267\
    2 -1;06246 -1;09658 -1;07798 -1;10549 -1;12558 -1;12900 -1;12899 -1;13740 -1;10303 -1;1349\
    5 -1;11179 -1;13943 -1;14682 -1;14843 -1;14840 -1;15086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02672 P000.0000;06246 P000.0032;07798 P000.0027;09658 P000.0036;10549 P000.0028;12558 P000.004\
    6;12899 P000.0006;12900 P000.0007;13740 P000.0008;10303 P000.0021;11179 P000.0022;13495 P000.0\
    037;13943 P000.0024;14682 P000.0038;14840 P000.0014;14843 P000.0015;15086 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02669 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-5523527) 67108864, degreeTerms% "02669 1;0\
    2670 -1;08323 -1;09938 -1;09935 -1;13114 -1;10305 -1;11182 -1;13496 -1;13945 -1;10303 -1;1\
    3495 -1;11179 -1;13943 -1;14682 -1;14843 -1;14840 -1;15086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02670 P000.0000;08323 P000.0017;09935 P000.0018;09938 P000.0019;13114 P000.0020;10303 P000.002\
    1;11179 P000.0022;13495 P000.0037;13943 P000.0024;10305 P000.0009;13496 P000.0010;11182 P000.0\
    011;13945 P000.0012;14682 P000.0038;14840 P000.0014;14843 P000.0015;15086 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05560 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4257517) 67108864, degreeTerms% "05560 1;0\
    5566 -1;16357 -1;17145 -1;17182 -1;18758 -1;18259 -1;19158 -1;22369 -1;23035 -1;18320 -1;2\
    2415 -1;19277 -1;23096 -1;25703 -1;26241 -1;26351 -1;27148 -1;24580 -1;24954 -1;25005 -1;2\
    7350 -1;27577 -1;27893 -1;28615 -1;29299 -1;27666 -1;28744 -1;28000 -1;29452 -1;29781 -1;2\
    9967 -1;30055 -1;30218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05566 P000.0025;16357 P000.0301;17145 P000.0302;17182 P000.0303;18758 P000.0304;18259 P000.030\
    5;19158 P000.0306;22369 P000.0307;23035 P000.0308;18320 P000.0309;22415 P000.0310;19277 P000.0\
    311;23096 P000.0312;25703 P001.0364;26241 P000.0314;26351 P000.0315;27148 P000.0316;24580 P000\
    .0317;24954 P000.0318;25005 P000.0319;27350 P001.0320;27577 P001.0321;27893 P001.0322;28615 P0\
    01.0323;29299 P001.0324;27666 P001.0325;28744 P001.0326;28000 P001.0327;29452 P001.0328;29781 \
    P001.0329;29967 P001.0330;30055 P001.0331;30218 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05560 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-206643) 67108864, degreeTerms% "05560 1;05\
    565 -1;16920 -1;17145 -1;18645 -1;18758 -1;18996 -1;19158 -1;22927 -1;23035 -1;22245 -1;22\
    415 -1;22976 -1;23096 -1;26120 -1;26241 -1;27070 -1;27148 -1;24877 -1;24954 -1;27313 -1;27\
    350 -1;27792 -1;27893 -1;29221 -1;29299 -1;28678 -1;28744 -1;29374 -1;29452 -1;29921 -1;29\
    967 -1;30127 -1;30218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05565 P000.0025;16920 P001.0365;17145 P000.0302;18645 P001.0334;18758 P000.0304;18996 P001.033\
    5;19158 P000.0306;22927 P001.0336;23035 P000.0308;22245 P001.0337;22415 P000.0310;22976 P001.0\
    338;23096 P000.0312;26120 P001.0339;26241 P000.0314;27070 P001.0340;27148 P000.0316;24877 R003\
    .1113;24954 P000.0318;27313 R003.1114;27350 P001.0320;27792 R003.1108;27893 P001.0322;29221 P0\
    01.0344;29299 P001.0324;28678 P001.0345;28744 P001.0326;29374 P001.0346;29452 P001.0328;29921 \
    P001.0347;29967 P001.0330;30127 P001.0348;30218 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05560 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-976759) 33554432, degreeTerms% "05560 1;05\
    564 -1;16950 -1;17182 -1;18645 -1;18758 -1;22193 -1;22369 -1;22927 -1;23035 -1;19117 -1;19\
    277 -1;22976 -1;23096 -1;26295 -1;26351 -1;27070 -1;27148 -1;24911 -1;25005 -1;27313 -1;27\
    350 -1;28549 -1;28615 -1;29221 -1;29299 -1;27949 -1;28000 -1;29374 -1;29452 -1;30012 -1;30\
    055 -1;30127 -1;30218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05564 P000.0025;16950 P001.0349;17182 P000.0303;18645 P001.0334;18758 P000.0304;22193 P001.035\
    0;22369 P000.0307;22927 P001.0336;23035 P000.0308;19117 P001.0351;19277 P000.0311;22976 P001.0\
    338;23096 P000.0312;26295 P001.0352;26351 P000.0315;27070 P001.0340;27148 P000.0316;24911 P001\
    .0353;25005 P000.0319;27313 R003.1114;27350 P001.0320;28549 P001.0354;28615 P001.0323;29221 P0\
    01.0344;29299 P001.0324;27949 R003.1110;28000 P001.0327;29374 P001.0346;29452 P001.0328;30012 \
    P001.0356;30055 P001.0331;30127 P001.0348;30218 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05560 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-6919661) 67108864, degreeTerms% "05560 1;0\
    5563 -1;18025 -1;18259 -1;18996 -1;19158 -1;22193 -1;22369 -1;22927 -1;23035 -1;25646 -1;2\
    5703 -1;26120 -1;26241 -1;26295 -1;26351 -1;27070 -1;27148 -1;27477 -1;27577 -1;27792 -1;2\
    7893 -1;28549 -1;28615 -1;29221 -1;29299 -1;29715 -1;29781 -1;29921 -1;29967 -1;30012 -1;3\
    0055 -1;30127 -1;30218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05563 P000.0025;18025 P001.0357;18259 P000.0305;18996 P001.0335;19158 P000.0306;22193 P001.035\
    0;22369 P000.0307;22927 P001.0336;23035 P000.0308;25646 R003.1111;25703 P001.0364;26120 P001.0\
    339;26241 P000.0314;26295 P001.0352;26351 P000.0315;27070 P001.0340;27148 P000.0316;27477 P001\
    .0359;27577 P001.0321;27792 R003.1108;27893 P001.0322;28549 P001.0354;28615 P001.0323;29221 P0\
    01.0344;29299 P001.0324;29715 P001.0360;29781 P001.0329;29921 P001.0347;29967 P001.0330;30012 \
    P001.0356;30055 P001.0331;30127 P001.0348;30218 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05560 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1152773) 67108864, degreeTerms% "05560 1;0\
    5562 -1;18102 -1;18320 -1;22245 -1;22415 -1;19117 -1;19277 -1;22976 -1;23096 -1;25646 -1;2\
    5703 -1;26120 -1;26241 -1;26295 -1;26351 -1;27070 -1;27148 -1;27623 -1;27666 -1;28678 -1;2\
    8744 -1;27949 -1;28000 -1;29374 -1;29452 -1;29715 -1;29781 -1;29921 -1;29967 -1;30012 -1;3\
    0055 -1;30127 -1;30218 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05562 P000.0025;18102 P001.0361;18320 P000.0309;22245 P001.0337;22415 P000.0310;19117 P001.035\
    1;19277 P000.0311;22976 P001.0338;23096 P000.0312;25646 R003.1111;25703 P001.0364;26120 P001.0\
    339;26241 P000.0314;26295 P001.0352;26351 P000.0315;27070 P001.0340;27148 P000.0316;27623 R003\
    .1112;27666 P001.0325;28678 P001.0345;28744 P001.0326;27949 R003.1110;28000 P001.0327;29374 P0\
    01.0346;29452 P001.0328;29715 P001.0360;29781 P001.0329;29921 P001.0347;29967 P001.0330;30012 \
    P001.0356;30055 P001.0331;30127 P001.0348;30218 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05904


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05560 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (7151) 524288, degreeTerms% "05560 1;05561 -1;244\
    97 -1;24580 -1;24877 -1;24954 -1;24911 -1;25005 -1;27313 -1;27350 -1;27477 -1;27577 -1;27792 -\
    1;27893 -1;28549 -1;28615 -1;29221 -1;29299 -1;27623 -1;27666 -1;28678 -1;28744 -1;27949 -1;28\
    000 -1;29374 -1;29452 -1;29715 -1;29781 -1;29921 -1;29967 -1;30012 -1;30055 -1;30127 -1;30218 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05561 P000.0025;24497 P001.0363;24580 P000.0317;24877 R003.1113;24954 P000.0318;24911 P001.035\
    3;25005 P000.0319;27313 R003.1114;27350 P001.0320;27477 P001.0359;27577 P001.0321;27792 R003.1\
    108;27893 P001.0322;28549 P001.0354;28615 P001.0323;29221 P001.0344;29299 P001.0324;27623 R003\
    .1112;27666 P001.0325;28678 P001.0345;28744 P001.0326;27949 R003.1110;28000 P001.0327;29374 P0\
    01.0346;29452 P001.0328;29715 P001.0360;29781 P001.0329;29921 P001.0347;29967 P001.0330;30012 \
    P001.0356;30055 P001.0331;30127 P001.0348;30218 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02690 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (225569) 8388608, degreeTerms% "02690 1;02695 -1;\
    05573 -1;07671 -1;07821 -1;10564 -1;09665 -1;10591 -1;12907 -1;13747 -1;09924 -1;13079 -1;1119\
    5 -1;13964 -1;13488 -1;13911 -1;14857 -1;15093 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02695 P000.0000;05573 P000.0025;07671 P000.0026;07821 P000.0027;10564 P000.0028;09665 P000.000\
    2;10591 P000.0004;12907 P000.0006;13747 P000.0008;09924 P000.0018;13079 P000.0039;11195 P000.0\
    022;13964 P000.0024;13488 P000.0010;13911 P000.0012;14857 P000.0014;15093 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02690 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1776431) 33554432, degreeTerms% "02690 1;02694 -\
    1;05600 -1;07671 -1;09696 -1;10564 -1;07765 -1;10591 -1;12939 -1;13747 -1;09844 -1;13079 -1;13\
    591 -1;13964 -1;11098 -1;13911 -1;14808 -1;15093 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02694 P000.0000;05600 P000.0029;07671 P000.0026;09696 P000.0036;10564 P000.0028;07765 P000.000\
    3;10591 P000.0004;12939 P000.0007;13747 P000.0008;09844 P000.0019;13079 P000.0039;13591 P000.0\
    023;13964 P000.0024;11098 P000.0011;13911 P000.0012;14808 P000.0015;15093 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02690 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1853153) 67108864, degreeTerms% "02690 1;02693 \
    -1;06394 -1;07821 -1;09696 -1;10564 -1;12565 -1;12907 -1;12939 -1;13747 -1;10396 -1;11195 -1;1\
    3591 -1;13964 -1;14672 -1;14857 -1;14808 -1;15093 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02693 P000.0000;06394 P000.0032;07821 P000.0027;09696 P000.0036;10564 P000.0028;12565 P000.000\
    5;12907 P000.0006;12939 P000.0007;13747 P000.0008;10396 P000.0040;11195 P000.0022;13591 P000.0\
    023;13964 P000.0024;14672 P000.0041;14857 P000.0014;14808 P000.0015;15093 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02690 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2626471) 67108864, degreeTerms% "02690 1;02692 \
    -1;06239 -1;09665 -1;07765 -1;10591 -1;12565 -1;12907 -1;12939 -1;13747 -1;10290 -1;13488 -1;1\
    1098 -1;13911 -1;14672 -1;14857 -1;14808 -1;15093 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02692 P000.0000;06239 P000.0001;09665 P000.0002;07765 P000.0003;10591 P000.0004;12565 P000.000\
    5;12907 P000.0006;12939 P000.0007;13747 P000.0008;10290 P000.0009;13488 P000.0010;11098 P000.0\
    011;13911 P000.0012;14672 P000.0041;14857 P000.0014;14808 P000.0015;15093 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02690 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-193585) 8388608, degreeTerms% "02690 1;0269\
    1 -1;08263 -1;09924 -1;09844 -1;13079 -1;10396 -1;11195 -1;13591 -1;13964 -1;10290 -1;1348\
    8 -1;11098 -1;13911 -1;14672 -1;14857 -1;14808 -1;15093 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02691 P000.0000;08263 P000.0042;09924 P000.0018;09844 P000.0019;13079 P000.0039;10396 P000.004\
    0;11195 P000.0022;13591 P000.0023;13964 P000.0024;10290 P000.0009;13488 P000.0010;11098 P000.0\
    011;13911 P000.0012;14672 P000.0041;14857 P000.0014;14808 P000.0015;15093 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05567 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-237037) 4194304, degreeTerms% "05567 1;0557\
    3 -1;16358 -1;17146 -1;17185 -1;18760 -1;18260 -1;19159 -1;22370 -1;23036 -1;18318 -1;2241\
    7 -1;19279 -1;23099 -1;25702 -1;26242 -1;26353 -1;27149 -1;24581 -1;24955 -1;25007 -1;2735\
    1 -1;27578 -1;27894 -1;28616 -1;29300 -1;27668 -1;28746 -1;28002 -1;29454 -1;29782 -1;2996\
    8 -1;30057 -1;30219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05573 P000.0025;16358 P000.0301;17146 P000.0302;17185 P000.0303;18760 P000.0304;18260 P000.030\
    5;19159 P000.0306;22370 P000.0307;23036 P000.0308;18318 P000.0309;22417 P000.0310;19279 P000.0\
    311;23099 P000.0312;25702 P001.0364;26242 P000.0314;26353 P000.0315;27149 P000.0316;24581 P000\
    .0317;24955 P000.0318;25007 P000.0319;27351 P001.0320;27578 P001.0321;27894 P001.0322;28616 P0\
    01.0323;29300 P001.0324;27668 P001.0325;28746 P001.0326;28002 P001.0327;29454 P001.0328;29782 \
    P001.0329;29968 P001.0330;30057 P001.0331;30219 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05567 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (165229) 67108864, degreeTerms% "05567 1;0557\
    2 -1;16921 -1;17146 -1;18647 -1;18760 -1;18997 -1;19159 -1;22928 -1;23036 -1;22247 -1;2241\
    7 -1;22980 -1;23099 -1;26121 -1;26242 -1;27071 -1;27149 -1;24878 -1;24955 -1;27314 -1;2735\
    1 -1;27793 -1;27894 -1;29222 -1;29300 -1;28680 -1;28746 -1;29376 -1;29454 -1;29922 -1;2996\
    8 -1;30128 -1;30219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05572 P000.0025;16921 P001.0365;17146 P000.0302;18647 P001.0334;18760 P000.0304;18997 P001.033\
    5;19159 P000.0306;22928 P001.0336;23036 P000.0308;22247 P001.0337;22417 P000.0310;22980 P001.0\
    338;23099 P000.0312;26121 P001.0339;26242 P000.0314;27071 P001.0340;27149 P000.0316;24878 R003\
    .1113;24955 P000.0318;27314 R003.1114;27351 P001.0320;27793 R003.1108;27894 P001.0322;29222 P0\
    01.0344;29300 P001.0324;28680 P001.0345;28746 P001.0326;29376 P001.0346;29454 P001.0328;29922 \
    P001.0347;29968 P001.0330;30128 P001.0348;30219 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05567 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (852509) 67108864, degreeTerms% "05567 1;0557\
    1 -1;16953 -1;17185 -1;18647 -1;18760 -1;22194 -1;22370 -1;22928 -1;23036 -1;19120 -1;1927\
    9 -1;22980 -1;23099 -1;26297 -1;26353 -1;27071 -1;27149 -1;24914 -1;25007 -1;27314 -1;2735\
    1 -1;28550 -1;28616 -1;29222 -1;29300 -1;27951 -1;28002 -1;29376 -1;29454 -1;30014 -1;3005\
    7 -1;30128 -1;30219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05571 P000.0025;16953 P001.0349;17185 P000.0303;18647 P001.0334;18760 P000.0304;22194 P001.035\
    0;22370 P000.0307;22928 P001.0336;23036 P000.0308;19120 P001.0351;19279 P000.0311;22980 P001.0\
    338;23099 P000.0312;26297 P001.0352;26353 P000.0315;27071 P001.0340;27149 P000.0316;24914 P001\
    .0353;25007 P000.0319;27314 R003.1114;27351 P001.0320;28550 P001.0354;28616 P001.0323;29222 P0\
    01.0344;29300 P001.0324;27951 R003.1110;28002 P001.0327;29376 P001.0346;29454 P001.0328;30014 \
    P001.0356;30057 P001.0331;30128 P001.0348;30219 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05567 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-821163) 33554432, degreeTerms% "05567 1;05570 -\
    1;18026 -1;18260 -1;18997 -1;19159 -1;22194 -1;22370 -1;22928 -1;23036 -1;25645 -1;25702 -1;26\
    121 -1;26242 -1;26297 -1;26353 -1;27071 -1;27149 -1;27478 -1;27578 -1;27793 -1;27894 -1;28550 \
    -1;28616 -1;29222 -1;29300 -1;29716 -1;29782 -1;29922 -1;29968 -1;30014 -1;30057 -1;30128 -1;3\
    0219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05570 P000.0025;18026 P001.0357;18260 P000.0305;18997 P001.0335;19159 P000.0306;22194 P001.035\
    0;22370 P000.0307;22928 P001.0336;23036 P000.0308;25645 R003.1111;25702 P001.0364;26121 P001.0\
    339;26242 P000.0314;26297 P001.0352;26353 P000.0315;27071 P001.0340;27149 P000.0316;27478 P001\
    .0359;27578 P001.0321;27793 R003.1108;27894 P001.0322;28550 P001.0354;28616 P001.0323;29222 P0\
    01.0344;29300 P001.0324;29716 P001.0360;29782 P001.0329;29922 P001.0347;29968 P001.0330;30014 \
    P001.0356;30057 P001.0331;30128 P001.0348;30219 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05567 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1844715) 67108864, degreeTerms% "05567 1;0\
    5569 -1;18100 -1;18318 -1;22247 -1;22417 -1;19120 -1;19279 -1;22980 -1;23099 -1;25645 -1;2\
    5702 -1;26121 -1;26242 -1;26297 -1;26353 -1;27071 -1;27149 -1;27625 -1;27668 -1;28680 -1;2\
    8746 -1;27951 -1;28002 -1;29376 -1;29454 -1;29716 -1;29782 -1;29922 -1;29968 -1;30014 -1;3\
    0057 -1;30128 -1;30219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05569 P000.0025;18100 P001.0361;18318 P000.0309;22247 P001.0337;22417 P000.0310;19120 P001.035\
    1;19279 P000.0311;22980 P001.0338;23099 P000.0312;25645 R003.1111;25702 P001.0364;26121 P001.0\
    339;26242 P000.0314;26297 P001.0352;26353 P000.0315;27071 P001.0340;27149 P000.0316;27625 R003\
    .1112;27668 P001.0325;28680 P001.0345;28746 P001.0326;27951 R003.1110;28002 P001.0327;29376 P0\
    01.0346;29454 P001.0328;29716 P001.0360;29782 P001.0329;29922 P001.0347;29968 P001.0330;30014 \
    P001.0356;30057 P001.0331;30128 P001.0348;30219 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05567 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3477189) 33554432, degreeTerms% "05567 1;0\
    5568 -1;24498 -1;24581 -1;24878 -1;24955 -1;24914 -1;25007 -1;27314 -1;27351 -1;27478 -1;2\
    7578 -1;27793 -1;27894 -1;28550 -1;28616 -1;29222 -1;29300 -1;27625 -1;27668 -1;28680 -1;2\
    8746 -1;27951 -1;28002 -1;29376 -1;29454 -1;29716 -1;29782 -1;29922 -1;29968 -1;30014 -1;3\
    0057 -1;30128 -1;30219 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05568 P000.0025;24498 P001.0363;24581 P000.0317;24878 R003.1113;24955 P000.0318;24914 P001.035\
    3;25007 P000.0319;27314 R003.1114;27351 P001.0320;27478 P001.0359;27578 P001.0321;27793 R003.1\
    108;27894 P001.0322;28550 P001.0354;28616 P001.0323;29222 P001.0344;29300 P001.0324;27625 R003\
    .1112;27668 P001.0325;28680 P001.0345;28746 P001.0326;27951 R003.1110;28002 P001.0327;29376 P0\
    01.0346;29454 P001.0328;29716 P001.0360;29782 P001.0329;29922 P001.0347;29968 P001.0330;30014 \
    P001.0356;30057 P001.0331;30128 P001.0348;30219 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02711 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1900035) 67108864, degreeTerms% "02711 1;0\
    2716 -1;05580 -1;07677 -1;07807 -1;10578 -1;09644 -1;10654 -1;12914 -1;13768 -1;09945 -1;1\
    3120 -1;11188 -1;13951 -1;13476 -1;13982 -1;14850 -1;15100 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02716 P000.0000;05580 P000.0025;07677 P000.0026;07807 P000.0027;10578 P000.0028;09644 P000.000\
    2;10654 P000.0004;12914 P000.0006;13768 P000.0008;09945 P000.0018;13120 P000.0020;11188 P000.0\
    022;13951 P000.0024;13476 P000.0010;13982 P000.0012;14850 P000.0014;15100 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02711 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3834795) 67108864, degreeTerms% "02711 1;0\
    2715 -1;05663 -1;07677 -1;09723 -1;10578 -1;07832 -1;10654 -1;12977 -1;13768 -1;10040 -1;1\
    3120 -1;13577 -1;13951 -1;11212 -1;13982 -1;14865 -1;15100 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02715 P000.0000;05663 P000.0029;07677 P000.0026;09723 P000.0036;10578 P000.0028;07832 P000.000\
    3;10654 P000.0004;12977 P000.0007;13768 P000.0008;10040 P000.0019;13120 P000.0020;13577 P000.0\
    037;13951 P000.0024;11212 P000.0011;13982 P000.0012;14865 P000.0015;15100 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02711 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1936489) 67108864, degreeTerms% "02711 1;0\
    2714 -1;06289 -1;07807 -1;09723 -1;10578 -1;12524 -1;12914 -1;12977 -1;13768 -1;10351 -1;1\
    1188 -1;13577 -1;13951 -1;14660 -1;14850 -1;14865 -1;15100 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02714 P000.0000;06289 P000.0032;07807 P000.0027;09723 P000.0036;10578 P000.0028;12524 P000.004\
    3;12914 P000.0006;12977 P000.0007;13768 P000.0008;10351 P000.0040;11188 P000.0022;13577 P000.0\
    037;13951 P000.0024;14660 P000.0013;14850 P000.0014;14865 P000.0015;15100 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02711 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-5418309) 67108864, degreeTerms% "02711 1;0\
    2713 -1;06218 -1;09644 -1;07832 -1;10654 -1;12524 -1;12914 -1;12977 -1;13768 -1;10284 -1;1\
    3476 -1;11212 -1;13982 -1;14660 -1;14850 -1;14865 -1;15100 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02713 P000.0000;06218 P000.0001;09644 P000.0002;07832 P000.0003;10654 P000.0004;12524 P000.004\
    3;12914 P000.0006;12977 P000.0007;13768 P000.0008;10284 P000.0034;13476 P000.0010;11212 P000.0\
    011;13982 P000.0012;14660 P000.0013;14850 P000.0014;14865 P000.0015;15100 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05920


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02711 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2045855) 33554432, degreeTerms% "02711 1;02712 \
    -1;08330 -1;09945 -1;10040 -1;13120 -1;10351 -1;11188 -1;13577 -1;13951 -1;10284 -1;13476 -1;1\
    1212 -1;13982 -1;14660 -1;14850 -1;14865 -1;15100 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02712 P000.0000;08330 P000.0017;09945 P000.0018;10040 P000.0019;13120 P000.0020;10351 P000.004\
    0;11188 P000.0022;13577 P000.0037;13951 P000.0024;10284 P000.0034;13476 P000.0010;11212 P000.0\
    011;13982 P000.0012;14660 P000.0013;14850 P000.0014;14865 P000.0015;15100 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05574 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-119795) 33554432, degreeTerms% "05574 1;05580 -\
    1;16359 -1;17147 -1;17183 -1;18762 -1;18257 -1;19161 -1;22371 -1;23039 -1;18321 -1;22416 -1;19\
    278 -1;23097 -1;25701 -1;26245 -1;26352 -1;27150 -1;24582 -1;24957 -1;25006 -1;27352 -1;27581 \
    -1;27897 -1;28617 -1;29301 -1;27667 -1;28745 -1;28001 -1;29453 -1;29783 -1;29969 -1;30056 -1;3\
    0220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05580 P000.0025;16359 P000.0301;17147 P000.0302;17183 P000.0303;18762 P000.0304;18257 P000.030\
    5;19161 P000.0306;22371 P000.0307;23039 P000.0308;18321 P000.0309;22416 P000.0310;19278 P000.0\
    311;23097 P000.0312;25701 P001.0364;26245 P000.0314;26352 P000.0315;27150 P000.0316;24582 P000\
    .0317;24957 P000.0318;25006 P000.0319;27352 P001.0320;27581 P001.0321;27897 P001.0322;28617 P0\
    01.0323;29301 P001.0324;27667 P001.0325;28745 P001.0326;28001 P001.0327;29453 P001.0328;29783 \
    P001.0329;29969 P001.0330;30056 P001.0331;30220 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05574 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1680799) 67108864, degreeTerms% "05574 1;05579 -\
    1;16923 -1;17147 -1;18649 -1;18762 -1;18998 -1;19161 -1;22930 -1;23039 -1;22246 -1;22416 -1;22\
    978 -1;23097 -1;26124 -1;26245 -1;27072 -1;27150 -1;24880 -1;24957 -1;27317 -1;27352 -1;27796 \
    -1;27897 -1;29223 -1;29301 -1;28679 -1;28745 -1;29375 -1;29453 -1;29923 -1;29969 -1;30129 -1;3\
    0220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05579 P000.0025;16923 P001.0365;17147 P000.0302;18649 P001.0334;18762 P000.0304;18998 P001.033\
    5;19161 P000.0306;22930 P001.0336;23039 P000.0308;22246 P001.0337;22416 P000.0310;22978 P001.0\
    338;23097 P000.0312;26124 P001.0339;26245 P000.0314;27072 P001.0340;27150 P000.0316;24880 R003\
    .1113;24957 P000.0318;27317 R003.1114;27352 P001.0320;27796 R003.1108;27897 P001.0322;29223 P0\
    01.0344;29301 P001.0324;28679 P001.0345;28745 P001.0326;29375 P001.0346;29453 P001.0328;29923 \
    P001.0347;29969 P001.0330;30129 P001.0348;30220 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05574 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (3824333) 67108864, degreeTerms% "05574 1;05578 -\
    1;16951 -1;17183 -1;18649 -1;18762 -1;22195 -1;22371 -1;22930 -1;23039 -1;19119 -1;19278 -1;22\
    978 -1;23097 -1;26296 -1;26352 -1;27072 -1;27150 -1;24913 -1;25006 -1;27317 -1;27352 -1;28551 \
    -1;28617 -1;29223 -1;29301 -1;27950 -1;28001 -1;29375 -1;29453 -1;30013 -1;30056 -1;30129 -1;3\
    0220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05578 P000.0025;16951 P001.0349;17183 P000.0303;18649 P001.0334;18762 P000.0304;22195 P001.035\
    0;22371 P000.0307;22930 P001.0336;23039 P000.0308;19119 P001.0351;19278 P000.0311;22978 P001.0\
    338;23097 P000.0312;26296 P001.0352;26352 P000.0315;27072 P001.0340;27150 P000.0316;24913 P001\
    .0353;25006 P000.0319;27317 R003.1114;27352 P001.0320;28551 P001.0354;28617 P001.0323;29223 P0\
    01.0344;29301 P001.0324;27950 R003.1110;28001 P001.0327;29375 P001.0346;29453 P001.0328;30013 \
    P001.0356;30056 P001.0331;30129 P001.0348;30220 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05574 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2485111) 67108864, degreeTerms% "05574 1;05\
    577 -1;18023 -1;18257 -1;18998 -1;19161 -1;22195 -1;22371 -1;22930 -1;23039 -1;25644 -1;25\
    701 -1;26124 -1;26245 -1;26296 -1;26352 -1;27072 -1;27150 -1;27481 -1;27581 -1;27796 -1;27\
    897 -1;28551 -1;28617 -1;29223 -1;29301 -1;29717 -1;29783 -1;29923 -1;29969 -1;30013 -1;30\
    056 -1;30129 -1;30220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05577 P000.0025;18023 P001.0357;18257 P000.0305;18998 P001.0335;19161 P000.0306;22195 P001.035\
    0;22371 P000.0307;22930 P001.0336;23039 P000.0308;25644 P001.0358;25701 P001.0364;26124 P001.0\
    339;26245 P000.0314;26296 P001.0352;26352 P000.0315;27072 P001.0340;27150 P000.0316;27481 P001\
    .0359;27581 P001.0321;27796 R003.1108;27897 P001.0322;28551 P001.0354;28617 P001.0323;29223 P0\
    01.0344;29301 P001.0324;29717 P001.0360;29783 P001.0329;29923 P001.0347;29969 P001.0330;30013 \
    P001.0356;30056 P001.0331;30129 P001.0348;30220 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05574 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-410807) 33554432, degreeTerms% "05574 1;05576 -\
    1;18103 -1;18321 -1;22246 -1;22416 -1;19119 -1;19278 -1;22978 -1;23097 -1;25644 -1;25701 -1;26\
    124 -1;26245 -1;26296 -1;26352 -1;27072 -1;27150 -1;27624 -1;27667 -1;28679 -1;28745 -1;27950 \
    -1;28001 -1;29375 -1;29453 -1;29717 -1;29783 -1;29923 -1;29969 -1;30013 -1;30056 -1;30129 -1;3\
    0220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05576 P000.0025;18103 P001.0361;18321 P000.0309;22246 P001.0337;22416 P000.0310;19119 P001.035\
    1;19278 P000.0311;22978 P001.0338;23097 P000.0312;25644 P001.0358;25701 P001.0364;26124 P001.0\
    339;26245 P000.0314;26296 P001.0352;26352 P000.0315;27072 P001.0340;27150 P000.0316;27624 R003\
    .1112;27667 P001.0325;28679 P001.0345;28745 P001.0326;27950 R003.1110;28001 P001.0327;29375 P0\
    01.0346;29453 P001.0328;29717 P001.0360;29783 P001.0329;29923 P001.0347;29969 P001.0330;30013 \
    P001.0356;30056 P001.0331;30129 P001.0348;30220 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05574 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1720629) 33554432, degreeTerms% "05574 1;05\
    575 -1;24499 -1;24582 -1;24880 -1;24957 -1;24913 -1;25006 -1;27317 -1;27352 -1;27481 -1;27\
    581 -1;27796 -1;27897 -1;28551 -1;28617 -1;29223 -1;29301 -1;27624 -1;27667 -1;28679 -1;28\
    745 -1;27950 -1;28001 -1;29375 -1;29453 -1;29717 -1;29783 -1;29923 -1;29969 -1;30013 -1;30\
    056 -1;30129 -1;30220 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05575 P000.0025;24499 P001.0363;24582 P000.0317;24880 R003.1113;24957 P000.0318;24913 P001.035\
    3;25006 P000.0319;27317 R003.1114;27352 P001.0320;27481 P001.0359;27581 P001.0321;27796 R003.1\
    108;27897 P001.0322;28551 P001.0354;28617 P001.0323;29223 P001.0344;29301 P001.0324;27624 R003\
    .1112;27667 P001.0325;28679 P001.0345;28745 P001.0326;27950 R003.1110;28001 P001.0327;29375 P0\
    01.0346;29453 P001.0328;29717 P001.0360;29783 P001.0329;29923 P001.0347;29969 P001.0330;30013 \
    P001.0356;30056 P001.0331;30129 P001.0348;30220 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02732 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (370909) 33554432, degreeTerms% "02732 1;0273\
    7 -1;05587 -1;07684 -1;07754 -1;10585 -1;09672 -1;10689 -1;12934 -1;13775 -1;09805 -1;1306\
    1 -1;11081 -1;13900 -1;13603 -1;14042 -1;14786 -1;15107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02737 P000.0000;05587 P000.0025;07684 P000.0026;07754 P000.0027;10585 P000.0028;09672 P000.000\
    2;10689 P000.0004;12934 P000.0006;13775 P000.0008;09805 P000.0018;13061 P000.0020;11081 P000.0\
    022;13900 P000.0024;13603 P000.0010;14042 P000.0012;14786 P000.0014;15107 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02732 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1057641) 67108864, degreeTerms% "02732 1;02736 -\
    1;05670 -1;07684 -1;09737 -1;10585 -1;07864 -1;10689 -1;12989 -1;13775 -1;09984 -1;13061 -1;13\
    525 -1;13900 -1;11246 -1;14042 -1;14873 -1;15107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02736 P000.0000;05670 P000.0029;07684 P000.0026;09737 P000.0030;10585 P000.0028;07864 P000.000\
    3;10689 P000.0004;12989 P000.0007;13775 P000.0008;09984 P000.0019;13061 P000.0020;13525 P000.0\
    023;13900 P000.0024;11246 P000.0011;14042 P000.0012;14873 P000.0031;15107 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02732 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2073067) 67108864, degreeTerms% "02732 1;02735 \
    -1;06366 -1;07754 -1;09737 -1;10585 -1;12572 -1;12934 -1;12989 -1;13775 -1;10357 -1;11081 -1;1\
    3525 -1;13900 -1;14652 -1;14786 -1;14873 -1;15107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02735 P000.0000;06366 P000.0032;07754 P000.0027;09737 P000.0030;10585 P000.0028;12572 P000.000\
    5;12934 P000.0006;12989 P000.0007;13775 P000.0008;10357 P000.0040;11081 P000.0022;13525 P000.0\
    023;13900 P000.0024;14652 P000.0044;14786 P000.0014;14873 P000.0031;15107 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02732 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1764935) 67108864, degreeTerms% "02732 1;02734 \
    -1;06400 -1;09672 -1;07864 -1;10689 -1;12572 -1;12934 -1;12989 -1;13775 -1;10376 -1;13603 -1;1\
    1246 -1;14042 -1;14652 -1;14786 -1;14873 -1;15107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02734 P000.0000;06400 P000.0001;09672 P000.0002;07864 P000.0003;10689 P000.0004;12572 P000.000\
    5;12934 P000.0006;12989 P000.0007;13775 P000.0008;10376 P000.0034;13603 P000.0010;11246 P000.0\
    011;14042 P000.0012;14652 P000.0044;14786 P000.0014;14873 P000.0031;15107 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02732 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (334205) 33554432, degreeTerms% "02732 1;02733 -\
    1;08232 -1;09805 -1;09984 -1;13061 -1;10357 -1;11081 -1;13525 -1;13900 -1;10376 -1;13603 -1;11\
    246 -1;14042 -1;14652 -1;14786 -1;14873 -1;15107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02733 P000.0000;08232 P000.0017;09805 P000.0018;09984 P000.0019;13061 P000.0020;10357 P000.004\
    0;11081 P000.0022;13525 P000.0023;13900 P000.0024;10376 P000.0034;13603 P000.0010;11246 P000.0\
    011;14042 P000.0012;14652 P000.0044;14786 P000.0014;14873 P000.0031;15107 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05581 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1045077) 67108864, degreeTerms% "05581 1;0\
    5587 -1;16360 -1;17148 -1;17173 -1;18763 -1;18261 -1;19170 -1;22374 -1;23040 -1;18298 -1;2\
    2404 -1;19259 -1;23087 -1;25705 -1;26246 -1;26337 -1;27151 -1;24584 -1;24965 -1;24996 -1;2\
    7353 -1;27589 -1;27906 -1;28618 -1;29302 -1;27654 -1;28730 -1;27986 -1;29436 -1;29784 -1;2\
    9970 -1;30042 -1;30221 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05587 P000.0025;16360 P000.0301;17148 P000.0302;17173 P000.0303;18763 P000.0304;18261 P000.030\
    5;19170 P000.0306;22374 P000.0307;23040 P000.0308;18298 P000.0309;22404 P000.0310;19259 P000.0\
    311;23087 P000.0312;25705 P001.0364;26246 P000.0314;26337 P000.0315;27151 P000.0316;24584 P000\
    .0317;24965 P000.0318;24996 R003.1116;27353 R003.1117;27589 P001.0321;27906 P001.0322;28618 P0\
    01.0323;29302 P001.0324;27654 P001.0325;28730 P001.0326;27986 P001.0327;29436 P001.0328;29784 \
    P001.0329;29970 P001.0330;30042 P001.0331;30221 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05581 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-62239) 67108864, degreeTerms% "05581 1;05586 -\
    1;16924 -1;17148 -1;18650 -1;18763 -1;18999 -1;19170 -1;22931 -1;23040 -1;22235 -1;22404 -1;22\
    965 -1;23087 -1;26125 -1;26246 -1;27073 -1;27151 -1;24881 -1;24965 -1;27318 -1;27353 -1;27804 \
    -1;27906 -1;29224 -1;29302 -1;28664 -1;28730 -1;29358 -1;29436 -1;29924 -1;29970 -1;30130 -1;3\
    0221 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05586 P000.0025;16924 P001.0365;17148 P000.0302;18650 P001.0334;18763 P000.0304;18999 P001.033\
    5;19170 P000.0306;22931 P001.0336;23040 P000.0308;22235 P001.0337;22404 P000.0310;22965 P001.0\
    338;23087 P000.0312;26125 P001.0339;26246 P000.0314;27073 P001.0340;27151 P000.0316;24881 P001\
    .0366;24965 P000.0318;27318 P001.0342;27353 R003.1117;27804 R003.1108;27906 P001.0322;29224 P0\
    01.0344;29302 P001.0324;28664 P001.0345;28730 P001.0326;29358 P001.0346;29436 P001.0328;29924 \
    P001.0347;29970 P001.0330;30130 P001.0348;30221 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05581 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-256195) 16777216, degreeTerms% "05581 1;05\
    585 -1;16941 -1;17173 -1;18650 -1;18763 -1;22198 -1;22374 -1;22931 -1;23040 -1;19098 -1;19\
    259 -1;22965 -1;23087 -1;26282 -1;26337 -1;27073 -1;27151 -1;24903 -1;24996 -1;27318 -1;27\
    353 -1;28552 -1;28618 -1;29224 -1;29302 -1;27934 -1;27986 -1;29358 -1;29436 -1;29999 -1;30\
    042 -1;30130 -1;30221 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05585 P000.0025;16941 P001.0349;17173 P000.0303;18650 P001.0334;18763 P000.0304;22198 P001.035\
    0;22374 P000.0307;22931 P001.0336;23040 P000.0308;19098 P001.0351;19259 P000.0311;22965 P001.0\
    338;23087 P000.0312;26282 P001.0352;26337 P000.0315;27073 P001.0340;27151 P000.0316;24903 P001\
    .0353;24996 R003.1116;27318 P001.0342;27353 R003.1117;28552 P001.0354;28618 P001.0323;29224 P0\
    01.0344;29302 P001.0324;27934 P001.0355;27986 P001.0327;29358 P001.0346;29436 P001.0328;29999 \
    P001.0356;30042 P001.0331;30130 P001.0348;30221 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05581 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-42485) 16777216, degreeTerms% "05581 1;05584 -\
    1;18034 -1;18261 -1;18999 -1;19170 -1;22198 -1;22374 -1;22931 -1;23040 -1;25647 -1;25705 -1;26\
    125 -1;26246 -1;26282 -1;26337 -1;27073 -1;27151 -1;27489 -1;27589 -1;27804 -1;27906 -1;28552 \
    -1;28618 -1;29224 -1;29302 -1;29718 -1;29784 -1;29924 -1;29970 -1;29999 -1;30042 -1;30130 -1;3\
    0221 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05584 P000.0025;18034 P001.0357;18261 P000.0305;18999 P001.0335;19170 P000.0306;22198 P001.035\
    0;22374 P000.0307;22931 P001.0336;23040 P000.0308;25647 P001.0358;25705 P001.0364;26125 P001.0\
    339;26246 P000.0314;26282 P001.0352;26337 P000.0315;27073 P001.0340;27151 P000.0316;27489 P001\
    .0359;27589 P001.0321;27804 R003.1108;27906 P001.0322;28552 P001.0354;28618 P001.0323;29224 P0\
    01.0344;29302 P001.0324;29718 P001.0360;29784 P001.0329;29924 P001.0347;29970 P001.0330;29999 \
    P001.0356;30042 P001.0331;30130 P001.0348;30221 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05936


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05581 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-107793) 67108864, degreeTerms% "05581 1;05583 -\
    1;18083 -1;18298 -1;22235 -1;22404 -1;19098 -1;19259 -1;22965 -1;23087 -1;25647 -1;25705 -1;26\
    125 -1;26246 -1;26282 -1;26337 -1;27073 -1;27151 -1;27610 -1;27654 -1;28664 -1;28730 -1;27934 \
    -1;27986 -1;29358 -1;29436 -1;29718 -1;29784 -1;29924 -1;29970 -1;29999 -1;30042 -1;30130 -1;3\
    0221 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05583 P000.0025;18083 P001.0361;18298 P000.0309;22235 P001.0337;22404 P000.0310;19098 P001.035\
    1;19259 P000.0311;22965 P001.0338;23087 P000.0312;25647 P001.0358;25705 P001.0364;26125 P001.0\
    339;26246 P000.0314;26282 P001.0352;26337 P000.0315;27073 P001.0340;27151 P000.0316;27610 P001\
    .0362;27654 P001.0325;28664 P001.0345;28730 P001.0326;27934 P001.0355;27986 P001.0327;29358 P0\
    01.0346;29436 P001.0328;29718 P001.0360;29784 P001.0329;29924 P001.0347;29970 P001.0330;29999 \
    P001.0356;30042 P001.0331;30130 P001.0348;30221 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05581 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-666931) 33554432, degreeTerms% "05581 1;05582 -\
    1;24501 -1;24584 -1;24881 -1;24965 -1;24903 -1;24996 -1;27318 -1;27353 -1;27489 -1;27589 -1;27\
    804 -1;27906 -1;28552 -1;28618 -1;29224 -1;29302 -1;27610 -1;27654 -1;28664 -1;28730 -1;27934 \
    -1;27986 -1;29358 -1;29436 -1;29718 -1;29784 -1;29924 -1;29970 -1;29999 -1;30042 -1;30130 -1;3\
    0221 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05582 P000.0025;24501 P001.0363;24584 P000.0317;24881 P001.0366;24965 P000.0318;24903 P001.035\
    3;24996 R003.1116;27318 P001.0342;27353 R003.1117;27489 P001.0359;27589 P001.0321;27804 R003.1\
    108;27906 P001.0322;28552 P001.0354;28618 P001.0323;29224 P001.0344;29302 P001.0324;27610 P001\
    .0362;27654 P001.0325;28664 P001.0345;28730 P001.0326;27934 P001.0355;27986 P001.0327;29358 P0\
    01.0346;29436 P001.0328;29718 P001.0360;29784 P001.0329;29924 P001.0347;29970 P001.0330;29999 \
    P001.0356;30042 P001.0331;30130 P001.0348;30221 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05588 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-372333) 16777216, degreeTerms% "05588 1;05594 -\
    1;16361 -1;17150 -1;17175 -1;18764 -1;18263 -1;19171 -1;22375 -1;23041 -1;18302 -1;22407 -1;19\
    262 -1;23089 -1;25707 -1;26247 -1;26339 -1;27152 -1;24573 -1;24959 -1;24997 -1;27354 -1;27583 \
    -1;27899 -1;28619 -1;29303 -1;27656 -1;28732 -1;27988 -1;29438 -1;29785 -1;29971 -1;30044 -1;3\
    0222 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05594 P000.0025;16361 P000.0301;17150 P000.0302;17175 P000.0303;18764 P000.0304;18263 P000.030\
    5;19171 P000.0306;22375 P000.0307;23041 P000.0308;18302 P000.0309;22407 P000.0310;19262 P000.0\
    311;23089 P000.0312;25707 P001.0364;26247 P000.0314;26339 P000.0315;27152 P000.0316;24573 P000\
    .0317;24959 P000.0318;24997 P000.0319;27354 P001.0320;27583 P001.0321;27899 P001.0322;28619 P0\
    01.0323;29303 P001.0324;27656 P001.0325;28732 P001.0326;27988 P001.0327;29438 P001.0328;29785 \
    P001.0329;29971 P001.0330;30044 P001.0331;30222 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05588 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (751393) 67108864, degreeTerms% "05588 1;0559\
    3 -1;16925 -1;17150 -1;18651 -1;18764 -1;19000 -1;19171 -1;22932 -1;23041 -1;22237 -1;2240\
    7 -1;22967 -1;23089 -1;26126 -1;26247 -1;27074 -1;27152 -1;24875 -1;24959 -1;27311 -1;2735\
    4 -1;27798 -1;27899 -1;29225 -1;29303 -1;28666 -1;28732 -1;29360 -1;29438 -1;29925 -1;2997\
    1 -1;30131 -1;30222 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05593 P000.0025;16925 P001.0365;17150 P000.0302;18651 P001.0334;18764 P000.0304;19000 P001.033\
    5;19171 P000.0306;22932 P001.0336;23041 P000.0308;22237 P001.0337;22407 P000.0310;22967 P001.0\
    338;23089 P000.0312;26126 P001.0339;26247 P000.0314;27074 P001.0340;27152 P000.0316;24875 P001\
    .0366;24959 P000.0318;27311 P001.0342;27354 P001.0320;27798 R003.1108;27899 P001.0322;29225 P0\
    01.0344;29303 P001.0324;28666 P001.0345;28732 P001.0326;29360 P001.0346;29438 P001.0328;29925 \
    P001.0347;29971 P001.0330;30131 P001.0348;30222 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05588 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2222551) 67108864, degreeTerms% "05588 1;05\
    592 -1;16943 -1;17175 -1;18651 -1;18764 -1;22199 -1;22375 -1;22932 -1;23041 -1;19101 -1;19\
    262 -1;22967 -1;23089 -1;26285 -1;26339 -1;27074 -1;27152 -1;24896 -1;24997 -1;27311 -1;27\
    354 -1;28553 -1;28619 -1;29225 -1;29303 -1;27936 -1;27988 -1;29360 -1;29438 -1;30001 -1;30\
    044 -1;30131 -1;30222 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05592 P000.0025;16943 P001.0349;17175 P000.0303;18651 P001.0334;18764 P000.0304;22199 P001.035\
    0;22375 P000.0307;22932 P001.0336;23041 P000.0308;19101 P001.0351;19262 P000.0311;22967 P001.0\
    338;23089 P000.0312;26285 P001.0352;26339 P000.0315;27074 P001.0340;27152 P000.0316;24896 P001\
    .0353;24997 P000.0319;27311 P001.0342;27354 P001.0320;28553 P001.0354;28619 P001.0323;29225 P0\
    01.0344;29303 P001.0324;27936 P001.0355;27988 P001.0327;29360 P001.0346;29438 P001.0328;30001 \
    P001.0356;30044 P001.0331;30131 P001.0348;30222 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05588 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (60807) 16777216, degreeTerms% "05588 1;0559\
    1 -1;18035 -1;18263 -1;19000 -1;19171 -1;22199 -1;22375 -1;22932 -1;23041 -1;25649 -1;2570\
    7 -1;26126 -1;26247 -1;26285 -1;26339 -1;27074 -1;27152 -1;27483 -1;27583 -1;27798 -1;2789\
    9 -1;28553 -1;28619 -1;29225 -1;29303 -1;29719 -1;29785 -1;29925 -1;29971 -1;30001 -1;3004\
    4 -1;30131 -1;30222 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05591 P000.0025;18035 P001.0357;18263 P000.0305;19000 P001.0335;19171 P000.0306;22199 P001.035\
    0;22375 P000.0307;22932 P001.0336;23041 P000.0308;25649 P001.0358;25707 P001.0364;26126 P001.0\
    339;26247 P000.0314;26285 P001.0352;26339 P000.0315;27074 P001.0340;27152 P000.0316;27483 P001\
    .0359;27583 P001.0321;27798 R003.1108;27899 P001.0322;28553 P001.0354;28619 P001.0323;29225 P0\
    01.0344;29303 P001.0324;29719 P001.0360;29785 P001.0329;29925 P001.0347;29971 P001.0330;30001 \
    P001.0356;30044 P001.0331;30131 P001.0348;30222 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05588 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1693913) 67108864, degreeTerms% "05588 1;05590 -\
    1;18086 -1;18302 -1;22237 -1;22407 -1;19101 -1;19262 -1;22967 -1;23089 -1;25649 -1;25707 -1;26\
    126 -1;26247 -1;26285 -1;26339 -1;27074 -1;27152 -1;27612 -1;27656 -1;28666 -1;28732 -1;27936 \
    -1;27988 -1;29360 -1;29438 -1;29719 -1;29785 -1;29925 -1;29971 -1;30001 -1;30044 -1;30131 -1;3\
    0222 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05590 P000.0025;18086 P001.0361;18302 P000.0309;22237 P001.0337;22407 P000.0310;19101 P001.035\
    1;19262 P000.0311;22967 P001.0338;23089 P000.0312;25649 P001.0358;25707 P001.0364;26126 P001.0\
    339;26247 P000.0314;26285 P001.0352;26339 P000.0315;27074 P001.0340;27152 P000.0316;27612 P001\
    .0362;27656 P001.0325;28666 P001.0345;28732 P001.0326;27936 P001.0355;27988 P001.0327;29360 P0\
    01.0346;29438 P001.0328;29719 P001.0360;29785 P001.0329;29925 P001.0347;29971 P001.0330;30001 \
    P001.0356;30044 P001.0331;30131 P001.0348;30222 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05588 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-118729) 33554432, degreeTerms% "05588 1;05589 -\
    1;24490 -1;24573 -1;24875 -1;24959 -1;24896 -1;24997 -1;27311 -1;27354 -1;27483 -1;27583 -1;27\
    798 -1;27899 -1;28553 -1;28619 -1;29225 -1;29303 -1;27612 -1;27656 -1;28666 -1;28732 -1;27936 \
    -1;27988 -1;29360 -1;29438 -1;29719 -1;29785 -1;29925 -1;29971 -1;30001 -1;30044 -1;30131 -1;3\
    0222 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05589 P000.0025;24490 P001.0363;24573 P000.0317;24875 P001.0366;24959 P000.0318;24896 P001.035\
    3;24997 P000.0319;27311 P001.0342;27354 P001.0320;27483 P001.0359;27583 P001.0321;27798 R003.1\
    108;27899 P001.0322;28553 P001.0354;28619 P001.0323;29225 P001.0344;29303 P001.0324;27612 P001\
    .0362;27656 P001.0325;28666 P001.0345;28732 P001.0326;27936 P001.0355;27988 P001.0327;29360 P0\
    01.0346;29438 P001.0328;29719 P001.0360;29785 P001.0329;29925 P001.0347;29971 P001.0330;30001 \
    P001.0356;30044 P001.0331;30131 P001.0348;30222 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02685 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1027521) 33554432, degreeTerms% "02685 1;02689 \
    -1;05601 -1;07670 -1;07767 -1;10592 -1;09698 -1;10563 -1;12940 -1;13746 -1;09847 -1;13081 -1;1\
    1101 -1;13913 -1;13589 -1;13962 -1;14811 -1;15092 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02689 P000.0000;05601 P000.0029;07670 P000.0026;09698 P000.0036;10563 P000.0028;07767 P000.000\
    3;10592 P000.0004;12940 P000.0007;13746 P000.0008;09847 P000.0019;13081 P000.0039;13589 P000.0\
    023;13962 P000.0024;11101 P000.0011;13913 P000.0012;14811 P000.0015;15092 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02685 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (89009) 67108864, degreeTerms% "02685 1;02694 -1;\
    05572 -1;07670 -1;09663 -1;10592 -1;07819 -1;10563 -1;12906 -1;13746 -1;09921 -1;13081 -1;1348\
    9 -1;13913 -1;11192 -1;13962 -1;14854 -1;15092 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02694 P000.0000;05572 P000.0025;07670 P000.0026;07819 P000.0027;10563 P000.0028;09663 P000.000\
    2;10592 P000.0004;12906 P000.0006;13746 P000.0008;09921 P000.0018;13081 P000.0039;11192 P000.0\
    022;13962 P000.0024;13489 P000.0010;13913 P000.0012;14854 P000.0014;15092 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02685 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-413713) 33554432, degreeTerms% "02685 1;02687 \
    -1;06240 -1;07767 -1;09663 -1;10592 -1;12564 -1;12940 -1;12906 -1;13746 -1;10291 -1;11101 -1;1\
    3489 -1;13913 -1;14673 -1;14811 -1;14854 -1;15092 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02687 P000.0000;06240 P000.0001;09663 P000.0002;07767 P000.0003;10592 P000.0004;12564 P000.000\
    5;12906 P000.0006;12940 P000.0007;13746 P000.0008;10291 P000.0034;13489 P000.0010;11101 P000.0\
    011;13913 P000.0012;14673 P000.0041;14854 P000.0014;14811 P000.0015;15092 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02685 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3347219) 67108864, degreeTerms% "02685 1;0\
    2688 -1;06393 -1;09698 -1;07819 -1;10563 -1;12564 -1;12940 -1;12906 -1;13746 -1;10395 -1;1\
    3589 -1;11192 -1;13962 -1;14673 -1;14811 -1;14854 -1;15092 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02688 P000.0000;06393 P000.0032;07819 P000.0027;09698 P000.0036;10563 P000.0028;12564 P000.000\
    5;12906 P000.0006;12940 P000.0007;13746 P000.0008;10395 P000.0040;11192 P000.0022;13589 P000.0\
    023;13962 P000.0024;14673 P000.0041;14854 P000.0014;14811 P000.0015;15092 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02685 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-6760493) 67108864, degreeTerms% "02685 1;0\
    2686 -1;08265 -1;09847 -1;09921 -1;13081 -1;10291 -1;11101 -1;13489 -1;13913 -1;10395 -1;1\
    3589 -1;11192 -1;13962 -1;14673 -1;14811 -1;14854 -1;15092 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02686 P000.0000;08265 P000.0042;09921 P000.0018;09847 P000.0019;13081 P000.0039;10395 P000.004\
    0;11192 P000.0022;13589 P000.0023;13962 P000.0024;10291 P000.0034;13489 P000.0010;11101 P000.0\
    011;13913 P000.0012;14673 P000.0041;14854 P000.0014;14811 P000.0015;15092 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05595 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (2226547) 67108864, degreeTerms% "05595 1;05\
    601 -1;16362 -1;17151 -1;17176 -1;18765 -1;18266 -1;19173 -1;22376 -1;23043 -1;18305 -1;22\
    408 -1;19263 -1;23090 -1;25711 -1;26249 -1;26343 -1;27157 -1;24585 -1;24967 -1;25000 -1;27\
    358 -1;27590 -1;27908 -1;28623 -1;29308 -1;27659 -1;28736 -1;27992 -1;29443 -1;29789 -1;29\
    974 -1;30048 -1;30223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05601 P000.0025;16362 P000.0301;17151 P000.0302;17176 P000.0303;18765 P000.0304;18266 P000.030\
    5;19173 P000.0306;22376 P000.0307;23043 P000.0308;18305 P000.0309;22408 P000.0310;19263 P000.0\
    311;23090 P000.0312;25711 P001.0364;26249 P000.0314;26343 P000.0315;27157 P000.0316;24585 P000\
    .0317;24967 P000.0318;25000 R003.1116;27358 R003.1117;27590 P001.0321;27908 P001.0322;28623 P0\
    01.0323;29308 P001.0324;27659 P001.0325;28736 P001.0326;27992 P001.0327;29443 P001.0328;29789 \
    P001.0329;29974 P001.0330;30048 P001.0331;30223 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05595 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (896867) 67108864, degreeTerms% "05595 1;05600 -\
    1;16921 -1;17151 -1;18652 -1;18765 -1;19001 -1;19173 -1;22933 -1;23043 -1;22238 -1;22408 -1;22\
    968 -1;23090 -1;26128 -1;26249 -1;27079 -1;27157 -1;24878 -1;24967 -1;27319 -1;27358 -1;27800 \
    -1;27908 -1;29230 -1;29308 -1;28670 -1;28736 -1;29365 -1;29443 -1;29928 -1;29974 -1;30132 -1;3\
    0223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05600 P000.0025;16921 P001.0333;17151 P000.0302;18652 P001.0334;18765 P000.0304;19001 P001.033\
    5;19173 P000.0306;22933 P001.0336;23043 P000.0308;22238 P001.0337;22408 P000.0310;22968 P001.0\
    338;23090 P000.0312;26128 P001.0339;26249 P000.0314;27079 P001.0340;27157 P000.0316;24878 R003\
    .1115;24967 P000.0318;27319 P001.0342;27358 R003.1117;27800 P001.0343;27908 P001.0322;29230 P0\
    01.0344;29308 P001.0324;28670 P001.0345;28736 P001.0326;29365 P001.0346;29443 P001.0328;29928 \
    P001.0347;29974 P001.0330;30132 P001.0348;30223 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05595 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (2346037) 67108864, degreeTerms% "05595 1;05\
    599 -1;16944 -1;17176 -1;18652 -1;18765 -1;22200 -1;22376 -1;22933 -1;23043 -1;19102 -1;19\
    263 -1;22968 -1;23090 -1;26287 -1;26343 -1;27079 -1;27157 -1;24905 -1;25000 -1;27319 -1;27\
    358 -1;28557 -1;28623 -1;29230 -1;29308 -1;27939 -1;27992 -1;29365 -1;29443 -1;30005 -1;30\
    048 -1;30132 -1;30223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05599 P000.0025;16944 P001.0349;17176 P000.0303;18652 P001.0334;18765 P000.0304;22200 P001.035\
    0;22376 P000.0307;22933 P001.0336;23043 P000.0308;19102 P001.0351;19263 P000.0311;22968 P001.0\
    338;23090 P000.0312;26287 P001.0352;26343 P000.0315;27079 P001.0340;27157 P000.0316;24905 P001\
    .0353;25000 R003.1116;27319 P001.0342;27358 R003.1117;28557 P001.0354;28623 P001.0323;29230 P0\
    01.0344;29308 P001.0324;27939 P001.0355;27992 P001.0327;29365 P001.0346;29443 P001.0328;30005 \
    P001.0356;30048 P001.0331;30132 P001.0348;30223 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05936
end
end

/- ENReplay.Batches.Degree.B0093 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05952


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05595 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3553431) 67108864, degreeTerms% "05595 1;05\
    598 -1;18038 -1;18266 -1;19001 -1;19173 -1;22200 -1;22376 -1;22933 -1;23043 -1;25654 -1;25\
    711 -1;26128 -1;26249 -1;26287 -1;26343 -1;27079 -1;27157 -1;27490 -1;27590 -1;27800 -1;27\
    908 -1;28557 -1;28623 -1;29230 -1;29308 -1;29723 -1;29789 -1;29928 -1;29974 -1;30005 -1;30\
    048 -1;30132 -1;30223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05598 P000.0025;18038 P001.0357;18266 P000.0305;19001 P001.0335;19173 P000.0306;22200 P001.035\
    0;22376 P000.0307;22933 P001.0336;23043 P000.0308;25654 P001.0358;25711 P001.0364;26128 P001.0\
    339;26249 P000.0314;26287 P001.0352;26343 P000.0315;27079 P001.0340;27157 P000.0316;27490 P001\
    .0359;27590 P001.0321;27800 P001.0343;27908 P001.0322;28557 P001.0354;28623 P001.0323;29230 P0\
    01.0344;29308 P001.0324;29723 P001.0360;29789 P001.0329;29928 P001.0347;29974 P001.0330;30005 \
    P001.0356;30048 P001.0331;30132 P001.0348;30223 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05595 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-5464175) 67108864, degreeTerms% "05595 1;05\
    597 -1;18089 -1;18305 -1;22238 -1;22408 -1;19102 -1;19263 -1;22968 -1;23090 -1;25654 -1;25\
    711 -1;26128 -1;26249 -1;26287 -1;26343 -1;27079 -1;27157 -1;27614 -1;27659 -1;28670 -1;28\
    736 -1;27939 -1;27992 -1;29365 -1;29443 -1;29723 -1;29789 -1;29928 -1;29974 -1;30005 -1;30\
    048 -1;30132 -1;30223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05597 P000.0025;18089 P001.0361;18305 P000.0309;22238 P001.0337;22408 P000.0310;19102 P001.035\
    1;19263 P000.0311;22968 P001.0338;23090 P000.0312;25654 P001.0358;25711 P001.0364;26128 P001.0\
    339;26249 P000.0314;26287 P001.0352;26343 P000.0315;27079 P001.0340;27157 P000.0316;27614 P001\
    .0362;27659 P001.0325;28670 P001.0345;28736 P001.0326;27939 P001.0355;27992 P001.0327;29365 P0\
    01.0346;29443 P001.0328;29723 P001.0360;29789 P001.0329;29928 P001.0347;29974 P001.0330;30005 \
    P001.0356;30048 P001.0331;30132 P001.0348;30223 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05595 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-808955) 33554432, degreeTerms% "05595 1;05596 -\
    1;24502 -1;24585 -1;24878 -1;24967 -1;24905 -1;25000 -1;27319 -1;27358 -1;27490 -1;27590 -1;27\
    800 -1;27908 -1;28557 -1;28623 -1;29230 -1;29308 -1;27614 -1;27659 -1;28670 -1;28736 -1;27939 \
    -1;27992 -1;29365 -1;29443 -1;29723 -1;29789 -1;29928 -1;29974 -1;30005 -1;30048 -1;30132 -1;3\
    0223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05596 P000.0025;24502 P001.0363;24585 P000.0317;24878 R003.1115;24967 P000.0318;24905 P001.035\
    3;25000 R003.1116;27319 P001.0342;27358 R003.1117;27490 P001.0359;27590 P001.0321;27800 P001.0\
    343;27908 P001.0322;28557 P001.0354;28623 P001.0323;29230 P001.0344;29308 P001.0324;27614 P001\
    .0362;27659 P001.0325;28670 P001.0345;28736 P001.0326;27939 P001.0355;27992 P001.0327;29365 P0\
    01.0346;29443 P001.0328;29723 P001.0360;29789 P001.0329;29928 P001.0347;29974 P001.0330;30005 \
    P001.0356;30048 P001.0331;30132 P001.0348;30223 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02745 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (98175) 67108864, degreeTerms% "02745 1;02749 -1;\
    05608 -1;07695 -1;07780 -1;10606 -1;09705 -1;10605 -1;12946 -1;13780 -1;09833 -1;13093 -1;1111\
    4 -1;13932 -1;13556 -1;13930 -1;14825 -1;15112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02749 P000.0000;05608 P000.0029;07695 P000.0026;09705 P000.0036;10605 P000.0028;07780 P000.000\
    3;10606 P000.0004;12946 P000.0007;13780 P000.0008;09833 P000.0019;13093 P000.0020;13556 P000.0\
    023;13930 P000.0024;11114 P000.0011;13932 P000.0012;14825 P000.0015;15112 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02745 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (347975) 67108864, degreeTerms% "02745 1;0275\
    0 -1;05607 -1;07695 -1;09703 -1;10606 -1;07778 -1;10605 -1;12945 -1;13780 -1;09830 -1;1309\
    3 -1;13558 -1;13932 -1;11111 -1;13930 -1;14822 -1;15112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02750 P000.0000;05607 P000.0025;07695 P000.0026;07778 P000.0027;10605 P000.0028;09703 P000.000\
    2;10606 P000.0004;12945 P000.0006;13780 P000.0008;09830 P000.0018;13093 P000.0020;11111 P000.0\
    022;13930 P000.0024;13558 P000.0045;13932 P000.0012;14822 P000.0014;15112 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02745 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (197563) 8388608, degreeTerms% "02745 1;02747 -1;\
    06380 -1;07780 -1;09703 -1;10606 -1;12577 -1;12946 -1;12945 -1;13780 -1;10363 -1;11114 -1;1355\
    8 -1;13932 -1;14656 -1;14825 -1;14822 -1;15112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02747 P000.0000;06380 P000.0001;09703 P000.0002;07780 P000.0003;10606 P000.0004;12577 P000.000\
    5;12945 P000.0006;12946 P000.0007;13780 P000.0008;10363 P000.0034;13558 P000.0045;11114 P000.0\
    011;13932 P000.0012;14656 P000.0044;14822 P000.0014;14825 P000.0015;15112 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02745 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2279349) 67108864, degreeTerms% "02745 1;02748 \
    -1;06379 -1;09705 -1;07778 -1;10605 -1;12577 -1;12946 -1;12945 -1;13780 -1;10362 -1;13556 -1;1\
    1111 -1;13930 -1;14656 -1;14825 -1;14822 -1;15112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02748 P000.0000;06379 P000.0032;07778 P000.0027;09705 P000.0036;10605 P000.0028;12577 P000.000\
    5;12945 P000.0006;12946 P000.0007;13780 P000.0008;10362 P000.0040;11111 P000.0022;13556 P000.0\
    023;13930 P000.0024;14656 P000.0044;14822 P000.0014;14825 P000.0015;15112 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02745 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-549193) 33554432, degreeTerms% "02745 1;02746 -\
    1;08237 -1;09833 -1;09830 -1;13093 -1;10363 -1;11114 -1;13558 -1;13932 -1;10362 -1;13556 -1;11\
    111 -1;13930 -1;14656 -1;14825 -1;14822 -1;15112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02746 P000.0000;08237 P000.0017;09830 P000.0018;09833 P000.0019;13093 P000.0020;10362 P000.004\
    0;11111 P000.0022;13556 P000.0023;13930 P000.0024;10363 P000.0034;13558 P000.0045;11114 P000.0\
    011;13932 P000.0012;14656 P000.0044;14822 P000.0014;14825 P000.0015;15112 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05602 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (110051) 16777216, degreeTerms% "05602 1;0560\
    8 -1;16363 -1;17152 -1;17178 -1;18767 -1;18267 -1;19174 -1;22377 -1;23044 -1;18303 -1;2241\
    0 -1;19265 -1;23093 -1;25710 -1;26250 -1;26345 -1;27158 -1;24586 -1;24968 -1;25003 -1;2735\
    9 -1;27591 -1;27909 -1;28624 -1;29309 -1;27661 -1;28738 -1;27994 -1;29445 -1;29790 -1;2997\
    5 -1;30050 -1;30224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05608 P000.0025;16363 P000.0301;17152 P000.0302;17178 P000.0303;18767 P000.0304;18267 P000.030\
    5;19174 P000.0306;22377 P000.0307;23044 P000.0308;18303 P000.0309;22410 P000.0310;19265 P000.0\
    311;23093 P000.0312;25710 P001.0364;26250 P000.0314;26345 P000.0315;27158 P000.0316;24586 P000\
    .0317;24968 P000.0318;25003 R003.1116;27359 R003.1117;27591 P001.0321;27909 P001.0322;28624 P0\
    01.0323;29309 P001.0324;27661 P001.0325;28738 P001.0326;27994 P001.0327;29445 P001.0328;29790 \
    P001.0329;29975 P001.0330;30050 P001.0331;30224 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05602 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1010869) 67108864, degreeTerms% "05602 1;05607 -\
    1;16926 -1;17152 -1;18654 -1;18767 -1;19002 -1;19174 -1;22934 -1;23044 -1;22240 -1;22410 -1;22\
    972 -1;23093 -1;26129 -1;26250 -1;27080 -1;27158 -1;24882 -1;24968 -1;27320 -1;27359 -1;27805 \
    -1;27909 -1;29231 -1;29309 -1;28672 -1;28738 -1;29367 -1;29445 -1;29929 -1;29975 -1;30133 -1;3\
    0224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05607 P000.0025;16926 P001.0365;17152 P000.0302;18654 P001.0334;18767 P000.0304;19002 P001.033\
    5;19174 P000.0306;22934 P001.0336;23044 P000.0308;22240 P001.0337;22410 P000.0310;22972 P001.0\
    338;23093 P000.0312;26129 P001.0339;26250 P000.0314;27080 P001.0340;27158 P000.0316;24882 P001\
    .0366;24968 P000.0318;27320 P001.0342;27359 R003.1117;27805 R003.1108;27909 P001.0322;29231 P0\
    01.0344;29309 P001.0324;28672 P001.0345;28738 P001.0326;29367 P001.0346;29445 P001.0328;29929 \
    P001.0347;29975 P001.0330;30133 P001.0348;30224 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05602 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (284295) 33554432, degreeTerms% "05602 1;05606 -\
    1;16947 -1;17178 -1;18654 -1;18767 -1;22201 -1;22377 -1;22934 -1;23044 -1;19105 -1;19265 -1;22\
    972 -1;23093 -1;26291 -1;26345 -1;27080 -1;27158 -1;24908 -1;25003 -1;27320 -1;27359 -1;28558 \
    -1;28624 -1;29231 -1;29309 -1;27943 -1;27994 -1;29367 -1;29445 -1;30007 -1;30050 -1;30133 -1;3\
    0224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05606 P000.0025;16947 P001.0349;17178 P000.0303;18654 P001.0334;18767 P000.0304;22201 P001.035\
    0;22377 P000.0307;22934 P001.0336;23044 P000.0308;19105 P001.0351;19265 P000.0311;22972 P001.0\
    338;23093 P000.0312;26291 P001.0352;26345 P000.0315;27080 P001.0340;27158 P000.0316;24908 P001\
    .0353;25003 R003.1116;27320 P001.0342;27359 R003.1117;28558 P001.0354;28624 P001.0323;29231 P0\
    01.0344;29309 P001.0324;27943 P001.0355;27994 P001.0327;29367 P001.0346;29445 P001.0328;30007 \
    P001.0356;30050 P001.0331;30133 P001.0348;30224 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05602 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (43335) 8388608, degreeTerms% "05602 1;0560\
    5 -1;18039 -1;18267 -1;19002 -1;19174 -1;22201 -1;22377 -1;22934 -1;23044 -1;25652 -1;2571\
    0 -1;26129 -1;26250 -1;26291 -1;26345 -1;27080 -1;27158 -1;27491 -1;27591 -1;27805 -1;2790\
    9 -1;28558 -1;28624 -1;29231 -1;29309 -1;29724 -1;29790 -1;29929 -1;29975 -1;30007 -1;3005\
    0 -1;30133 -1;30224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05605 P000.0025;18039 P001.0357;18267 P000.0305;19002 P001.0335;19174 P000.0306;22201 P001.035\
    0;22377 P000.0307;22934 P001.0336;23044 P000.0308;25652 P001.0358;25710 P001.0364;26129 P001.0\
    339;26250 P000.0314;26291 P001.0352;26345 P000.0315;27080 P001.0340;27158 P000.0316;27491 P001\
    .0359;27591 P001.0321;27805 R003.1108;27909 P001.0322;28558 P001.0354;28624 P001.0323;29231 P0\
    01.0344;29309 P001.0324;29724 P001.0360;29790 P001.0329;29929 P001.0347;29975 P001.0330;30007 \
    P001.0356;30050 P001.0331;30133 P001.0348;30224 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05602 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2285897) 67108864, degreeTerms% "05602 1;0\
    5604 -1;18087 -1;18303 -1;22240 -1;22410 -1;19105 -1;19265 -1;22972 -1;23093 -1;25652 -1;2\
    5710 -1;26129 -1;26250 -1;26291 -1;26345 -1;27080 -1;27158 -1;27618 -1;27661 -1;28672 -1;2\
    8738 -1;27943 -1;27994 -1;29367 -1;29445 -1;29724 -1;29790 -1;29929 -1;29975 -1;30007 -1;3\
    0050 -1;30133 -1;30224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05604 P000.0025;18087 P001.0361;18303 P000.0309;22240 P001.0337;22410 P000.0310;19105 P001.035\
    1;19265 P000.0311;22972 P001.0338;23093 P000.0312;25652 P001.0358;25710 P001.0364;26129 P001.0\
    339;26250 P000.0314;26291 P001.0352;26345 P000.0315;27080 P001.0340;27158 P000.0316;27618 P001\
    .0362;27661 P001.0325;28672 P001.0345;28738 P001.0326;27943 P001.0355;27994 P001.0327;29367 P0\
    01.0346;29445 P001.0328;29724 P001.0360;29790 P001.0329;29929 P001.0347;29975 P001.0330;30007 \
    P001.0356;30050 P001.0331;30133 P001.0348;30224 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05602 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1923979) 67108864, degreeTerms% "05602 1;0\
    5603 -1;24503 -1;24586 -1;24882 -1;24968 -1;24908 -1;25003 -1;27320 -1;27359 -1;27491 -1;2\
    7591 -1;27805 -1;27909 -1;28558 -1;28624 -1;29231 -1;29309 -1;27618 -1;27661 -1;28672 -1;2\
    8738 -1;27943 -1;27994 -1;29367 -1;29445 -1;29724 -1;29790 -1;29929 -1;29975 -1;30007 -1;3\
    0050 -1;30133 -1;30224 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05603 P000.0025;24503 P001.0363;24586 P000.0317;24882 P001.0366;24968 P000.0318;24908 P001.035\
    3;25003 R003.1116;27320 P001.0342;27359 R003.1117;27491 P001.0359;27591 P001.0321;27805 R003.1\
    108;27909 P001.0322;28558 P001.0354;28624 P001.0323;29231 P001.0344;29309 P001.0324;27618 P001\
    .0362;27661 P001.0325;28672 P001.0345;28738 P001.0326;27943 P001.0355;27994 P001.0327;29367 P0\
    01.0346;29445 P001.0328;29724 P001.0360;29790 P001.0329;29929 P001.0347;29975 P001.0330;30007 \
    P001.0356;30050 P001.0331;30133 P001.0348;30224 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02766 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2834187) 67108864, degreeTerms% "02766 1;0\
    2771 -1;05615 -1;07706 -1;07774 -1;10620 -1;09684 -1;10703 -1;12953 -1;13801 -1;09854 -1;1\
    3088 -1;11107 -1;13919 -1;13582 -1;14022 -1;14818 -1;15119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02771 P000.0000;05615 P000.0025;07706 P000.0026;07774 P000.0027;10620 P000.0028;09684 P000.000\
    2;10703 P000.0004;12953 P000.0006;13801 P000.0008;09854 P000.0018;13088 P000.0020;11107 P000.0\
    022;13919 P000.0024;13582 P000.0010;14022 P000.0012;14818 P000.0014;15119 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02766 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-5080679) 67108864, degreeTerms% "02766 1;0\
    2770 -1;05677 -1;07706 -1;09729 -1;10620 -1;07858 -1;10703 -1;12996 -1;13801 -1;10005 -1;1\
    3088 -1;13544 -1;13919 -1;11239 -1;14022 -1;14878 -1;15119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02770 P000.0000;05677 P000.0029;07706 P000.0026;09729 P000.0036;10620 P000.0028;07858 P000.000\
    3;10703 P000.0004;12996 P000.0007;13801 P000.0008;10005 P000.0019;13088 P000.0020;13544 P000.0\
    023;13919 P000.0024;11239 P000.0011;14022 P000.0012;14878 P000.0015;15119 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05968


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02766 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4313989) 67108864, degreeTerms% "02766 1;02769 \
    -1;06282 -1;07774 -1;09729 -1;10620 -1;12542 -1;12953 -1;12996 -1;13801 -1;10323 -1;11107 -1;1\
    3544 -1;13919 -1;14668 -1;14818 -1;14878 -1;15119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02769 P000.0000;06282 P000.0032;07774 P000.0027;09729 P000.0036;10620 P000.0028;12542 P000.004\
    6;12953 P000.0006;12996 P000.0007;13801 P000.0008;10323 P000.0040;11107 P000.0022;13544 P000.0\
    023;13919 P000.0024;14668 P000.0044;14818 P000.0014;14878 P000.0015;15119 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02766 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1032773) 16777216, degreeTerms% "02766 1;02768 \
    -1;06295 -1;09684 -1;07858 -1;10703 -1;12542 -1;12953 -1;12996 -1;13801 -1;10329 -1;13582 -1;1\
    1239 -1;14022 -1;14668 -1;14818 -1;14878 -1;15119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02768 P000.0000;06295 P000.0001;09684 P000.0002;07858 P000.0003;10703 P000.0004;12542 P000.004\
    6;12953 P000.0006;12996 P000.0007;13801 P000.0008;10329 P000.0034;13582 P000.0010;11239 P000.0\
    011;14022 P000.0012;14668 P000.0044;14818 P000.0014;14878 P000.0015;15119 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02766 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-8475251) 67108864, degreeTerms% "02766 1;02767 \
    -1;08272 -1;09854 -1;10005 -1;13088 -1;10323 -1;11107 -1;13544 -1;13919 -1;10329 -1;13582 -1;1\
    1239 -1;14022 -1;14668 -1;14818 -1;14878 -1;15119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02767 P000.0000;08272 P000.0017;09854 P000.0018;10005 P000.0019;13088 P000.0020;10323 P000.004\
    0;11107 P000.0022;13544 P000.0023;13919 P000.0024;10329 P000.0034;13582 P000.0010;11239 P000.0\
    011;14022 P000.0012;14668 P000.0044;14818 P000.0014;14878 P000.0015;15119 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05609 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-653477) 33554432, degreeTerms% "05609 1;05615 -\
    1;16364 -1;17154 -1;17177 -1;18769 -1;18264 -1;19176 -1;22378 -1;23047 -1;18306 -1;22409 -1;19\
    264 -1;23091 -1;25709 -1;26253 -1;26344 -1;27159 -1;24587 -1;24970 -1;25001 -1;27360 -1;27594 \
    -1;27912 -1;28625 -1;29310 -1;27660 -1;28737 -1;27993 -1;29444 -1;29791 -1;29976 -1;30049 -1;3\
    0225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05615 P000.0025;16364 P000.0301;17154 P000.0302;17177 P000.0303;18769 P000.0304;18264 P000.030\
    5;19176 P000.0306;22378 P000.0307;23047 P000.0308;18306 P000.0309;22409 P000.0310;19264 P000.0\
    311;23091 P000.0312;25709 P001.0364;26253 P000.0314;26344 P000.0315;27159 P000.0316;24587 P000\
    .0317;24970 P000.0318;25001 R003.1116;27360 R003.1117;27594 P001.0321;27912 P001.0322;28625 P0\
    01.0323;29310 P001.0324;27660 P001.0325;28737 P001.0326;27993 P001.0327;29444 P001.0328;29791 \
    P001.0329;29976 P001.0330;30049 P001.0331;30225 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05609 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1755743) 67108864, degreeTerms% "05609 1;05\
    614 -1;16928 -1;17154 -1;18656 -1;18769 -1;19003 -1;19176 -1;22936 -1;23047 -1;22239 -1;22\
    409 -1;22970 -1;23091 -1;26132 -1;26253 -1;27081 -1;27159 -1;24883 -1;24970 -1;27322 -1;27\
    360 -1;27808 -1;27912 -1;29232 -1;29310 -1;28671 -1;28737 -1;29366 -1;29444 -1;29930 -1;29\
    976 -1;30134 -1;30225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05614 P000.0025;16928 P001.0365;17154 P000.0302;18656 P001.0334;18769 P000.0304;19003 P001.033\
    5;19176 P000.0306;22936 P001.0336;23047 P000.0308;22239 P001.0337;22409 P000.0310;22970 P001.0\
    338;23091 P000.0312;26132 P001.0339;26253 P000.0314;27081 P001.0340;27159 P000.0316;24883 P001\
    .0366;24970 P000.0318;27322 P001.0342;27360 R003.1117;27808 R003.1108;27912 P001.0322;29232 P0\
    01.0344;29310 P001.0324;28671 P001.0345;28737 P001.0326;29366 P001.0346;29444 P001.0328;29930 \
    P001.0347;29976 P001.0330;30134 P001.0348;30225 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05609 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3237775) 67108864, degreeTerms% "05609 1;05\
    613 -1;16945 -1;17177 -1;18656 -1;18769 -1;22202 -1;22378 -1;22936 -1;23047 -1;19104 -1;19\
    264 -1;22970 -1;23091 -1;26288 -1;26344 -1;27081 -1;27159 -1;24907 -1;25001 -1;27322 -1;27\
    360 -1;28559 -1;28625 -1;29232 -1;29310 -1;27940 -1;27993 -1;29366 -1;29444 -1;30006 -1;30\
    049 -1;30134 -1;30225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05613 P000.0025;16945 P001.0349;17177 P000.0303;18656 P001.0334;18769 P000.0304;22202 P001.035\
    0;22378 P000.0307;22936 P001.0336;23047 P000.0308;19104 P001.0351;19264 P000.0311;22970 P001.0\
    338;23091 P000.0312;26288 P001.0352;26344 P000.0315;27081 P001.0340;27159 P000.0316;24907 P001\
    .0353;25001 R003.1116;27322 P001.0342;27360 R003.1117;28559 P001.0354;28625 P001.0323;29232 P0\
    01.0344;29310 P001.0324;27940 P001.0355;27993 P001.0327;29366 P001.0346;29444 P001.0328;30006 \
    P001.0356;30049 P001.0331;30134 P001.0348;30225 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05609 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (957621) 33554432, degreeTerms% "05609 1;0561\
    2 -1;18036 -1;18264 -1;19003 -1;19176 -1;22202 -1;22378 -1;22936 -1;23047 -1;25650 -1;2570\
    9 -1;26132 -1;26253 -1;26288 -1;26344 -1;27081 -1;27159 -1;27494 -1;27594 -1;27808 -1;2791\
    2 -1;28559 -1;28625 -1;29232 -1;29310 -1;29725 -1;29791 -1;29930 -1;29976 -1;30006 -1;3004\
    9 -1;30134 -1;30225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05612 P000.0025;18036 P001.0357;18264 P000.0305;19003 P001.0335;19176 P000.0306;22202 P001.035\
    0;22378 P000.0307;22936 P001.0336;23047 P000.0308;25650 P001.0358;25709 P001.0364;26132 P001.0\
    339;26253 P000.0314;26288 P001.0352;26344 P000.0315;27081 P001.0340;27159 P000.0316;27494 P001\
    .0359;27594 P001.0321;27808 R003.1108;27912 P001.0322;28559 P001.0354;28625 P001.0323;29232 P0\
    01.0344;29310 P001.0324;29725 P001.0360;29791 P001.0329;29930 P001.0347;29976 P001.0330;30006 \
    P001.0356;30049 P001.0331;30134 P001.0348;30225 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05609 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (2576523) 67108864, degreeTerms% "05609 1;05611 -\
    1;18090 -1;18306 -1;22239 -1;22409 -1;19104 -1;19264 -1;22970 -1;23091 -1;25650 -1;25709 -1;26\
    132 -1;26253 -1;26288 -1;26344 -1;27081 -1;27159 -1;27615 -1;27660 -1;28671 -1;28737 -1;27940 \
    -1;27993 -1;29366 -1;29444 -1;29725 -1;29791 -1;29930 -1;29976 -1;30006 -1;30049 -1;30134 -1;3\
    0225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05611 P000.0025;18090 P001.0361;18306 P000.0309;22239 P001.0337;22409 P000.0310;19104 P001.035\
    1;19264 P000.0311;22970 P001.0338;23091 P000.0312;25650 P001.0358;25709 P001.0364;26132 P001.0\
    339;26253 P000.0314;26288 P001.0352;26344 P000.0315;27081 P001.0340;27159 P000.0316;27615 P001\
    .0362;27660 P001.0325;28671 P001.0345;28737 P001.0326;27940 P001.0355;27993 P001.0327;29366 P0\
    01.0346;29444 P001.0328;29725 P001.0360;29791 P001.0329;29930 P001.0347;29976 P001.0330;30006 \
    P001.0356;30049 P001.0331;30134 P001.0348;30225 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05609 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-16345) 2097152, degreeTerms% "05609 1;0561\
    0 -1;24504 -1;24587 -1;24883 -1;24970 -1;24907 -1;25001 -1;27322 -1;27360 -1;27494 -1;2759\
    4 -1;27808 -1;27912 -1;28559 -1;28625 -1;29232 -1;29310 -1;27615 -1;27660 -1;28671 -1;2873\
    7 -1;27940 -1;27993 -1;29366 -1;29444 -1;29725 -1;29791 -1;29930 -1;29976 -1;30006 -1;3004\
    9 -1;30134 -1;30225 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05610 P000.0025;24504 P001.0363;24587 P000.0317;24883 P001.0366;24970 P000.0318;24907 P001.035\
    3;25001 R003.1116;27322 P001.0342;27360 R003.1117;27494 P001.0359;27594 P001.0321;27808 R003.1\
    108;27912 P001.0322;28559 P001.0354;28625 P001.0323;29232 P001.0344;29310 P001.0324;27615 P001\
    .0362;27660 P001.0325;28671 P001.0345;28737 P001.0326;27940 P001.0355;27993 P001.0327;29366 P0\
    01.0346;29444 P001.0328;29725 P001.0360;29791 P001.0329;29930 P001.0347;29976 P001.0330;30006 \
    P001.0356;30049 P001.0331;30134 P001.0348;30225 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05616 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (426541) 67108864, degreeTerms% "05616 1;0562\
    2 -1;16365 -1;17155 -1;17186 -1;18770 -1;18268 -1;19177 -1;22380 -1;23048 -1;18328 -1;2241\
    9 -1;19280 -1;23100 -1;25713 -1;26254 -1;26354 -1;27160 -1;24570 -1;24958 -1;24996 -1;2735\
    3 -1;27582 -1;27898 -1;28626 -1;29311 -1;27669 -1;28747 -1;28003 -1;29455 -1;29792 -1;2997\
    7 -1;30058 -1;30226 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05622 P000.0025;16365 P000.0301;17155 P000.0302;17186 P000.0303;18770 P000.0304;18268 R003.110\
    7;19177 P000.0306;22380 P000.0307;23048 P000.0308;18328 P000.0309;22419 P000.0310;19280 P000.0\
    311;23100 P000.0312;25713 P000.0313;26254 P000.0314;26354 P000.0315;27160 P000.0316;24570 P000\
    .0317;24958 P000.0318;24996 P000.0319;27353 P001.0320;27582 P001.0321;27898 P001.0322;28626 P0\
    01.0323;29311 P001.0324;27669 P001.0325;28747 P001.0326;28003 P001.0327;29455 P001.0328;29792 \
    P001.0329;29977 P001.0330;30058 P001.0331;30226 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05616 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (3112327) 67108864, degreeTerms% "05616 1;05\
    621 -1;16929 -1;17155 -1;18657 -1;18770 -1;19004 -1;19177 -1;22937 -1;23048 -1;22250 -1;22\
    419 -1;22982 -1;23100 -1;26133 -1;26254 -1;27082 -1;27160 -1;24873 -1;24958 -1;27309 -1;27\
    353 -1;27797 -1;27898 -1;29233 -1;29311 -1;28681 -1;28747 -1;29377 -1;29455 -1;29931 -1;29\
    977 -1;30135 -1;30226 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05621 P000.0025;16929 P001.0365;17155 P000.0302;18657 P001.0334;18770 P000.0304;19004 P001.033\
    5;19177 P000.0306;22937 P001.0336;23048 P000.0308;22250 P001.0337;22419 P000.0310;22982 P001.0\
    338;23100 P000.0312;26133 P001.0339;26254 P000.0314;27082 P001.0340;27160 P000.0316;24873 P001\
    .0366;24958 P000.0318;27309 P001.0342;27353 P001.0320;27797 R003.1108;27898 P001.0322;29233 P0\
    01.0344;29311 P001.0324;28681 P001.0345;28747 P001.0326;29377 P001.0346;29455 P001.0328;29931 \
    P001.0347;29977 P001.0330;30135 P001.0348;30226 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05616 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-344357) 16777216, degreeTerms% "05616 1;05\
    620 -1;16954 -1;17186 -1;18657 -1;18770 -1;22205 -1;22380 -1;22937 -1;23048 -1;19122 -1;19\
    280 -1;22982 -1;23100 -1;26298 -1;26354 -1;27082 -1;27160 -1;24895 -1;24996 -1;27309 -1;27\
    353 -1;28560 -1;28626 -1;29233 -1;29311 -1;27944 -1;28003 -1;29377 -1;29455 -1;30015 -1;30\
    058 -1;30135 -1;30226 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05620 P000.0025;16954 P001.0349;17186 P000.0303;18657 P001.0334;18770 P000.0304;22205 P001.035\
    0;22380 P000.0307;22937 P001.0336;23048 P000.0308;19122 P001.0351;19280 P000.0311;22982 P001.0\
    338;23100 P000.0312;26298 P001.0352;26354 P000.0315;27082 P001.0340;27160 P000.0316;24895 P001\
    .0353;24996 P000.0319;27309 P001.0342;27353 P001.0320;28560 P001.0354;28626 P001.0323;29233 P0\
    01.0344;29311 P001.0324;27944 P001.0355;28003 P001.0327;29377 P001.0346;29455 P001.0328;30015 \
    P001.0356;30058 P001.0331;30135 P001.0348;30226 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05616 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1069651) 16777216, degreeTerms% "05616 1;0\
    5619 -1;18040 -1;18268 -1;19004 -1;19177 -1;22205 -1;22380 -1;22937 -1;23048 -1;25655 -1;2\
    5713 -1;26133 -1;26254 -1;26298 -1;26354 -1;27082 -1;27160 -1;27482 -1;27582 -1;27797 -1;2\
    7898 -1;28560 -1;28626 -1;29233 -1;29311 -1;29726 -1;29792 -1;29931 -1;29977 -1;30015 -1;3\
    0058 -1;30135 -1;30226 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05619 P000.0025;18040 P001.0357;18268 R003.1107;19004 P001.0335;19177 P000.0306;22205 P001.035\
    0;22380 P000.0307;22937 P001.0336;23048 P000.0308;25655 R003.1111;25713 P000.0313;26133 P001.0\
    339;26254 P000.0314;26298 P001.0352;26354 P000.0315;27082 P001.0340;27160 P000.0316;27482 P001\
    .0359;27582 P001.0321;27797 R003.1108;27898 P001.0322;28560 P001.0354;28626 P001.0323;29233 P0\
    01.0344;29311 P001.0324;29726 P001.0360;29792 P001.0329;29931 P001.0347;29977 P001.0330;30015 \
    P001.0356;30058 P001.0331;30135 P001.0348;30226 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05616 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-881959) 16777216, degreeTerms% "05616 1;05\
    618 -1;18104 -1;18328 -1;22250 -1;22419 -1;19122 -1;19280 -1;22982 -1;23100 -1;25655 -1;25\
    713 -1;26133 -1;26254 -1;26298 -1;26354 -1;27082 -1;27160 -1;27619 -1;27669 -1;28681 -1;28\
    747 -1;27944 -1;28003 -1;29377 -1;29455 -1;29726 -1;29792 -1;29931 -1;29977 -1;30015 -1;30\
    058 -1;30135 -1;30226 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05618 P000.0025;18104 P001.0361;18328 P000.0309;22250 P001.0337;22419 P000.0310;19122 P001.035\
    1;19280 P000.0311;22982 P001.0338;23100 P000.0312;25655 R003.1111;25713 P000.0313;26133 P001.0\
    339;26254 P000.0314;26298 P001.0352;26354 P000.0315;27082 P001.0340;27160 P000.0316;27619 P001\
    .0362;27669 P001.0325;28681 P001.0345;28747 P001.0326;27944 P001.0355;28003 P001.0327;29377 P0\
    01.0346;29455 P001.0328;29726 P001.0360;29792 P001.0329;29931 P001.0347;29977 P001.0330;30015 \
    P001.0356;30058 P001.0331;30135 P001.0348;30226 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05616 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (404157) 67108864, degreeTerms% "05616 1;05617 -\
    1;24488 -1;24570 -1;24873 -1;24958 -1;24895 -1;24996 -1;27309 -1;27353 -1;27482 -1;27582 -1;27\
    797 -1;27898 -1;28560 -1;28626 -1;29233 -1;29311 -1;27619 -1;27669 -1;28681 -1;28747 -1;27944 \
    -1;28003 -1;29377 -1;29455 -1;29726 -1;29792 -1;29931 -1;29977 -1;30015 -1;30058 -1;30135 -1;3\
    0226 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05617 P000.0025;24488 P001.0363;24570 P000.0317;24873 P001.0366;24958 P000.0318;24895 P001.035\
    3;24996 P000.0319;27309 P001.0342;27353 P001.0320;27482 P001.0359;27582 P001.0321;27797 R003.1\
    108;27898 P001.0322;28560 P001.0354;28626 P001.0323;29233 P001.0344;29311 P001.0324;27619 P001\
    .0362;27669 P001.0325;28681 P001.0345;28747 P001.0326;27944 P001.0355;28003 P001.0327;29377 P0\
    01.0346;29455 P001.0328;29726 P001.0360;29792 P001.0329;29931 P001.0347;29977 P001.0330;30015 \
    P001.0356;30058 P001.0331;30135 P001.0348;30226 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05623 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-213693) 8388608, degreeTerms% "05623 1;05629 -\
    1;16367 -1;17156 -1;17187 -1;18771 -1;18269 -1;19179 -1;22381 -1;23050 -1;18331 -1;22420 -1;19\
    281 -1;23101 -1;25715 -1;26256 -1;26358 -1;27165 -1;24574 -1;24961 -1;24999 -1;27356 -1;27584 \
    -1;27901 -1;28630 -1;29316 -1;27672 -1;28751 -1;28007 -1;29460 -1;29796 -1;29979 -1;30060 -1;3\
    0227 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05629 P000.0025;16367 P000.0301;17156 P000.0302;17187 P000.0303;18771 P000.0304;18269 R003.110\
    7;19179 P000.0306;22381 P000.0307;23050 P000.0308;18331 P000.0309;22420 P000.0310;19281 P000.0\
    311;23101 P000.0312;25715 P000.0313;26256 P000.0314;26358 P000.0315;27165 P000.0316;24574 P000\
    .0317;24961 P000.0318;24999 P000.0319;27356 P001.0320;27584 P001.0321;27901 P001.0322;28630 P0\
    01.0323;29316 P001.0324;27672 P001.0325;28751 P001.0326;28007 P001.0327;29460 P001.0328;29796 \
    P001.0329;29979 P001.0330;30060 P001.0331;30227 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05984


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05623 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-387581) 16777216, degreeTerms% "05623 1;05628 -\
    1;16922 -1;17156 -1;18658 -1;18771 -1;19005 -1;19179 -1;22938 -1;23050 -1;22251 -1;22420 -1;22\
    983 -1;23101 -1;26135 -1;26256 -1;27087 -1;27165 -1;24876 -1;24961 -1;27312 -1;27356 -1;27799 \
    -1;27901 -1;29238 -1;29316 -1;28685 -1;28751 -1;29382 -1;29460 -1;29933 -1;29979 -1;30136 -1;3\
    0227 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05628 P000.0025;16922 P001.0333;17156 P000.0302;18658 P001.0334;18771 P000.0304;19005 P001.033\
    5;19179 P000.0306;22938 P001.0336;23050 P000.0308;22251 P001.0337;22420 P000.0310;22983 P001.0\
    338;23101 P000.0312;26135 P001.0339;26256 P000.0314;27087 P001.0340;27165 P000.0316;24876 P001\
    .0366;24961 P000.0318;27312 P001.0342;27356 P001.0320;27799 R003.1108;27901 P001.0322;29238 P0\
    01.0344;29316 P001.0324;28685 P001.0345;28751 P001.0326;29382 P001.0346;29460 P001.0328;29933 \
    P001.0347;29979 P001.0330;30136 P001.0348;30227 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05623 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4720745) 67108864, degreeTerms% "05623 1;05\
    627 -1;16955 -1;17187 -1;18658 -1;18771 -1;22206 -1;22381 -1;22938 -1;23050 -1;19123 -1;19\
    281 -1;22983 -1;23101 -1;26300 -1;26358 -1;27087 -1;27165 -1;24898 -1;24999 -1;27312 -1;27\
    356 -1;28564 -1;28630 -1;29238 -1;29316 -1;27947 -1;28007 -1;29382 -1;29460 -1;30017 -1;30\
    060 -1;30136 -1;30227 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05627 P000.0025;16955 P001.0349;17187 P000.0303;18658 P001.0334;18771 P000.0304;22206 P001.035\
    0;22381 P000.0307;22938 P001.0336;23050 P000.0308;19123 P001.0351;19281 P000.0311;22983 P001.0\
    338;23101 P000.0312;26300 P001.0352;26358 P000.0315;27087 P001.0340;27165 P000.0316;24898 P001\
    .0353;24999 P000.0319;27312 P001.0342;27356 P001.0320;28564 P001.0354;28630 P001.0323;29238 P0\
    01.0344;29316 P001.0324;27947 P001.0355;28007 P001.0327;29382 P001.0346;29460 P001.0328;30017 \
    P001.0356;30060 P001.0331;30136 P001.0348;30227 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05623 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-6358347) 33554432, degreeTerms% "05623 1;05\
    626 -1;18043 -1;18269 -1;19005 -1;19179 -1;22206 -1;22381 -1;22938 -1;23050 -1;25658 -1;25\
    715 -1;26135 -1;26256 -1;26300 -1;26358 -1;27087 -1;27165 -1;27484 -1;27584 -1;27799 -1;27\
    901 -1;28564 -1;28630 -1;29238 -1;29316 -1;29730 -1;29796 -1;29933 -1;29979 -1;30017 -1;30\
    060 -1;30136 -1;30227 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05626 P000.0025;18043 P001.0357;18269 R003.1107;19005 P001.0335;19179 P000.0306;22206 P001.035\
    0;22381 P000.0307;22938 P001.0336;23050 P000.0308;25658 R003.1111;25715 P000.0313;26135 P001.0\
    339;26256 P000.0314;26300 P001.0352;26358 P000.0315;27087 P001.0340;27165 P000.0316;27484 P001\
    .0359;27584 P001.0321;27799 R003.1108;27901 P001.0322;28564 P001.0354;28630 P001.0323;29238 P0\
    01.0344;29316 P001.0324;29730 P001.0360;29796 P001.0329;29933 P001.0347;29979 P001.0330;30017 \
    P001.0356;30060 P001.0331;30136 P001.0348;30227 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05623 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-7972733) 67108864, degreeTerms% "05623 1;05\
    625 -1;18107 -1;18331 -1;22251 -1;22420 -1;19123 -1;19281 -1;22983 -1;23101 -1;25658 -1;25\
    715 -1;26135 -1;26256 -1;26300 -1;26358 -1;27087 -1;27165 -1;27621 -1;27672 -1;28685 -1;28\
    751 -1;27947 -1;28007 -1;29382 -1;29460 -1;29730 -1;29796 -1;29933 -1;29979 -1;30017 -1;30\
    060 -1;30136 -1;30227 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05625 P000.0025;18107 P001.0361;18331 P000.0309;22251 P001.0337;22420 P000.0310;19123 P001.035\
    1;19281 P000.0311;22983 P001.0338;23101 P000.0312;25658 R003.1111;25715 P000.0313;26135 P001.0\
    339;26256 P000.0314;26300 P001.0352;26358 P000.0315;27087 P001.0340;27165 P000.0316;27621 P001\
    .0362;27672 P001.0325;28685 P001.0345;28751 P001.0326;27947 P001.0355;28007 P001.0327;29382 P0\
    01.0346;29460 P001.0328;29730 P001.0360;29796 P001.0329;29933 P001.0347;29979 P001.0330;30017 \
    P001.0356;30060 P001.0331;30136 P001.0348;30227 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05623 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4932589) 67108864, degreeTerms% "05623 1;05\
    624 -1;24491 -1;24574 -1;24876 -1;24961 -1;24898 -1;24999 -1;27312 -1;27356 -1;27484 -1;27\
    584 -1;27799 -1;27901 -1;28564 -1;28630 -1;29238 -1;29316 -1;27621 -1;27672 -1;28685 -1;28\
    751 -1;27947 -1;28007 -1;29382 -1;29460 -1;29730 -1;29796 -1;29933 -1;29979 -1;30017 -1;30\
    060 -1;30136 -1;30227 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05624 P000.0025;24491 P001.0363;24574 P000.0317;24876 P001.0366;24961 P000.0318;24898 P001.035\
    3;24999 P000.0319;27312 P001.0342;27356 P001.0320;27484 P001.0359;27584 P001.0321;27799 R003.1\
    108;27901 P001.0322;28564 P001.0354;28630 P001.0323;29238 P001.0344;29316 P001.0324;27621 P001\
    .0362;27672 P001.0325;28685 P001.0345;28751 P001.0326;27947 P001.0355;28007 P001.0327;29382 P0\
    01.0346;29460 P001.0328;29730 P001.0360;29796 P001.0329;29933 P001.0347;29979 P001.0330;30017 \
    P001.0356;30060 P001.0331;30136 P001.0348;30227 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05630 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1865263) 67108864, degreeTerms% "05630 1;05\
    636 -1;16368 -1;17157 -1;17189 -1;18773 -1;18270 -1;19180 -1;22382 -1;23051 -1;18329 -1;22\
    422 -1;19283 -1;23104 -1;25714 -1;26257 -1;26360 -1;27166 -1;24575 -1;24962 -1;25002 -1;27\
    357 -1;27585 -1;27902 -1;28631 -1;29317 -1;27674 -1;28753 -1;28009 -1;29462 -1;29797 -1;29\
    980 -1;30062 -1;30228 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05636 P000.0025;16368 P000.0301;17157 P000.0302;17189 P000.0303;18773 P000.0304;18270 R003.110\
    7;19180 P000.0306;22382 P000.0307;23051 P000.0308;18329 P000.0309;22422 P000.0310;19283 P000.0\
    311;23104 P000.0312;25714 P000.0313;26257 P000.0314;26360 P000.0315;27166 P000.0316;24575 P000\
    .0317;24962 P000.0318;25002 P000.0319;27357 P001.0320;27585 P001.0321;27902 P001.0322;28631 P0\
    01.0323;29317 P001.0324;27674 P001.0325;28753 P001.0326;28009 P001.0327;29462 P001.0328;29797 \
    P001.0329;29980 P001.0330;30062 P001.0331;30228 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05630 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (302599) 16777216, degreeTerms% "05630 1;0563\
    5 -1;16927 -1;17157 -1;18660 -1;18773 -1;19006 -1;19180 -1;22939 -1;23051 -1;22253 -1;2242\
    2 -1;22987 -1;23104 -1;26136 -1;26257 -1;27088 -1;27166 -1;24878 -1;24962 -1;27314 -1;2735\
    7 -1;27800 -1;27902 -1;29239 -1;29317 -1;28687 -1;28753 -1;29384 -1;29462 -1;29934 -1;2998\
    0 -1;30137 -1;30228 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05635 P000.0025;16927 P001.0333;17157 P000.0302;18660 P001.0334;18773 P000.0304;19006 P001.033\
    5;19180 P000.0306;22939 P001.0336;23051 P000.0308;22253 P001.0337;22422 P000.0310;22987 P001.0\
    338;23104 P000.0312;26136 P001.0339;26257 P000.0314;27088 P001.0340;27166 P000.0316;24878 P001\
    .0366;24962 P000.0318;27314 P001.0342;27357 P001.0320;27800 R003.1108;27902 P001.0322;29239 P0\
    01.0344;29317 P001.0324;28687 P001.0345;28753 P001.0326;29384 P001.0346;29462 P001.0328;29934 \
    P001.0347;29980 P001.0330;30137 P001.0348;30228 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05630 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-66809) 16777216, degreeTerms% "05630 1;0563\
    4 -1;16958 -1;17189 -1;18660 -1;18773 -1;22207 -1;22382 -1;22939 -1;23051 -1;19126 -1;1928\
    3 -1;22987 -1;23104 -1;26302 -1;26360 -1;27088 -1;27166 -1;24901 -1;25002 -1;27314 -1;2735\
    7 -1;28565 -1;28631 -1;29239 -1;29317 -1;27951 -1;28009 -1;29384 -1;29462 -1;30019 -1;3006\
    2 -1;30137 -1;30228 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05634 P000.0025;16958 P001.0349;17189 P000.0303;18660 P001.0334;18773 P000.0304;22207 P001.035\
    0;22382 P000.0307;22939 P001.0336;23051 P000.0308;19126 P001.0351;19283 P000.0311;22987 P001.0\
    338;23104 P000.0312;26302 P001.0352;26360 P000.0315;27088 P001.0340;27166 P000.0316;24901 P001\
    .0353;25002 P000.0319;27314 P001.0342;27357 P001.0320;28565 P001.0354;28631 P001.0323;29239 P0\
    01.0344;29317 P001.0324;27951 P001.0355;28009 P001.0327;29384 P001.0346;29462 P001.0328;30019 \
    P001.0356;30062 P001.0331;30137 P001.0348;30228 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05630 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-300749) 16777216, degreeTerms% "05630 1;05633 -\
    1;18044 -1;18270 -1;19006 -1;19180 -1;22207 -1;22382 -1;22939 -1;23051 -1;25657 -1;25714 -1;26\
    136 -1;26257 -1;26302 -1;26360 -1;27088 -1;27166 -1;27485 -1;27585 -1;27800 -1;27902 -1;28565 \
    -1;28631 -1;29239 -1;29317 -1;29731 -1;29797 -1;29934 -1;29980 -1;30019 -1;30062 -1;30137 -1;3\
    0228 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05633 P000.0025;18044 P001.0357;18270 R003.1107;19006 P001.0335;19180 P000.0306;22207 P001.035\
    0;22382 P000.0307;22939 P001.0336;23051 P000.0308;25657 R003.1111;25714 P000.0313;26136 P001.0\
    339;26257 P000.0314;26302 P001.0352;26360 P000.0315;27088 P001.0340;27166 P000.0316;27485 P001\
    .0359;27585 P001.0321;27800 R003.1108;27902 P001.0322;28565 P001.0354;28631 P001.0323;29239 P0\
    01.0344;29317 P001.0324;29731 P001.0360;29797 P001.0329;29934 P001.0347;29980 P001.0330;30019 \
    P001.0356;30062 P001.0331;30137 P001.0348;30228 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05630 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3961989) 67108864, degreeTerms% "05630 1;05\
    632 -1;18105 -1;18329 -1;22253 -1;22422 -1;19126 -1;19283 -1;22987 -1;23104 -1;25657 -1;25\
    714 -1;26136 -1;26257 -1;26302 -1;26360 -1;27088 -1;27166 -1;27625 -1;27674 -1;28687 -1;28\
    753 -1;27951 -1;28009 -1;29384 -1;29462 -1;29731 -1;29797 -1;29934 -1;29980 -1;30019 -1;30\
    062 -1;30137 -1;30228 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05632 P000.0025;18105 P001.0361;18329 P000.0309;22253 P001.0337;22422 P000.0310;19126 P001.035\
    1;19283 P000.0311;22987 P001.0338;23104 P000.0312;25657 R003.1111;25714 P000.0313;26136 P001.0\
    339;26257 P000.0314;26302 P001.0352;26360 P000.0315;27088 P001.0340;27166 P000.0316;27625 P001\
    .0362;27674 P001.0325;28687 P001.0345;28753 P001.0326;27951 P001.0355;28009 P001.0327;29384 P0\
    01.0346;29462 P001.0328;29731 P001.0360;29797 P001.0329;29934 P001.0347;29980 P001.0330;30019 \
    P001.0356;30062 P001.0331;30137 P001.0348;30228 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05630 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2621383) 67108864, degreeTerms% "05630 1;0\
    5631 -1;24492 -1;24575 -1;24878 -1;24962 -1;24901 -1;25002 -1;27314 -1;27357 -1;27485 -1;2\
    7585 -1;27800 -1;27902 -1;28565 -1;28631 -1;29239 -1;29317 -1;27625 -1;27674 -1;28687 -1;2\
    8753 -1;27951 -1;28009 -1;29384 -1;29462 -1;29731 -1;29797 -1;29934 -1;29980 -1;30019 -1;3\
    0062 -1;30137 -1;30228 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05631 P000.0025;24492 P001.0363;24575 P000.0317;24878 P001.0366;24962 P000.0318;24901 P001.035\
    3;25002 P000.0319;27314 P001.0342;27357 P001.0320;27485 P001.0359;27585 P001.0321;27800 R003.1\
    108;27902 P001.0322;28565 P001.0354;28631 P001.0323;29239 P001.0344;29317 P001.0324;27625 P001\
    .0362;27674 P001.0325;28687 P001.0345;28753 P001.0326;27951 P001.0355;28009 P001.0327;29384 P0\
    01.0346;29462 P001.0328;29731 P001.0360;29797 P001.0329;29934 P001.0347;29980 P001.0330;30019 \
    P001.0356;30062 P001.0331;30137 P001.0348;30228 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05637 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2457657) 67108864, degreeTerms% "05637 1;0\
    5643 -1;16369 -1;17158 -1;17188 -1;18775 -1;18269 -1;19182 -1;22383 -1;23054 -1;18332 -1;2\
    2421 -1;19282 -1;23102 -1;25715 -1;26260 -1;26359 -1;27167 -1;24576 -1;24964 -1;25001 -1;2\
    7360 -1;27588 -1;27905 -1;28632 -1;29318 -1;27673 -1;28752 -1;28008 -1;29461 -1;29798 -1;2\
    9981 -1;30061 -1;30229 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05643 P000.0025;16369 P000.0301;17158 P000.0302;17188 P000.0303;18775 P000.0304;18269 P000.030\
    5;19182 P000.0306;22383 P000.0307;23054 P000.0308;18332 P000.0309;22421 P000.0310;19282 P000.0\
    311;23102 P000.0312;25715 P001.0364;26260 P000.0314;26359 P000.0315;27167 P000.0316;24576 P000\
    .0317;24964 P000.0318;25001 P000.0319;27360 P001.0320;27588 P001.0321;27905 P001.0322;28632 P0\
    01.0323;29318 P001.0324;27673 P001.0325;28752 P001.0326;28008 P001.0327;29461 P001.0328;29798 \
    P001.0329;29981 P001.0330;30061 P001.0331;30229 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05637 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (370411) 4194304, degreeTerms% "05637 1;0564\
    2 -1;16931 -1;17158 -1;18662 -1;18775 -1;19007 -1;19182 -1;22941 -1;23054 -1;22252 -1;2242\
    1 -1;22985 -1;23102 -1;26139 -1;26260 -1;27089 -1;27167 -1;24879 -1;24964 -1;27316 -1;2736\
    0 -1;27803 -1;27905 -1;29240 -1;29318 -1;28686 -1;28752 -1;29383 -1;29461 -1;29935 -1;2998\
    1 -1;30138 -1;30229 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05642 P000.0025;16931 P001.0365;17158 P000.0302;18662 P001.0334;18775 P000.0304;19007 P001.033\
    5;19182 P000.0306;22941 P001.0336;23054 P000.0308;22252 P001.0337;22421 P000.0310;22985 P001.0\
    338;23102 P000.0312;26139 P001.0339;26260 P000.0314;27089 P001.0340;27167 P000.0316;24879 P001\
    .0366;24964 P000.0318;27316 P001.0342;27360 P001.0320;27803 R003.1108;27905 P001.0322;29240 P0\
    01.0344;29318 P001.0324;28686 P001.0345;28752 P001.0326;29383 P001.0346;29461 P001.0328;29935 \
    P001.0347;29981 P001.0330;30138 P001.0348;30229 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05637 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3228819) 33554432, degreeTerms% "05637 1;0\
    5641 -1;16956 -1;17188 -1;18662 -1;18775 -1;22208 -1;22383 -1;22941 -1;23054 -1;19125 -1;1\
    9282 -1;22985 -1;23102 -1;26301 -1;26359 -1;27089 -1;27167 -1;24900 -1;25001 -1;27316 -1;2\
    7360 -1;28566 -1;28632 -1;29240 -1;29318 -1;27948 -1;28008 -1;29383 -1;29461 -1;30018 -1;3\
    0061 -1;30138 -1;30229 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05641 P000.0025;16956 P001.0349;17188 P000.0303;18662 P001.0334;18775 P000.0304;22208 P001.035\
    0;22383 P000.0307;22941 P001.0336;23054 P000.0308;19125 P001.0351;19282 P000.0311;22985 P001.0\
    338;23102 P000.0312;26301 P001.0352;26359 P000.0315;27089 P001.0340;27167 P000.0316;24900 P001\
    .0353;25001 P000.0319;27316 P001.0342;27360 P001.0320;28566 P001.0354;28632 P001.0323;29240 P0\
    01.0344;29318 P001.0324;27948 P001.0355;28008 P001.0327;29383 P001.0346;29461 P001.0328;30018 \
    P001.0356;30061 P001.0331;30138 P001.0348;30229 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05637 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-6729349) 33554432, degreeTerms% "05637 1;0\
    5640 -1;18041 -1;18269 -1;19007 -1;19182 -1;22208 -1;22383 -1;22941 -1;23054 -1;25656 -1;2\
    5715 -1;26139 -1;26260 -1;26301 -1;26359 -1;27089 -1;27167 -1;27488 -1;27588 -1;27803 -1;2\
    7905 -1;28566 -1;28632 -1;29240 -1;29318 -1;29732 -1;29798 -1;29935 -1;29981 -1;30018 -1;3\
    0061 -1;30138 -1;30229 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05640 P000.0025;18041 P001.0357;18269 P000.0305;19007 P001.0335;19182 P000.0306;22208 P001.035\
    0;22383 P000.0307;22941 P001.0336;23054 P000.0308;25656 P001.0358;25715 P001.0364;26139 P001.0\
    339;26260 P000.0314;26301 P001.0352;26359 P000.0315;27089 P001.0340;27167 P000.0316;27488 P001\
    .0359;27588 P001.0321;27803 R003.1108;27905 P001.0322;28566 P001.0354;28632 P001.0323;29240 P0\
    01.0344;29318 P001.0324;29732 P001.0360;29798 P001.0329;29935 P001.0347;29981 P001.0330;30018 \
    P001.0356;30061 P001.0331;30138 P001.0348;30229 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05637 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-12956811) 67108864, degreeTerms% "05637 1;\
    05639 -1;18108 -1;18332 -1;22252 -1;22421 -1;19125 -1;19282 -1;22985 -1;23102 -1;25656 -1;\
    25715 -1;26139 -1;26260 -1;26301 -1;26359 -1;27089 -1;27167 -1;27622 -1;27673 -1;28686 -1;\
    28752 -1;27948 -1;28008 -1;29383 -1;29461 -1;29732 -1;29798 -1;29935 -1;29981 -1;30018 -1;\
    30061 -1;30138 -1;30229 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05639 P000.0025;18108 P001.0361;18332 P000.0309;22252 P001.0337;22421 P000.0310;19125 P001.035\
    1;19282 P000.0311;22985 P001.0338;23102 P000.0312;25656 P001.0358;25715 P001.0364;26139 P001.0\
    339;26260 P000.0314;26301 P001.0352;26359 P000.0315;27089 P001.0340;27167 P000.0316;27622 P001\
    .0362;27673 P001.0325;28686 P001.0345;28752 P001.0326;27948 P001.0355;28008 P001.0327;29383 P0\
    01.0346;29461 P001.0328;29732 P001.0360;29798 P001.0329;29935 P001.0347;29981 P001.0330;30018 \
    P001.0356;30061 P001.0331;30138 P001.0348;30229 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06000


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05637 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1313313) 67108864, degreeTerms% "05637 1;05638 -\
    1;24493 -1;24576 -1;24879 -1;24964 -1;24900 -1;25001 -1;27316 -1;27360 -1;27488 -1;27588 -1;27\
    803 -1;27905 -1;28566 -1;28632 -1;29240 -1;29318 -1;27622 -1;27673 -1;28686 -1;28752 -1;27948 \
    -1;28008 -1;29383 -1;29461 -1;29732 -1;29798 -1;29935 -1;29981 -1;30018 -1;30061 -1;30138 -1;3\
    0229 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05638 P000.0025;24493 P001.0363;24576 P000.0317;24879 P001.0366;24964 P000.0318;24900 P001.035\
    3;25001 P000.0319;27316 P001.0342;27360 P001.0320;27488 P001.0359;27588 P001.0321;27803 R003.1\
    108;27905 P001.0322;28566 P001.0354;28632 P001.0323;29240 P001.0344;29318 P001.0324;27622 P001\
    .0362;27673 P001.0325;28686 P001.0345;28752 P001.0326;27948 P001.0355;28008 P001.0327;29383 P0\
    01.0346;29461 P001.0328;29732 P001.0360;29798 P001.0329;29935 P001.0347;29981 P001.0330;30018 \
    P001.0356;30061 P001.0331;30138 P001.0348;30229 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02630 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1429767) 33554432, degreeTerms% "02630 1;02634 \
    -1;05650 -1;07652 -1;07827 -1;10627 -1;09712 -1;10535 -1;12965 -1;13727 -1;10036 -1;13108 -1;1\
    1202 -1;13971 -1;13570 -1;13936 -1;14861 -1;15073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02634 P000.0000;05650 P000.0029;07652 P000.0026;09712 P000.0030;10535 P000.0028;07827 P000.000\
    3;10627 P000.0004;12965 P000.0007;13727 P000.0008;10036 P000.0019;13108 P000.0020;13570 P000.0\
    023;13936 P000.0300;11202 P000.0011;13971 P000.0012;14861 P000.0031;15073 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02630 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2327391) 67108864, degreeTerms% "02630 1;02639 \
    -1;05544 -1;07652 -1;09616 -1;10627 -1;07785 -1;10535 -1;12879 -1;13727 -1;09907 -1;13108 -1;1\
    3463 -1;13971 -1;11172 -1;13936 -1;14829 -1;15073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02639 P000.0000;05544 P000.0025;07652 P000.0026;07785 P000.0027;10535 P000.0028;09616 P000.000\
    2;10627 P000.0004;12879 P000.0006;13727 P000.0008;09907 P000.0018;13108 P000.0020;11172 P000.0\
    299;13936 P000.0300;13463 P000.0010;13971 P000.0012;14829 P000.0014;15073 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02630 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-605467) 67108864, degreeTerms% "02630 1;02632 -\
    1;06212 -1;07827 -1;09616 -1;10627 -1;12548 -1;12965 -1;12879 -1;13727 -1;10279 -1;11202 -1;13\
    463 -1;13971 -1;14680 -1;14861 -1;14829 -1;15073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02632 P000.0000;06212 P000.0001;09616 P000.0002;07827 P000.0003;10627 P000.0004;12548 P000.004\
    3;12879 P000.0006;12965 P000.0007;13727 P000.0008;10279 P000.0034;13463 P000.0010;11202 P000.0\
    011;13971 P000.0012;14680 P000.0033;14829 P000.0014;14861 P000.0031;15073 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02630 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1103785) 33554432, degreeTerms% "02630 1;02633 \
    -1;06386 -1;09712 -1;07785 -1;10535 -1;12548 -1;12965 -1;12879 -1;13727 -1;10402 -1;13570 -1;1\
    1172 -1;13936 -1;14680 -1;14861 -1;14829 -1;15073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02633 P000.0000;06386 P000.0032;07785 P000.0027;09712 P000.0030;10535 P000.0028;12548 P000.004\
    3;12879 P000.0006;12965 P000.0007;13727 P000.0008;10402 P000.0021;11172 P000.0299;13570 P000.0\
    023;13936 P000.0300;14680 P000.0033;14829 P000.0014;14861 P000.0031;15073 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02630 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-118873) 4194304, degreeTerms% "02630 1;0263\
    1 -1;08316 -1;10036 -1;09907 -1;13108 -1;10279 -1;11202 -1;13463 -1;13971 -1;10402 -1;1357\
    0 -1;11172 -1;13936 -1;14680 -1;14861 -1;14829 -1;15073 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02631 P000.0000;08316 P000.0017;09907 P000.0018;10036 P000.0019;13108 P000.0020;10402 P000.002\
    1;11172 P000.0299;13570 P000.0023;13936 P000.0300;10279 P000.0034;13463 P000.0010;11202 P000.0\
    011;13971 P000.0012;14680 P000.0033;14829 P000.0014;14861 P000.0031;15073 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05644 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (437899) 33554432, degreeTerms% "05644 1;0565\
    0 -1;16370 -1;17159 -1;17190 -1;18776 -1;18271 -1;19188 -1;22385 -1;23061 -1;18340 -1;2242\
    4 -1;19284 -1;23105 -1;25722 -1;26267 -1;26376 -1;27190 -1;24589 -1;24976 -1;25008 -1;2736\
    5 -1;27595 -1;27919 -1;28648 -1;29341 -1;27684 -1;28769 -1;28025 -1;29485 -1;29814 -1;2998\
    2 -1;30063 -1;30230 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05650 P000.0025;16370 P000.0301;17159 P000.0302;17190 P000.0303;18776 P000.0304;18271 R003.110\
    7;19188 P000.0306;22385 P000.0307;23061 P000.0308;18340 P000.0309;22424 P000.0310;19284 P000.0\
    311;23105 P000.0312;25722 P000.0313;26267 P000.0314;26376 P000.0315;27190 P000.0316;24589 P000\
    .0317;24976 P000.0318;25008 P000.0319;27365 P001.0320;27595 P001.0321;27919 P001.0322;28648 P0\
    01.0323;29341 P001.0324;27684 P001.0325;28769 P001.0326;28025 P001.0327;29485 P001.0328;29814 \
    P001.0329;29982 P001.0330;30063 P001.0331;30230 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05644 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2712059) 67108864, degreeTerms% "05644 1;05\
    649 -1;16917 -1;17159 -1;18663 -1;18776 -1;19008 -1;19188 -1;22942 -1;23061 -1;22256 -1;22\
    424 -1;22989 -1;23105 -1;26146 -1;26267 -1;27112 -1;27190 -1;24873 -1;24976 -1;27323 -1;27\
    365 -1;27797 -1;27919 -1;29263 -1;29341 -1;28703 -1;28769 -1;29407 -1;29485 -1;29936 -1;29\
    982 -1;30139 -1;30230 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05649 P000.0025;16917 P001.0333;17159 P000.0302;18663 P001.0334;18776 P000.0304;19008 P001.033\
    5;19188 P000.0306;22942 P001.0336;23061 P000.0308;22256 P001.0337;22424 P000.0310;22989 P001.0\
    338;23105 P000.0312;26146 P001.0339;26267 P000.0314;27112 P001.0340;27190 P000.0316;24873 R003\
    .1115;24976 P000.0318;27323 P001.0342;27365 P001.0320;27797 P001.0343;27919 P001.0322;29263 P0\
    01.0344;29341 P001.0324;28703 P001.0345;28769 P001.0326;29407 P001.0346;29485 P001.0328;29936 \
    P001.0347;29982 P001.0330;30139 P001.0348;30230 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05644 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1325953) 33554432, degreeTerms% "05644 1;05\
    648 -1;16959 -1;17190 -1;18663 -1;18776 -1;22211 -1;22385 -1;22942 -1;23061 -1;19128 -1;19\
    284 -1;22989 -1;23105 -1;26307 -1;26376 -1;27112 -1;27190 -1;24916 -1;25008 -1;27323 -1;27\
    365 -1;28582 -1;28648 -1;29263 -1;29341 -1;27956 -1;28025 -1;29407 -1;29485 -1;30020 -1;30\
    063 -1;30139 -1;30230 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05648 P000.0025;16959 P001.0349;17190 P000.0303;18663 P001.0334;18776 P000.0304;22211 P001.035\
    0;22385 P000.0307;22942 P001.0336;23061 P000.0308;19128 P001.0351;19284 P000.0311;22989 P001.0\
    338;23105 P000.0312;26307 P001.0352;26376 P000.0315;27112 P001.0340;27190 P000.0316;24916 P001\
    .0353;25008 P000.0319;27323 P001.0342;27365 P001.0320;28582 P001.0354;28648 P001.0323;29263 P0\
    01.0344;29341 P001.0324;27956 P001.0355;28025 P001.0327;29407 P001.0346;29485 P001.0328;30020 \
    P001.0356;30063 P001.0331;30139 P001.0348;30230 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05644 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-39133) 8388608, degreeTerms% "05644 1;0564\
    7 -1;18052 -1;18271 -1;19008 -1;19188 -1;22211 -1;22385 -1;22942 -1;23061 -1;25666 -1;2572\
    2 -1;26146 -1;26267 -1;26307 -1;26376 -1;27112 -1;27190 -1;27495 -1;27595 -1;27797 -1;2791\
    9 -1;28582 -1;28648 -1;29263 -1;29341 -1;29748 -1;29814 -1;29936 -1;29982 -1;30020 -1;3006\
    3 -1;30139 -1;30230 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05647 P000.0025;18052 P001.0357;18271 R003.1107;19008 P001.0335;19188 P000.0306;22211 P001.035\
    0;22385 P000.0307;22942 P001.0336;23061 P000.0308;25666 R003.1111;25722 P000.0313;26146 P001.0\
    339;26267 P000.0314;26307 P001.0352;26376 P000.0315;27112 P001.0340;27190 P000.0316;27495 P001\
    .0359;27595 P001.0321;27797 P001.0343;27919 P001.0322;28582 P001.0354;28648 P001.0323;29263 P0\
    01.0344;29341 P001.0324;29748 P001.0360;29814 P001.0329;29936 P001.0347;29982 P001.0330;30020 \
    P001.0356;30063 P001.0331;30139 P001.0348;30230 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05644 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1942515) 33554432, degreeTerms% "05644 1;05\
    646 -1;18116 -1;18340 -1;22256 -1;22424 -1;19128 -1;19284 -1;22989 -1;23105 -1;25666 -1;25\
    722 -1;26146 -1;26267 -1;26307 -1;26376 -1;27112 -1;27190 -1;27626 -1;27684 -1;28703 -1;28\
    769 -1;27956 -1;28025 -1;29407 -1;29485 -1;29748 -1;29814 -1;29936 -1;29982 -1;30020 -1;30\
    063 -1;30139 -1;30230 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05646 P000.0025;18116 P001.0361;18340 P000.0309;22256 P001.0337;22424 P000.0310;19128 P001.035\
    1;19284 P000.0311;22989 P001.0338;23105 P000.0312;25666 R003.1111;25722 P000.0313;26146 P001.0\
    339;26267 P000.0314;26307 P001.0352;26376 P000.0315;27112 P001.0340;27190 P000.0316;27626 P001\
    .0362;27684 P001.0325;28703 P001.0345;28769 P001.0326;27956 P001.0355;28025 P001.0327;29407 P0\
    01.0346;29485 P001.0328;29748 P001.0360;29814 P001.0329;29936 P001.0347;29982 P001.0330;30020 \
    P001.0356;30063 P001.0331;30139 P001.0348;30230 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05644 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-960393) 33554432, degreeTerms% "05644 1;05\
    645 -1;24506 -1;24589 -1;24873 -1;24976 -1;24916 -1;25008 -1;27323 -1;27365 -1;27495 -1;27\
    595 -1;27797 -1;27919 -1;28582 -1;28648 -1;29263 -1;29341 -1;27626 -1;27684 -1;28703 -1;28\
    769 -1;27956 -1;28025 -1;29407 -1;29485 -1;29748 -1;29814 -1;29936 -1;29982 -1;30020 -1;30\
    063 -1;30139 -1;30230 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05645 P000.0025;24506 P001.0363;24589 P000.0317;24873 R003.1115;24976 P000.0318;24916 P001.035\
    3;25008 P000.0319;27323 P001.0342;27365 P001.0320;27495 P001.0359;27595 P001.0321;27797 P001.0\
    343;27919 P001.0322;28582 P001.0354;28648 P001.0323;29263 P001.0344;29341 P001.0324;27626 P001\
    .0362;27684 P001.0325;28703 P001.0345;28769 P001.0326;27956 P001.0355;28025 P001.0327;29407 P0\
    01.0346;29485 P001.0328;29748 P001.0360;29814 P001.0329;29936 P001.0347;29982 P001.0330;30020 \
    P001.0356;30063 P001.0331;30139 P001.0348;30230 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02651 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-92169) 33554432, degreeTerms% "02651 1;02655 -\
    1;05657 -1;07659 -1;07840 -1;10641 -1;09719 -1;10542 -1;12971 -1;13734 -1;10001 -1;13072 -1;11\
    222 -1;13998 -1;13530 -1;13904 -1;14867 -1;15080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02655 P000.0000;05657 P000.0029;07659 P000.0026;09719 P000.0030;10542 P000.0028;07840 P000.000\
    3;10641 P000.0004;12971 P000.0007;13734 P000.0008;10001 P000.0019;13072 P000.0020;13530 P000.0\
    023;13904 P000.0300;11222 P000.0011;13998 P000.0012;14867 P000.0031;15080 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02651 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-23475) 8388608, degreeTerms% "02651 1;0266\
    0 -1;05551 -1;07659 -1;09628 -1;10641 -1;07759 -1;10542 -1;12892 -1;13734 -1;09816 -1;1307\
    2 -1;13503 -1;13998 -1;11091 -1;13904 -1;14790 -1;15080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02660 P000.0000;05551 P000.0025;07659 P000.0026;07759 P000.0027;10542 P000.0028;09628 P000.000\
    2;10641 P000.0004;12892 P000.0006;13734 P000.0008;09816 P000.0018;13072 P000.0020;11091 P000.0\
    299;13904 P000.0300;13503 P000.0010;13998 P000.0012;14790 P000.0014;15080 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02651 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-511419) 67108864, degreeTerms% "02651 1;02653 \
    -1;06254 -1;07840 -1;09628 -1;10641 -1;12554 -1;12971 -1;12892 -1;13734 -1;10297 -1;11222 -1;1\
    3503 -1;13998 -1;14661 -1;14867 -1;14790 -1;15080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02653 P000.0000;06254 P000.0001;09628 P000.0002;07840 P000.0003;10641 P000.0004;12554 P000.000\
    5;12892 P000.0006;12971 P000.0007;13734 P000.0008;10297 P000.0034;13503 P000.0010;11222 P000.0\
    011;13998 P000.0012;14661 P000.0033;14790 P000.0014;14867 P000.0031;15080 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02651 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-448283) 67108864, degreeTerms% "02651 1;02654 \
    -1;06372 -1;09719 -1;07759 -1;10542 -1;12554 -1;12971 -1;12892 -1;13734 -1;10369 -1;13530 -1;1\
    1091 -1;13904 -1;14661 -1;14867 -1;14790 -1;15080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02654 P000.0000;06372 P000.0032;07759 P000.0027;09719 P000.0030;10542 P000.0028;12554 P000.000\
    5;12892 P000.0006;12971 P000.0007;13734 P000.0008;10369 P000.0021;11091 P000.0299;13530 P000.0\
    023;13904 P000.0300;14661 P000.0033;14790 P000.0014;14867 P000.0031;15080 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06000
end
end

/- ENReplay.Batches.Degree.B0094 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06016


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02651 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-898663) 67108864, degreeTerms% "02651 1;02652 -\
    1;08256 -1;10001 -1;09816 -1;13072 -1;10297 -1;11222 -1;13503 -1;13998 -1;10369 -1;13530 -1;11\
    091 -1;13904 -1;14661 -1;14867 -1;14790 -1;15080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02652 P000.0000;08256 P000.0017;09816 P000.0018;10001 P000.0019;13072 P000.0020;10369 P000.002\
    1;11091 P000.0299;13530 P000.0023;13904 P000.0300;10297 P000.0034;13503 P000.0010;11222 P000.0\
    011;13998 P000.0012;14661 P000.0033;14790 P000.0014;14867 P000.0031;15080 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05651 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (110685) 8388608, degreeTerms% "05651 1;0565\
    7 -1;16371 -1;17160 -1;17192 -1;18778 -1;18272 -1;19189 -1;22386 -1;23062 -1;18335 -1;2242\
    6 -1;19287 -1;23109 -1;25718 -1;26268 -1;26378 -1;27191 -1;24590 -1;24977 -1;25011 -1;2736\
    6 -1;27596 -1;27920 -1;28649 -1;29342 -1;27686 -1;28771 -1;28027 -1;29487 -1;29815 -1;2998\
    3 -1;30064 -1;30231 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05657 P000.0025;16371 P000.0301;17160 P000.0302;17192 P000.0303;18778 P000.0304;18272 R003.110\
    7;19189 P000.0306;22386 P000.0307;23062 P000.0308;18335 P000.0309;22426 P000.0310;19287 P000.0\
    311;23109 P000.0312;25718 P000.0313;26268 P000.0314;26378 P000.0315;27191 P000.0316;24590 P000\
    .0317;24977 P000.0318;25011 P000.0319;27366 P001.0320;27596 P001.0321;27920 P001.0322;28649 P0\
    01.0323;29342 P001.0324;27686 P001.0325;28771 P001.0326;28027 P001.0327;29487 P001.0328;29815 \
    P001.0329;29983 P001.0330;30064 R003.1118;30231 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05651 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-89641) 67108864, degreeTerms% "05651 1;0565\
    6 -1;16918 -1;17160 -1;18665 -1;18778 -1;19010 -1;19189 -1;22944 -1;23062 -1;22258 -1;2242\
    6 -1;22993 -1;23109 -1;26147 -1;26268 -1;27113 -1;27191 -1;24875 -1;24977 -1;27325 -1;2736\
    6 -1;27798 -1;27920 -1;29264 -1;29342 -1;28705 -1;28771 -1;29409 -1;29487 -1;29937 -1;2998\
    3 -1;30140 -1;30231 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05656 P000.0025;16918 P001.0333;17160 P000.0302;18665 P001.0334;18778 P000.0304;19010 P001.033\
    5;19189 P000.0306;22944 P001.0336;23062 P000.0308;22258 P001.0337;22426 P000.0310;22993 P001.0\
    338;23109 P000.0312;26147 P001.0339;26268 P000.0314;27113 P001.0340;27191 P000.0316;24875 R003\
    .1115;24977 P000.0318;27325 P001.0342;27366 P001.0320;27798 P001.0343;27920 P001.0322;29264 P0\
    01.0344;29342 P001.0324;28705 P001.0345;28771 P001.0326;29409 P001.0346;29487 P001.0328;29937 \
    P001.0347;29983 P001.0330;30140 P001.0348;30231 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05651 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (195131) 4194304, degreeTerms% "05651 1;0565\
    5 -1;16962 -1;17192 -1;18665 -1;18778 -1;22212 -1;22386 -1;22944 -1;23062 -1;19131 -1;1928\
    7 -1;22993 -1;23109 -1;26311 -1;26378 -1;27113 -1;27191 -1;24919 -1;25011 -1;27325 -1;2736\
    6 -1;28583 -1;28649 -1;29264 -1;29342 -1;27960 -1;28027 -1;29409 -1;29487 -1;30021 -1;3006\
    4 -1;30140 -1;30231 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05655 P000.0025;16962 P001.0349;17192 P000.0303;18665 P001.0334;18778 P000.0304;22212 P001.035\
    0;22386 P000.0307;22944 P001.0336;23062 P000.0308;19131 P001.0351;19287 P000.0311;22993 P001.0\
    338;23109 P000.0312;26311 P001.0352;26378 P000.0315;27113 P001.0340;27191 P000.0316;24919 P001\
    .0353;25011 P000.0319;27325 P001.0342;27366 P001.0320;28583 P001.0354;28649 P001.0323;29264 P0\
    01.0344;29342 P001.0324;27960 P001.0355;28027 P001.0327;29409 P001.0346;29487 P001.0328;30021 \
    R003.1119;30064 R003.1118;30140 P001.0348;30231 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05651 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2349643) 67108864, degreeTerms% "05651 1;05\
    654 -1;18053 -1;18272 -1;19010 -1;19189 -1;22212 -1;22386 -1;22944 -1;23062 -1;25665 -1;25\
    718 -1;26147 -1;26268 -1;26311 -1;26378 -1;27113 -1;27191 -1;27496 -1;27596 -1;27798 -1;27\
    920 -1;28583 -1;28649 -1;29264 -1;29342 -1;29749 -1;29815 -1;29937 -1;29983 -1;30021 -1;30\
    064 -1;30140 -1;30231 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05654 P000.0025;18053 P001.0357;18272 R003.1107;19010 P001.0335;19189 P000.0306;22212 P001.035\
    0;22386 P000.0307;22944 P001.0336;23062 P000.0308;25665 R003.1111;25718 P000.0313;26147 P001.0\
    339;26268 P000.0314;26311 P001.0352;26378 P000.0315;27113 P001.0340;27191 P000.0316;27496 P001\
    .0359;27596 P001.0321;27798 P001.0343;27920 P001.0322;28583 P001.0354;28649 P001.0323;29264 P0\
    01.0344;29342 P001.0324;29749 P001.0360;29815 P001.0329;29937 P001.0347;29983 P001.0330;30021 \
    R003.1119;30064 R003.1118;30140 P001.0348;30231 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05651 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-816521) 67108864, degreeTerms% "05651 1;05653 -\
    1;18111 -1;18335 -1;22258 -1;22426 -1;19131 -1;19287 -1;22993 -1;23109 -1;25665 -1;25718 -1;26\
    147 -1;26268 -1;26311 -1;26378 -1;27113 -1;27191 -1;27630 -1;27686 -1;28705 -1;28771 -1;27960 \
    -1;28027 -1;29409 -1;29487 -1;29749 -1;29815 -1;29937 -1;29983 -1;30021 -1;30064 -1;30140 -1;3\
    0231 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05653 P000.0025;18111 P001.0361;18335 P000.0309;22258 P001.0337;22426 P000.0310;19131 P001.035\
    1;19287 P000.0311;22993 P001.0338;23109 P000.0312;25665 R003.1111;25718 P000.0313;26147 P001.0\
    339;26268 P000.0314;26311 P001.0352;26378 P000.0315;27113 P001.0340;27191 P000.0316;27630 P001\
    .0362;27686 P001.0325;28705 P001.0345;28771 P001.0326;27960 P001.0355;28027 P001.0327;29409 P0\
    01.0346;29487 P001.0328;29749 P001.0360;29815 P001.0329;29937 P001.0347;29983 P001.0330;30021 \
    R003.1119;30064 R003.1118;30140 P001.0348;30231 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05651 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1014799) 33554432, degreeTerms% "05651 1;05652 -\
    1;24507 -1;24590 -1;24875 -1;24977 -1;24919 -1;25011 -1;27325 -1;27366 -1;27496 -1;27596 -1;27\
    798 -1;27920 -1;28583 -1;28649 -1;29264 -1;29342 -1;27630 -1;27686 -1;28705 -1;28771 -1;27960 \
    -1;28027 -1;29409 -1;29487 -1;29749 -1;29815 -1;29937 -1;29983 -1;30021 -1;30064 -1;30140 -1;3\
    0231 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05652 P000.0025;24507 P001.0363;24590 P000.0317;24875 R003.1115;24977 P000.0318;24919 P001.035\
    3;25011 P000.0319;27325 P001.0342;27366 P001.0320;27496 P001.0359;27596 P001.0321;27798 P001.0\
    343;27920 P001.0322;28583 P001.0354;28649 P001.0323;29264 P001.0344;29342 P001.0324;27630 P001\
    .0362;27686 P001.0325;28705 P001.0345;28771 P001.0326;27960 P001.0355;28027 P001.0327;29409 P0\
    01.0346;29487 P001.0328;29749 P001.0360;29815 P001.0329;29937 P001.0347;29983 P001.0330;30021 \
    R003.1119;30064 R003.1118;30140 P001.0348;30231 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02706 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3146231) 67108864, degreeTerms% "02706 1;02710 \
    -1;05664 -1;07676 -1;07834 -1;10655 -1;09724 -1;10577 -1;12978 -1;13767 -1;10043 -1;13118 -1;1\
    1215 -1;13984 -1;13576 -1;13949 -1;14868 -1;15099 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02710 P000.0000;05664 P000.0029;07676 P000.0026;09724 P000.0030;10577 P000.0028;07834 P000.000\
    3;10655 P000.0004;12978 P000.0007;13767 P000.0008;10043 P000.0019;13118 P000.0020;13576 P000.0\
    023;13949 P000.0300;11215 P000.0011;13984 P000.0012;14868 P000.0015;15099 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02706 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-492215) 16777216, degreeTerms% "02706 1;02715 -\
    1;05579 -1;07676 -1;09642 -1;10655 -1;07805 -1;10577 -1;12913 -1;13767 -1;09942 -1;13118 -1;13\
    477 -1;13984 -1;11185 -1;13949 -1;14847 -1;15099 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02715 P000.0000;05579 P000.0025;07676 P000.0026;07805 P000.0027;10577 P000.0028;09642 P000.000\
    2;10655 P000.0004;12913 P000.0006;13767 P000.0008;09942 P000.0018;13118 P000.0020;11185 P000.0\
    299;13949 P000.0300;13477 P000.0010;13984 P000.0012;14847 P000.0014;15099 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02706 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-853651) 67108864, degreeTerms% "02706 1;02708 -\
    1;06219 -1;07834 -1;09642 -1;10655 -1;12525 -1;12978 -1;12913 -1;13767 -1;10285 -1;11215 -1;13\
    477 -1;13984 -1;14663 -1;14868 -1;14847 -1;15099 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02708 P000.0000;06219 P000.0001;09642 P000.0002;07834 P000.0003;10655 P000.0004;12525 P000.004\
    3;12913 P000.0006;12978 P000.0007;13767 P000.0008;10285 P000.0034;13477 P000.0010;11215 P000.0\
    011;13984 P000.0012;14663 P000.0013;14847 P000.0014;14868 P000.0015;15099 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02706 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2853721) 33554432, degreeTerms% "02706 1;0\
    2709 -1;06288 -1;09724 -1;07805 -1;10577 -1;12525 -1;12978 -1;12913 -1;13767 -1;10350 -1;1\
    3576 -1;11185 -1;13949 -1;14663 -1;14868 -1;14847 -1;15099 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02709 P000.0000;06288 P000.0032;07805 P000.0027;09724 P000.0030;10577 P000.0028;12525 P000.004\
    3;12913 P000.0006;12978 P000.0007;13767 P000.0008;10350 P000.0040;11185 P000.0299;13576 P000.0\
    023;13949 P000.0300;14663 P000.0013;14847 P000.0014;14868 P000.0015;15099 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02706 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-5562693) 67108864, degreeTerms% "02706 1;0\
    2707 -1;08328 -1;10043 -1;09942 -1;13118 -1;10285 -1;11215 -1;13477 -1;13984 -1;10350 -1;1\
    3576 -1;11185 -1;13949 -1;14663 -1;14868 -1;14847 -1;15099 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02707 P000.0000;08328 P000.0017;09942 P000.0018;10043 P000.0019;13118 P000.0020;10350 P000.004\
    0;11185 P000.0299;13576 P000.0023;13949 P000.0300;10285 P000.0034;13477 P000.0010;11215 P000.0\
    011;13984 P000.0012;14663 P000.0013;14847 P000.0014;14868 P000.0015;15099 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05658 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1759045) 33554432, degreeTerms% "05658 1;0\
    5664 -1;16372 -1;17161 -1;17191 -1;18780 -1;18273 -1;19191 -1;22387 -1;23065 -1;18341 -1;2\
    2425 -1;19286 -1;23107 -1;25723 -1;26271 -1;26377 -1;27192 -1;24591 -1;24979 -1;25010 -1;2\
    7369 -1;27599 -1;27923 -1;28650 -1;29343 -1;27685 -1;28770 -1;28026 -1;29486 -1;29816 -1;2\
    9984 -1;30064 -1;30232 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05664 P000.0025;16372 P000.0301;17161 P000.0302;17191 P000.0303;18780 P000.0304;18273 R003.110\
    7;19191 P000.0306;22387 P000.0307;23065 P000.0308;18341 P000.0309;22425 P000.0310;19286 P000.0\
    311;23107 P000.0312;25723 P000.0313;26271 P000.0314;26377 P000.0315;27192 P000.0316;24591 P000\
    .0317;24979 P000.0318;25010 P000.0319;27369 P001.0320;27599 P001.0321;27923 P001.0322;28650 P0\
    01.0323;29343 P001.0324;27685 P001.0325;28770 P001.0326;28026 P001.0327;29486 P001.0328;29816 \
    P001.0329;29984 P001.0330;30064 P001.0331;30232 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05658 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (835847) 33554432, degreeTerms% "05658 1;05663 -\
    1;16923 -1;17161 -1;18667 -1;18780 -1;19011 -1;19191 -1;22946 -1;23065 -1;22257 -1;22425 -1;22\
    991 -1;23107 -1;26150 -1;26271 -1;27114 -1;27192 -1;24880 -1;24979 -1;27327 -1;27369 -1;27802 \
    -1;27923 -1;29265 -1;29343 -1;28704 -1;28770 -1;29408 -1;29486 -1;29938 -1;29984 -1;30141 -1;3\
    0232 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05663 P000.0025;16923 P001.0333;17161 P000.0302;18667 P001.0334;18780 P000.0304;19011 P001.033\
    5;19191 P000.0306;22946 P001.0336;23065 P000.0308;22257 P001.0337;22425 P000.0310;22991 P001.0\
    338;23107 P000.0312;26150 P001.0339;26271 P000.0314;27114 P001.0340;27192 P000.0316;24880 R003\
    .1115;24979 P000.0318;27327 P001.0342;27369 P001.0320;27802 P001.0343;27923 P001.0322;29265 P0\
    01.0344;29343 P001.0324;28704 P001.0345;28770 P001.0326;29408 P001.0346;29486 P001.0328;29938 \
    P001.0347;29984 P001.0330;30141 P001.0348;30232 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05658 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (5860799) 67108864, degreeTerms% "05658 1;05\
    662 -1;16960 -1;17191 -1;18667 -1;18780 -1;22213 -1;22387 -1;22946 -1;23065 -1;19130 -1;19\
    286 -1;22991 -1;23107 -1;26308 -1;26377 -1;27114 -1;27192 -1;24918 -1;25010 -1;27327 -1;27\
    369 -1;28584 -1;28650 -1;29265 -1;29343 -1;27957 -1;28026 -1;29408 -1;29486 -1;30021 -1;30\
    064 -1;30141 -1;30232 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05662 P000.0025;16960 P001.0349;17191 P000.0303;18667 P001.0334;18780 P000.0304;22213 P001.035\
    0;22387 P000.0307;22946 P001.0336;23065 P000.0308;19130 P001.0351;19286 P000.0311;22991 P001.0\
    338;23107 P000.0312;26308 P001.0352;26377 P000.0315;27114 P001.0340;27192 P000.0316;24918 P001\
    .0353;25010 P000.0319;27327 P001.0342;27369 P001.0320;28584 P001.0354;28650 P001.0323;29265 P0\
    01.0344;29343 P001.0324;27957 P001.0355;28026 P001.0327;29408 P001.0346;29486 P001.0328;30021 \
    P001.0356;30064 P001.0331;30141 P001.0348;30232 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05658 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1883609) 16777216, degreeTerms% "05658 1;0\
    5661 -1;18047 -1;18273 -1;19011 -1;19191 -1;22213 -1;22387 -1;22946 -1;23065 -1;25663 -1;2\
    5723 -1;26150 -1;26271 -1;26308 -1;26377 -1;27114 -1;27192 -1;27499 -1;27599 -1;27802 -1;2\
    7923 -1;28584 -1;28650 -1;29265 -1;29343 -1;29750 -1;29816 -1;29938 -1;29984 -1;30021 -1;3\
    0064 -1;30141 -1;30232 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05661 P000.0025;18047 P001.0357;18273 R003.1107;19011 P001.0335;19191 P000.0306;22213 P001.035\
    0;22387 P000.0307;22946 P001.0336;23065 P000.0308;25663 P001.0358;25723 P000.0313;26150 P001.0\
    339;26271 P000.0314;26308 P001.0352;26377 P000.0315;27114 P001.0340;27192 P000.0316;27499 P001\
    .0359;27599 P001.0321;27802 P001.0343;27923 P001.0322;28584 P001.0354;28650 P001.0323;29265 P0\
    01.0344;29343 P001.0324;29750 P001.0360;29816 P001.0329;29938 P001.0347;29984 P001.0330;30021 \
    P001.0356;30064 P001.0331;30141 P001.0348;30232 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06032


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05658 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4970377) 67108864, degreeTerms% "05658 1;05\
    660 -1;18117 -1;18341 -1;22257 -1;22425 -1;19130 -1;19286 -1;22991 -1;23107 -1;25663 -1;25\
    723 -1;26150 -1;26271 -1;26308 -1;26377 -1;27114 -1;27192 -1;27627 -1;27685 -1;28704 -1;28\
    770 -1;27957 -1;28026 -1;29408 -1;29486 -1;29750 -1;29816 -1;29938 -1;29984 -1;30021 -1;30\
    064 -1;30141 -1;30232 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05660 P000.0025;18117 P001.0361;18341 P000.0309;22257 P001.0337;22425 P000.0310;19130 P001.035\
    1;19286 P000.0311;22991 P001.0338;23107 P000.0312;25663 P001.0358;25723 P000.0313;26150 P001.0\
    339;26271 P000.0314;26308 P001.0352;26377 P000.0315;27114 P001.0340;27192 P000.0316;27627 P001\
    .0362;27685 P001.0325;28704 P001.0345;28770 P001.0326;27957 P001.0355;28026 P001.0327;29408 P0\
    01.0346;29486 P001.0328;29750 P001.0360;29816 P001.0329;29938 P001.0347;29984 P001.0330;30021 \
    P001.0356;30064 P001.0331;30141 P001.0348;30232 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05658 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2494775) 67108864, degreeTerms% "05658 1;05\
    659 -1;24508 -1;24591 -1;24880 -1;24979 -1;24918 -1;25010 -1;27327 -1;27369 -1;27499 -1;27\
    599 -1;27802 -1;27923 -1;28584 -1;28650 -1;29265 -1;29343 -1;27627 -1;27685 -1;28704 -1;28\
    770 -1;27957 -1;28026 -1;29408 -1;29486 -1;29750 -1;29816 -1;29938 -1;29984 -1;30021 -1;30\
    064 -1;30141 -1;30232 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05659 P000.0025;24508 P001.0363;24591 P000.0317;24880 R003.1115;24979 P000.0318;24918 P001.035\
    3;25010 P000.0319;27327 P001.0342;27369 P001.0320;27499 P001.0359;27599 P001.0321;27802 P001.0\
    343;27923 P001.0322;28584 P001.0354;28650 P001.0323;29265 P001.0344;29343 P001.0324;27627 P001\
    .0362;27685 P001.0325;28704 P001.0345;28770 P001.0326;27957 P001.0355;28026 P001.0327;29408 P0\
    01.0346;29486 P001.0328;29750 P001.0360;29816 P001.0329;29938 P001.0347;29984 P001.0330;30021 \
    P001.0356;30064 P001.0331;30141 P001.0348;30232 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02727 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-74395) 16777216, degreeTerms% "02727 1;0273\
    1 -1;05671 -1;07683 -1;07866 -1;10690 -1;09738 -1;10584 -1;12990 -1;13774 -1;09987 -1;1305\
    9 -1;11249 -1;14044 -1;13523 -1;13898 -1;14874 -1;15106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02731 P000.0000;05671 P000.0029;07683 P000.0026;09738 P000.0030;10584 P000.0028;07866 P000.000\
    3;10690 P000.0004;12990 P000.0007;13774 P000.0008;09987 P000.0019;13059 P000.0020;13523 P000.0\
    023;13898 P000.0300;11249 P000.0011;14044 P000.0012;14874 P000.0031;15106 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02727 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (177963) 33554432, degreeTerms% "02727 1;0273\
    6 -1;05586 -1;07683 -1;09670 -1;10690 -1;07752 -1;10584 -1;12933 -1;13774 -1;09802 -1;1305\
    9 -1;13604 -1;14044 -1;11078 -1;13898 -1;14783 -1;15106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02736 P000.0000;05586 P000.0025;07683 P000.0026;07752 P000.0027;10584 P000.0028;09670 P000.000\
    2;10690 P000.0004;12933 P000.0006;13774 P000.0008;09802 P000.0018;13059 P000.0020;11078 P000.0\
    299;13898 P000.0300;13604 P000.0010;14044 P000.0012;14783 P000.0014;15106 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02727 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-149335) 16777216, degreeTerms% "02727 1;02729 -\
    1;06401 -1;07866 -1;09670 -1;10690 -1;12571 -1;12990 -1;12933 -1;13774 -1;10377 -1;11249 -1;13\
    604 -1;14044 -1;14651 -1;14874 -1;14783 -1;15106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02729 P000.0000;06401 P000.0001;09670 P000.0002;07866 P000.0003;10690 P000.0004;12571 P000.000\
    5;12933 P000.0006;12990 P000.0007;13774 P000.0008;10377 P000.0034;13604 P000.0010;11249 P000.0\
    011;14044 P000.0012;14651 P000.0044;14783 P000.0014;14874 P000.0031;15106 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02727 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-266073) 33554432, degreeTerms% "02727 1;02730 -\
    1;06365 -1;09738 -1;07752 -1;10584 -1;12571 -1;12990 -1;12933 -1;13774 -1;10356 -1;13523 -1;11\
    078 -1;13898 -1;14651 -1;14874 -1;14783 -1;15106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02730 P000.0000;06365 P000.0032;07752 P000.0027;09738 P000.0030;10584 P000.0028;12571 P000.000\
    5;12933 P000.0006;12990 P000.0007;13774 P000.0008;10356 P000.0021;11078 P000.0299;13523 P000.0\
    023;13898 P000.0300;14651 P000.0044;14783 P000.0014;14874 P000.0031;15106 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02727 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (374359) 33554432, degreeTerms% "02727 1;0272\
    8 -1;08230 -1;09987 -1;09802 -1;13059 -1;10377 -1;11249 -1;13604 -1;14044 -1;10356 -1;1352\
    3 -1;11078 -1;13898 -1;14651 -1;14874 -1;14783 -1;15106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02728 P000.0000;08230 P000.0017;09802 P000.0018;09987 P000.0019;13059 P000.0020;10356 P000.002\
    1;11078 P000.0299;13523 P000.0023;13898 P000.0300;10377 P000.0034;13604 P000.0010;11249 P000.0\
    011;14044 P000.0012;14651 P000.0044;14783 P000.0014;14874 P000.0031;15106 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05665 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-174033) 16777216, degreeTerms% "05665 1;05671 -\
    1;16373 -1;17162 -1;17196 -1;18785 -1;18275 -1;19192 -1;22389 -1;23066 -1;18333 -1;22431 -1;19\
    291 -1;23116 -1;25717 -1;26272 -1;26381 -1;27193 -1;24593 -1;24980 -1;25015 -1;27370 -1;27600 \
    -1;27924 -1;28651 -1;29344 -1;27689 -1;28774 -1;28030 -1;29490 -1;29817 -1;29985 -1;30065 -1;3\
    0233 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05671 P000.0025;16373 P000.0301;17162 P000.0302;17196 P000.0303;18785 P000.0304;18275 R003.110\
    7;19192 P000.0306;22389 P000.0307;23066 P000.0308;18333 P000.0309;22431 P000.0310;19291 P000.0\
    311;23116 P000.0312;25717 P000.0313;26272 P000.0314;26381 P000.0315;27193 P000.0316;24593 P000\
    .0317;24980 P000.0318;25015 P000.0319;27370 P001.0320;27600 P001.0321;27924 P001.0322;28651 P0\
    01.0323;29344 P001.0324;27689 P001.0325;28774 P001.0326;28030 P001.0327;29490 P001.0328;29817 \
    P001.0329;29985 P001.0330;30065 R003.1118;30233 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05665 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-155719) 33554432, degreeTerms% "05665 1;05670 -\
    1;16924 -1;17162 -1;18672 -1;18785 -1;19013 -1;19192 -1;22948 -1;23066 -1;22265 -1;22431 -1;23\
    007 -1;23116 -1;26151 -1;26272 -1;27115 -1;27193 -1;24881 -1;24980 -1;27329 -1;27370 -1;27804 \
    -1;27924 -1;29266 -1;29344 -1;28708 -1;28774 -1;29412 -1;29490 -1;29939 -1;29985 -1;30142 -1;3\
    0233 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05670 P000.0025;16924 P001.0333;17162 P000.0302;18672 P001.0334;18785 P000.0304;19013 P001.033\
    5;19192 P000.0306;22948 P001.0336;23066 P000.0308;22265 P001.0337;22431 P000.0310;23007 P001.0\
    338;23116 P000.0312;26151 P001.0339;26272 P000.0314;27115 P001.0340;27193 P000.0316;24881 R003\
    .1115;24980 P000.0318;27329 P001.0342;27370 P001.0320;27804 P001.0343;27924 P001.0322;29266 P0\
    01.0344;29344 P001.0324;28708 P001.0345;28774 P001.0326;29412 P001.0346;29490 P001.0328;29939 \
    P001.0347;29985 P001.0330;30142 P001.0348;30233 P001.0332"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05665 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-736747) 67108864, degreeTerms% "05665 1;05669 -\
    1;16968 -1;17196 -1;18672 -1;18785 -1;22216 -1;22389 -1;22948 -1;23066 -1;19140 -1;19291 -1;23\
    007 -1;23116 -1;26315 -1;26381 -1;27115 -1;27193 -1;24928 -1;25015 -1;27329 -1;27370 -1;28585 \
    -1;28651 -1;29266 -1;29344 -1;27964 -1;28030 -1;29412 -1;29490 -1;30022 -1;30065 -1;30142 -1;3\
    0233 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05669 P000.0025;16968 P001.0349;17196 P000.0303;18672 P001.0334;18785 P000.0304;22216 P001.035\
    0;22389 P000.0307;22948 P001.0336;23066 P000.0308;19140 P001.0351;19291 P000.0311;23007 P001.0\
    338;23116 P000.0312;26315 P001.0352;26381 P000.0315;27115 P001.0340;27193 P000.0316;24928 P001\
    .0353;25015 P000.0319;27329 P001.0342;27370 P001.0320;28585 P001.0354;28651 P001.0323;29266 P0\
    01.0344;29344 P001.0324;27964 P001.0355;28030 P001.0327;29412 P001.0346;29490 P001.0328;30022 \
    R003.1119;30065 R003.1118;30142 P001.0348;30233 P001.0332"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05665 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-607391) 33554432, degreeTerms% "05665 1;05\
    668 -1;18054 -1;18275 -1;19013 -1;19192 -1;22216 -1;22389 -1;22948 -1;23066 -1;25664 -1;25\
    717 -1;26151 -1;26272 -1;26315 -1;26381 -1;27115 -1;27193 -1;27500 -1;27600 -1;27804 -1;27\
    924 -1;28585 -1;28651 -1;29266 -1;29344 -1;29751 -1;29817 -1;29939 -1;29985 -1;30022 -1;30\
    065 -1;30142 -1;30233 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05668 P000.0025;18054 P001.0357;18275 R003.1107;19013 P001.0335;19192 P000.0306;22216 P001.035\
    0;22389 P000.0307;22948 P001.0336;23066 P000.0308;25664 R003.1111;25717 P000.0313;26151 P001.0\
    339;26272 P000.0314;26315 P001.0352;26381 P000.0315;27115 P001.0340;27193 P000.0316;27500 P001\
    .0359;27600 P001.0321;27804 P001.0343;27924 P001.0322;28585 P001.0354;28651 P001.0323;29266 P0\
    01.0344;29344 P001.0324;29751 P001.0360;29817 P001.0329;29939 P001.0347;29985 P001.0330;30022 \
    R003.1119;30065 R003.1118;30142 P001.0348;30233 P001.0332"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05665 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1289653) 67108864, degreeTerms% "05665 1;05\
    667 -1;18109 -1;18333 -1;22265 -1;22431 -1;19140 -1;19291 -1;23007 -1;23116 -1;25664 -1;25\
    717 -1;26151 -1;26272 -1;26315 -1;26381 -1;27115 -1;27193 -1;27634 -1;27689 -1;28708 -1;28\
    774 -1;27964 -1;28030 -1;29412 -1;29490 -1;29751 -1;29817 -1;29939 -1;29985 -1;30022 -1;30\
    065 -1;30142 -1;30233 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05667 P000.0025;18109 P001.0361;18333 P000.0309;22265 P001.0337;22431 P000.0310;19140 P001.035\
    1;19291 P000.0311;23007 P001.0338;23116 P000.0312;25664 R003.1111;25717 P000.0313;26151 P001.0\
    339;26272 P000.0314;26315 P001.0352;26381 P000.0315;27115 P001.0340;27193 P000.0316;27634 P001\
    .0362;27689 P001.0325;28708 P001.0345;28774 P001.0326;27964 P001.0355;28030 P001.0327;29412 P0\
    01.0346;29490 P001.0328;29751 P001.0360;29817 P001.0329;29939 P001.0347;29985 P001.0330;30022 \
    R003.1119;30065 R003.1118;30142 P001.0348;30233 P001.0332"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05665 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-163161) 67108864, degreeTerms% "05665 1;05\
    666 -1;24510 -1;24593 -1;24881 -1;24980 -1;24928 -1;25015 -1;27329 -1;27370 -1;27500 -1;27\
    600 -1;27804 -1;27924 -1;28585 -1;28651 -1;29266 -1;29344 -1;27634 -1;27689 -1;28708 -1;28\
    774 -1;27964 -1;28030 -1;29412 -1;29490 -1;29751 -1;29817 -1;29939 -1;29985 -1;30022 -1;30\
    065 -1;30142 -1;30233 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05666 P000.0025;24510 P001.0363;24593 P000.0317;24881 R003.1115;24980 P000.0318;24928 P001.035\
    3;25015 P000.0319;27329 P001.0342;27370 P001.0320;27500 P001.0359;27600 P001.0321;27804 P001.0\
    343;27924 P001.0322;28585 P001.0354;28651 P001.0323;29266 P001.0344;29344 P001.0324;27634 P001\
    .0362;27689 P001.0325;28708 P001.0345;28774 P001.0326;27964 P001.0355;28030 P001.0327;29412 P0\
    01.0346;29490 P001.0328;29751 P001.0360;29817 P001.0329;29939 P001.0347;29985 P001.0330;30022 \
    R003.1119;30065 R003.1118;30142 P001.0348;30233 P001.0332"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02761 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-538721) 33554432, degreeTerms% "02761 1;02765 \
    -1;05678 -1;07705 -1;07860 -1;10704 -1;09731 -1;10619 -1;12997 -1;13800 -1;10008 -1;13086 -1;1\
    1242 -1;14024 -1;13542 -1;13917 -1;14879 -1;15118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02765 P000.0000;05678 P000.0029;07705 P000.0026;09731 P000.0036;10619 P000.0028;07860 P000.000\
    3;10704 P000.0004;12997 P000.0007;13800 P000.0008;10008 P000.0019;13086 P000.0020;13542 P000.0\
    023;13917 P000.0300;11242 P000.0011;14024 P000.0012;14879 P000.0031;15118 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02761 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (866905) 33554432, degreeTerms% "02761 1;02770 -\
    1;05614 -1;07705 -1;09682 -1;10704 -1;07772 -1;10619 -1;12952 -1;13800 -1;09851 -1;13086 -1;13\
    583 -1;14024 -1;11104 -1;13917 -1;14815 -1;15118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02770 P000.0000;05614 P000.0025;07705 P000.0026;07772 P000.0027;10619 P000.0028;09682 P000.000\
    2;10704 P000.0004;12952 P000.0006;13800 P000.0008;09851 P000.0018;13086 P000.0020;11104 P000.0\
    299;13917 P000.0300;13583 P000.0010;14024 P000.0012;14815 P000.0014;15118 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02761 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-861957) 16777216, degreeTerms% "02761 1;02763 \
    -1;06296 -1;07860 -1;09682 -1;10704 -1;12541 -1;12997 -1;12952 -1;13800 -1;10330 -1;11242 -1;1\
    3583 -1;14024 -1;14667 -1;14879 -1;14815 -1;15118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02763 P000.0000;06296 P000.0001;09682 P000.0002;07860 P000.0003;10704 P000.0004;12541 P000.004\
    6;12952 P000.0006;12997 P000.0007;13800 P000.0008;10330 P000.0034;13583 P000.0010;11242 P000.0\
    011;14024 P000.0012;14667 P000.0047;14815 P000.0014;14879 P000.0031;15118 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06048




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02761 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (294271) 67108864, degreeTerms% "02761 1;0276\
    4 -1;06281 -1;09731 -1;07772 -1;10619 -1;12541 -1;12997 -1;12952 -1;13800 -1;10322 -1;1354\
    2 -1;11104 -1;13917 -1;14667 -1;14879 -1;14815 -1;15118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02764 P000.0000;06281 P000.0032;07772 P000.0027;09731 P000.0036;10619 P000.0028;12541 P000.004\
    6;12952 P000.0006;12997 P000.0007;13800 P000.0008;10322 P000.0040;11104 P000.0299;13542 P000.0\
    023;13917 P000.0300;14667 P000.0047;14815 P000.0014;14879 P000.0031;15118 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02761 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-695115) 16777216, degreeTerms% "02761 1;02762 -\
    1;08270 -1;10008 -1;09851 -1;13086 -1;10330 -1;11242 -1;13583 -1;14024 -1;10322 -1;13542 -1;11\
    104 -1;13917 -1;14667 -1;14879 -1;14815 -1;15118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02762 P000.0000;08270 P000.0017;09851 P000.0018;10008 P000.0019;13086 P000.0020;10322 P000.004\
    0;11104 P000.0299;13542 P000.0023;13917 P000.0300;10330 P000.0034;13583 P000.0010;11242 P000.0\
    011;14024 P000.0012;14667 P000.0047;14815 P000.0014;14879 P000.0031;15118 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05672 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-125009) 67108864, degreeTerms% "05672 1;05678 -\
    1;16374 -1;17164 -1;17195 -1;18787 -1;18274 -1;19194 -1;22390 -1;23069 -1;18336 -1;22429 -1;19\
    290 -1;23113 -1;25720 -1;26275 -1;26380 -1;27194 -1;24594 -1;24982 -1;25014 -1;27372 -1;27603 \
    -1;27927 -1;28652 -1;29345 -1;27688 -1;28773 -1;28029 -1;29489 -1;29818 -1;29986 -1;30066 -1;3\
    0234 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05678 P000.0025;16374 P000.0301;17164 P000.0302;17195 P000.0303;18787 P000.0304;18274 P000.030\
    5;19194 P000.0306;22390 P000.0307;23069 P000.0308;18336 P000.0309;22429 P000.0310;19290 P000.0\
    311;23113 P000.0312;25720 P000.0313;26275 P000.0314;26380 P000.0315;27194 P000.0316;24594 P000\
    .0317;24982 P000.0318;25014 P000.0319;27372 P001.0320;27603 P001.0321;27927 P001.0322;28652 P0\
    01.0323;29345 P001.0324;27688 P001.0325;28773 P001.0326;28029 P001.0327;29489 P001.0328;29818 \
    P001.0329;29986 P001.0330;30066 P001.0331;30234 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05672 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (622181) 67108864, degreeTerms% "05672 1;0567\
    7 -1;16928 -1;17164 -1;18674 -1;18787 -1;19014 -1;19194 -1;22950 -1;23069 -1;22262 -1;2242\
    9 -1;23002 -1;23113 -1;26154 -1;26275 -1;27116 -1;27194 -1;24883 -1;24982 -1;27331 -1;2737\
    2 -1;27807 -1;27927 -1;29267 -1;29345 -1;28707 -1;28773 -1;29411 -1;29489 -1;29940 -1;2998\
    6 -1;30143 -1;30234 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05677 P000.0025;16928 P001.0333;17164 P000.0302;18674 P001.0334;18787 P000.0304;19014 P001.033\
    5;19194 P000.0306;22950 P001.0336;23069 P000.0308;22262 P001.0337;22429 P000.0310;23002 P001.0\
    338;23113 P000.0312;26154 P001.0339;26275 P000.0314;27116 P001.0340;27194 P000.0316;24883 P001\
    .0341;24982 P000.0318;27331 P001.0342;27372 P001.0320;27807 P001.0343;27927 P001.0322;29267 P0\
    01.0344;29345 P001.0324;28707 P001.0345;28773 P001.0326;29411 P001.0346;29489 P001.0328;29940 \
    P001.0347;29986 P001.0330;30143 P001.0348;30234 P001.0332"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05672 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (2821495) 67108864, degreeTerms% "05672 1;05676 -\
    1;16965 -1;17195 -1;18674 -1;18787 -1;22217 -1;22390 -1;22950 -1;23069 -1;19138 -1;19290 -1;23\
    002 -1;23113 -1;26314 -1;26380 -1;27116 -1;27194 -1;24926 -1;25014 -1;27331 -1;27372 -1;28586 \
    -1;28652 -1;29267 -1;29345 -1;27963 -1;28029 -1;29411 -1;29489 -1;30023 -1;30066 -1;30143 -1;3\
    0234 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05676 P000.0025;16965 P001.0349;17195 P000.0303;18674 P001.0334;18787 P000.0304;22217 P001.035\
    0;22390 P000.0307;22950 P001.0336;23069 P000.0308;19138 P001.0351;19290 P000.0311;23002 P001.0\
    338;23113 P000.0312;26314 P001.0352;26380 P000.0315;27116 P001.0340;27194 P000.0316;24926 P001\
    .0353;25014 P000.0319;27331 P001.0342;27372 P001.0320;28586 P001.0354;28652 P001.0323;29267 P0\
    01.0344;29345 P001.0324;27963 P001.0355;28029 P001.0327;29411 P001.0346;29489 P001.0328;30023 \
    P001.0356;30066 P001.0331;30143 P001.0348;30234 P001.0332"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05672 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-141817) 4194304, degreeTerms% "05672 1;0567\
    5 -1;18048 -1;18274 -1;19014 -1;19194 -1;22217 -1;22390 -1;22950 -1;23069 -1;25661 -1;2572\
    0 -1;26154 -1;26275 -1;26314 -1;26380 -1;27116 -1;27194 -1;27503 -1;27603 -1;27807 -1;2792\
    7 -1;28586 -1;28652 -1;29267 -1;29345 -1;29752 -1;29818 -1;29940 -1;29986 -1;30023 -1;3006\
    6 -1;30143 -1;30234 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05675 P000.0025;18048 P001.0357;18274 P000.0305;19014 P001.0335;19194 P000.0306;22217 P001.035\
    0;22390 P000.0307;22950 P001.0336;23069 P000.0308;25661 P001.0358;25720 P000.0313;26154 P001.0\
    339;26275 P000.0314;26314 P001.0352;26380 P000.0315;27116 P001.0340;27194 P000.0316;27503 P001\
    .0359;27603 P001.0321;27807 P001.0343;27927 P001.0322;28586 P001.0354;28652 P001.0323;29267 P0\
    01.0344;29345 P001.0324;29752 P001.0360;29818 P001.0329;29940 P001.0347;29986 P001.0330;30023 \
    P001.0356;30066 P001.0331;30143 P001.0348;30234 P001.0332"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05672 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-113377) 4194304, degreeTerms% "05672 1;0567\
    4 -1;18112 -1;18336 -1;22262 -1;22429 -1;19138 -1;19290 -1;23002 -1;23113 -1;25661 -1;2572\
    0 -1;26154 -1;26275 -1;26314 -1;26380 -1;27116 -1;27194 -1;27633 -1;27688 -1;28707 -1;2877\
    3 -1;27963 -1;28029 -1;29411 -1;29489 -1;29752 -1;29818 -1;29940 -1;29986 -1;30023 -1;3006\
    6 -1;30143 -1;30234 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05674 P000.0025;18112 P001.0361;18336 P000.0309;22262 P001.0337;22429 P000.0310;19138 P001.035\
    1;19290 P000.0311;23002 P001.0338;23113 P000.0312;25661 P001.0358;25720 P000.0313;26154 P001.0\
    339;26275 P000.0314;26314 P001.0352;26380 P000.0315;27116 P001.0340;27194 P000.0316;27633 P001\
    .0362;27688 P001.0325;28707 P001.0345;28773 P001.0326;27963 P001.0355;28029 P001.0327;29411 P0\
    01.0346;29489 P001.0328;29752 P001.0360;29818 P001.0329;29940 P001.0347;29986 P001.0330;30023 \
    P001.0356;30066 P001.0331;30143 P001.0348;30234 P001.0332"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05672 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (268531) 8388608, degreeTerms% "05672 1;0567\
    3 -1;24511 -1;24594 -1;24883 -1;24982 -1;24926 -1;25014 -1;27331 -1;27372 -1;27503 -1;2760\
    3 -1;27807 -1;27927 -1;28586 -1;28652 -1;29267 -1;29345 -1;27633 -1;27688 -1;28707 -1;2877\
    3 -1;27963 -1;28029 -1;29411 -1;29489 -1;29752 -1;29818 -1;29940 -1;29986 -1;30023 -1;3006\
    6 -1;30143 -1;30234 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05673 P000.0025;24511 P001.0363;24594 P000.0317;24883 P001.0341;24982 P000.0318;24926 P001.035\
    3;25014 P000.0319;27331 P001.0342;27372 P001.0320;27503 P001.0359;27603 P001.0321;27807 P001.0\
    343;27927 P001.0322;28586 P001.0354;28652 P001.0323;29267 P001.0344;29345 P001.0324;27633 P001\
    .0362;27688 P001.0325;28707 P001.0345;28773 P001.0326;27963 P001.0355;28029 P001.0327;29411 P0\
    01.0346;29489 P001.0328;29752 P001.0360;29818 P001.0329;29940 P001.0347;29986 P001.0330;30023 \
    P001.0356;30066 P001.0331;30143 P001.0348;30234 P001.0332"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02779 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (477099) 16777216, degreeTerms% "02779 1;0278\
    3 -1;05685 -1;07710 -1;07847 -1;10725 -1;09712 -1;10724 -1;13010 -1;13825 -1;10050 -1;1313\
    0 -1;11235 -1;14011 -1;13570 -1;14009 -1;14875 -1;15124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02783 P000.0000;05685 P000.0029;07710 P000.0026;09712 P000.0036;10724 P000.0028;07847 P000.000\
    3;10725 P000.0004;13010 P000.0007;13825 P000.0008;10050 P000.0019;13130 P000.0020;13570 P000.0\
    037;14009 P000.0300;11235 P000.0011;14011 P000.0012;14875 P000.0015;15124 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02779 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-208143) 16777216, degreeTerms% "02779 1;02784 -\
    1;05684 -1;07710 -1;09710 -1;10725 -1;07845 -1;10724 -1;13009 -1;13825 -1;10047 -1;13130 -1;13\
    571 -1;14011 -1;11232 -1;14009 -1;14872 -1;15124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02784 P000.0000;05684 P000.0025;07710 P000.0026;07845 P000.0027;10724 P000.0028;09710 P000.000\
    2;10725 P000.0004;13009 P000.0006;13825 P000.0008;10047 P000.0018;13130 P000.0020;11232 P000.0\
    299;14009 P000.0300;13571 P000.0010;14011 P000.0012;14872 P000.0014;15124 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02779 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (10845) 67108864, degreeTerms% "02779 1;0278\
    1 -1;06261 -1;07847 -1;09710 -1;10725 -1;12519 -1;13010 -1;13009 -1;13825 -1;10311 -1;1123\
    5 -1;13571 -1;14011 -1;14650 -1;14875 -1;14872 -1;15124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02781 P000.0000;06261 P000.0001;09710 P000.0002;07847 P000.0003;10725 P000.0004;12519 P000.004\
    6;13009 P000.0006;13010 P000.0007;13825 P000.0008;10311 P000.0034;13571 P000.0010;11235 P000.0\
    011;14011 P000.0012;14650 P000.0047;14872 P000.0014;14875 P000.0015;15124 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02779 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2101921) 67108864, degreeTerms% "02779 1;0\
    2782 -1;06260 -1;09712 -1;07845 -1;10724 -1;12519 -1;13010 -1;13009 -1;13825 -1;10310 -1;1\
    3570 -1;11232 -1;14009 -1;14650 -1;14875 -1;14872 -1;15124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02782 P000.0000;06260 P000.0032;07845 P000.0027;09712 P000.0036;10724 P000.0028;12519 P000.004\
    6;13009 P000.0006;13010 P000.0007;13825 P000.0008;10310 P000.0040;11232 P000.0299;13570 P000.0\
    037;14009 P000.0300;14650 P000.0047;14872 P000.0014;14875 P000.0015;15124 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02779 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-384285) 67108864, degreeTerms% "02779 1;02780 \
    -1;08335 -1;10050 -1;10047 -1;13130 -1;10311 -1;11235 -1;13571 -1;14011 -1;10310 -1;13570 -1;1\
    1232 -1;14009 -1;14650 -1;14875 -1;14872 -1;15124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02780 P000.0000;08335 P000.0017;10047 P000.0018;10050 P000.0019;13130 P000.0020;10310 P000.004\
    0;11232 P000.0299;13570 P000.0037;14009 P000.0300;10311 P000.0034;13571 P000.0010;11235 P000.0\
    011;14011 P000.0012;14650 P000.0047;14872 P000.0014;14875 P000.0015;15124 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05679 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-902667) 33554432, degreeTerms% "05679 1;05\
    685 -1;16375 -1;17165 -1;17193 -1;18790 -1;18271 -1;19197 -1;22392 -1;23075 -1;18342 -1;22\
    428 -1;19289 -1;23111 -1;25722 -1;26281 -1;26379 -1;27195 -1;24596 -1;24985 -1;25013 -1;27\
    373 -1;27609 -1;27933 -1;28653 -1;29346 -1;27687 -1;28772 -1;28028 -1;29488 -1;29819 -1;29\
    987 -1;30065 -1;30235 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05685 P000.0025;16375 P000.0301;17165 P000.0302;17193 P000.0303;18790 P000.0304;18271 P000.030\
    5;19197 P000.0306;22392 P000.0307;23075 P000.0308;18342 P000.0309;22428 P000.0310;19289 P000.0\
    311;23111 P000.0312;25722 P001.0364;26281 P000.0314;26379 P000.0315;27195 P000.0316;24596 P000\
    .0317;24985 P000.0318;25013 P000.0319;27373 P001.0320;27609 P001.0321;27933 P001.0322;28653 P0\
    01.0323;29346 P001.0324;27687 P001.0325;28772 P001.0326;28028 P001.0327;29488 P001.0328;29819 \
    P001.0329;29987 P001.0330;30065 P001.0331;30235 P001.0332"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05679 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-185503) 4194304, degreeTerms% "05679 1;05684 -\
    1;16932 -1;17165 -1;18677 -1;18790 -1;19015 -1;19197 -1;22953 -1;23075 -1;22261 -1;22428 -1;23\
    000 -1;23111 -1;26160 -1;26281 -1;27117 -1;27195 -1;24884 -1;24985 -1;27334 -1;27373 -1;27811 \
    -1;27933 -1;29268 -1;29346 -1;28706 -1;28772 -1;29410 -1;29488 -1;29941 -1;29987 -1;30144 -1;3\
    0235 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05684 P000.0025;16932 P001.0365;17165 P000.0302;18677 P001.0334;18790 P000.0304;19015 P001.033\
    5;19197 P000.0306;22953 P001.0336;23075 P000.0308;22261 P001.0337;22428 P000.0310;23000 P001.0\
    338;23111 P000.0312;26160 P001.0339;26281 P000.0314;27117 P001.0340;27195 P000.0316;24884 P001\
    .0366;24985 P000.0318;27334 P001.0342;27373 P001.0320;27811 P001.0343;27933 P001.0322;29268 P0\
    01.0344;29346 P001.0324;28706 P001.0345;28772 P001.0326;29410 P001.0346;29488 P001.0328;29941 \
    P001.0347;29987 P001.0330;30144 P001.0348;30235 P001.0332"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05679 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1170373) 33554432, degreeTerms% "05679 1;0\
    5683 -1;16963 -1;17193 -1;18677 -1;18790 -1;22220 -1;22392 -1;22953 -1;23075 -1;19137 -1;1\
    9289 -1;23000 -1;23111 -1;26312 -1;26379 -1;27117 -1;27195 -1;24925 -1;25013 -1;27334 -1;2\
    7373 -1;28587 -1;28653 -1;29268 -1;29346 -1;27961 -1;28028 -1;29410 -1;29488 -1;30022 -1;3\
    0065 -1;30144 -1;30235 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05683 P000.0025;16963 P001.0349;17193 P000.0303;18677 P001.0334;18790 P000.0304;22220 P001.035\
    0;22392 P000.0307;22953 P001.0336;23075 P000.0308;19137 P001.0351;19289 P000.0311;23000 P001.0\
    338;23111 P000.0312;26312 P001.0352;26379 P000.0315;27117 P001.0340;27195 P000.0316;24925 P001\
    .0353;25013 P000.0319;27334 P001.0342;27373 P001.0320;28587 P001.0354;28653 P001.0323;29268 P0\
    01.0344;29346 P001.0324;27961 P001.0355;28028 P001.0327;29410 P001.0346;29488 P001.0328;30022 \
    P001.0356;30065 P001.0331;30144 P001.0348;30235 P001.0332"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06064




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05679 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-11131993) 67108864, degreeTerms% "05679 1;0\
    5682 -1;18045 -1;18271 -1;19015 -1;19197 -1;22220 -1;22392 -1;22953 -1;23075 -1;25659 -1;2\
    5722 -1;26160 -1;26281 -1;26312 -1;26379 -1;27117 -1;27195 -1;27509 -1;27609 -1;27811 -1;2\
    7933 -1;28587 -1;28653 -1;29268 -1;29346 -1;29753 -1;29819 -1;29941 -1;29987 -1;30022 -1;3\
    0065 -1;30144 -1;30235 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05682 P000.0025;18045 P001.0357;18271 P000.0305;19015 P001.0335;19197 P000.0306;22220 P001.035\
    0;22392 P000.0307;22953 P001.0336;23075 P000.0308;25659 P001.0358;25722 P001.0364;26160 P001.0\
    339;26281 P000.0314;26312 P001.0352;26379 P000.0315;27117 P001.0340;27195 P000.0316;27509 P001\
    .0359;27609 P001.0321;27811 P001.0343;27933 P001.0322;28587 P001.0354;28653 P001.0323;29268 P0\
    01.0344;29346 P001.0324;29753 P001.0360;29819 P001.0329;29941 P001.0347;29987 P001.0330;30022 \
    P001.0356;30065 P001.0331;30144 P001.0348;30235 P001.0332"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05679 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-8232529) 67108864, degreeTerms% "05679 1;05\
    681 -1;18118 -1;18342 -1;22261 -1;22428 -1;19137 -1;19289 -1;23000 -1;23111 -1;25659 -1;25\
    722 -1;26160 -1;26281 -1;26312 -1;26379 -1;27117 -1;27195 -1;27631 -1;27687 -1;28706 -1;28\
    772 -1;27961 -1;28028 -1;29410 -1;29488 -1;29753 -1;29819 -1;29941 -1;29987 -1;30022 -1;30\
    065 -1;30144 -1;30235 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05681 P000.0025;18118 P001.0361;18342 P000.0309;22261 P001.0337;22428 P000.0310;19137 P001.035\
    1;19289 P000.0311;23000 P001.0338;23111 P000.0312;25659 P001.0358;25722 P001.0364;26160 P001.0\
    339;26281 P000.0314;26312 P001.0352;26379 P000.0315;27117 P001.0340;27195 P000.0316;27631 P001\
    .0362;27687 P001.0325;28706 P001.0345;28772 P001.0326;27961 P001.0355;28028 P001.0327;29410 P0\
    01.0346;29488 P001.0328;29753 P001.0360;29819 P001.0329;29941 P001.0347;29987 P001.0330;30022 \
    P001.0356;30065 P001.0331;30144 P001.0348;30235 P001.0332"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨701, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05679 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-298523) 16777216, degreeTerms% "05679 1;05680 -\
    1;24513 -1;24596 -1;24884 -1;24985 -1;24925 -1;25013 -1;27334 -1;27373 -1;27509 -1;27609 -1;27\
    811 -1;27933 -1;28587 -1;28653 -1;29268 -1;29346 -1;27631 -1;27687 -1;28706 -1;28772 -1;27961 \
    -1;28028 -1;29410 -1;29488 -1;29753 -1;29819 -1;29941 -1;29987 -1;30022 -1;30065 -1;30144 -1;3\
    0235 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05680 P000.0025;24513 P001.0363;24596 P000.0317;24884 P001.0366;24985 P000.0318;24925 P001.035\
    3;25013 P000.0319;27334 P001.0342;27373 P001.0320;27509 P001.0359;27609 P001.0321;27811 P001.0\
    343;27933 P001.0322;28587 P001.0354;28653 P001.0323;29268 P001.0344;29346 P001.0324;27631 P001\
    .0362;27687 P001.0325;28706 P001.0345;28772 P001.0326;27961 P001.0355;28028 P001.0327;29410 P0\
    01.0346;29488 P001.0328;29753 P001.0360;29819 P001.0329;29941 P001.0347;29987 P001.0330;30022 \
    P001.0356;30065 P001.0331;30144 P001.0348;30235 P001.0332"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00701.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02800 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-489817) 67108864, degreeTerms% "02800 1;02805 -\
    1;05692 -1;07872 -1;07916 -1;10732 -1;10057 -1;11261 -1;13144 -1;14056 -1;10116 -1;13194 -1;11\
    346 -1;14108 -1;14604 -1;14886 -1;14961 -1;15294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02805 P000.0048;05692 P000.0049;07872 P000.0050;07916 P000.0051;10732 P000.0052;10057 P000.005\
    3;11261 P000.0054;13144 P000.0055;14056 P000.0056;10116 P000.0057;13194 P000.0058;11346 P000.0\
    059;14108 P000.0060;14604 P000.0061;14886 P000.0062;14961 P000.0063;15294 P000.0064"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02800 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-123411) 33554432, degreeTerms% "02800 1;02804 -\
    1;06408 -1;07872 -1;10220 -1;10732 -1;10416 -1;11261 -1;13627 -1;14056 -1;12649 -1;13194 -1;13\
    667 -1;14108 -1;14687 -1;14886 -1;15132 -1;15294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02804 P000.0048;06408 P000.0065;07872 P000.0050;10220 P000.0087;10732 P000.0052;10416 P000.006\
    7;11261 P000.0054;13627 P000.0088;14056 P000.0056;12649 P000.0089;13194 P000.0058;13667 P000.0\
    070;14108 P000.0060;14687 P000.0090;14886 P000.0062;15132 P000.0072;15294 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02800 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-36001) 8388608, degreeTerms% "02800 1;02803 -1;\
    06590 -1;07916 -1;10220 -1;10732 -1;12592 -1;13144 -1;13627 -1;14056 -1;10661 -1;11346 -1;1366\
    7 -1;14108 -1;14786 -1;14961 -1;15132 -1;15294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02803 P000.0048;06590 P000.0073;07916 P000.0051;10220 P000.0087;10732 P000.0052;12592 P000.007\
    4;13144 P000.0055;13627 P000.0088;14056 P000.0056;10661 P000.0075;11346 P000.0059;13667 P000.0\
    070;14108 P000.0060;14786 P000.0076;14961 P000.0063;15132 P000.0072;15294 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02800 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-436131) 67108864, degreeTerms% "02800 1;02802 -\
    1;08808 -1;10057 -1;10416 -1;11261 -1;12592 -1;13144 -1;13627 -1;14056 -1;13603 -1;14604 -1;14\
    687 -1;14886 -1;14786 -1;14961 -1;15132 -1;15294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02802 P000.0048;08808 P000.0077;10057 P000.0053;10416 P000.0067;11261 P000.0054;12592 P000.007\
    4;13144 P000.0055;13627 P000.0088;14056 P000.0056;13603 P000.0078;14604 P000.0061;14687 P000.0\
    090;14886 P000.0062;14786 P000.0076;14961 P000.0063;15132 P000.0072;15294 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02800 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-159123) 33554432, degreeTerms% "02800 1;02801 -\
    1;08843 -1;10116 -1;12649 -1;13194 -1;10661 -1;11346 -1;13667 -1;14108 -1;13603 -1;14604 -1;14\
    687 -1;14886 -1;14786 -1;14961 -1;15132 -1;15294 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02801 P000.0048;08843 P000.0079;10116 P000.0057;12649 P000.0089;13194 P000.0058;10661 P000.007\
    5;11346 P000.0059;13667 P000.0070;14108 P000.0060;13603 P000.0078;14604 P000.0061;14687 P000.0\
    090;14886 P000.0062;14786 P000.0076;14961 P000.0063;15132 P000.0072;15294 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05686 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-557411) 67108864, degreeTerms% "05686 1;05692 -\
    1;16376 -1;17197 -1;17205 -1;18791 -1;18343 -1;19293 -1;22435 -1;23118 -1;18353 -1;22444 -1;19\
    308 -1;23127 -1;25726 -1;26382 -1;26394 -1;27247 -1;24599 -1;25017 -1;25024 -1;27374 -1;27690 \
    -1;28031 -1;28853 -1;29582 -1;27701 -1;28864 -1;28043 -1;29594 -1;29866 -1;30158 -1;30170 -1;3\
    0272 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05692 P000.0049;16376 P001.0367;17197 P001.0368;17205 P001.0369;18791 P001.0370;18343 P001.037\
    1;19293 P001.0372;22435 P001.0373;23118 P001.0374;18353 P001.0375;22444 P001.0376;19308 P001.0\
    377;23127 P001.0378;25726 P001.0379;26382 P001.0380;26394 P001.0381;27247 P001.0382;24599 P001\
    .0383;25017 P001.0384;25024 P001.0385;27374 P001.0386;27690 P001.0387;28031 P001.0388;28853 P0\
    01.0389;29582 P001.0390;27701 P001.0391;28864 P001.0392;28043 P001.0393;29594 P001.0394;29866 \
    P001.0395;30158 P001.0396;30170 P001.0397;30272 P001.0398"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05686 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-107591) 33554432, degreeTerms% "05686 1;05691 -\
    1;16969 -1;17197 -1;18678 -1;18791 -1;19143 -1;19293 -1;23010 -1;23118 -1;22281 -1;22444 -1;23\
    021 -1;23127 -1;26316 -1;26382 -1;27196 -1;27247 -1;24931 -1;25017 -1;27336 -1;27374 -1;27965 \
    -1;28031 -1;29491 -1;29582 -1;28786 -1;28864 -1;29503 -1;29594 -1;30067 -1;30158 -1;30236 -1;3\
    0272 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05691 P000.0049;16969 P001.0399;17197 P001.0368;18678 P001.0400;18791 P001.0370;19143 P001.040\
    1;19293 P001.0372;23010 P001.0402;23118 P001.0374;22281 P001.0403;22444 P001.0376;23021 P001.0\
    404;23127 P001.0378;26316 P001.0405;26382 P001.0380;27196 P001.0406;27247 P001.0382;24931 P001\
    .0407;25017 P001.0384;27336 P001.0408;27374 P001.0386;27965 P001.0409;28031 P001.0388;29491 P0\
    01.0410;29582 P001.0390;28786 P001.0411;28864 P001.0392;29503 P001.0412;29594 P001.0394;30067 \
    P001.0413;30158 P001.0396;30236 P001.0414;30272 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05686 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (36711) 8388608, degreeTerms% "05686 1;0569\
    0 -1;16978 -1;17205 -1;18678 -1;18791 -1;22271 -1;22435 -1;23010 -1;23118 -1;19162 -1;1930\
    8 -1;23021 -1;23127 -1;26337 -1;26394 -1;27196 -1;27247 -1;24941 -1;25024 -1;27336 -1;2737\
    4 -1;28775 -1;28853 -1;29491 -1;29582 -1;27986 -1;28043 -1;29503 -1;29594 -1;30079 -1;3017\
    0 -1;30236 -1;30272 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05690 P000.0049;16978 P001.0415;17205 P001.0369;18678 P001.0400;18791 P001.0370;22271 P001.041\
    6;22435 P001.0373;23010 P001.0402;23118 P001.0374;19162 P001.0417;19308 P001.0377;23021 P001.0\
    404;23127 P001.0378;26337 P001.0418;26394 P001.0381;27196 P001.0406;27247 P001.0382;24941 P001\
    .0419;25024 P001.0385;27336 P001.0408;27374 P001.0386;28775 P001.0420;28853 P001.0389;29491 P0\
    01.0410;29582 P001.0390;27986 P001.0421;28043 P001.0393;29503 P001.0412;29594 P001.0394;30079 \
    P001.0422;30170 P001.0397;30236 P001.0414;30272 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05686 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-506565) 67108864, degreeTerms% "05686 1;05\
    689 -1;18164 -1;18343 -1;19143 -1;19293 -1;22271 -1;22435 -1;23010 -1;23118 -1;25705 -1;25\
    726 -1;26316 -1;26382 -1;26337 -1;26394 -1;27196 -1;27247 -1;27635 -1;27690 -1;27965 -1;28\
    031 -1;28775 -1;28853 -1;29491 -1;29582 -1;29820 -1;29866 -1;30067 -1;30158 -1;30079 -1;30\
    170 -1;30236 -1;30272 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05689 P000.0049;18164 P001.0423;18343 P001.0371;19143 P001.0401;19293 P001.0372;22271 P001.041\
    6;22435 P001.0373;23010 P001.0402;23118 P001.0374;25705 P001.0424;25726 P001.0379;26316 P001.0\
    405;26382 P001.0380;26337 P001.0418;26394 P001.0381;27196 P001.0406;27247 P001.0382;27635 P001\
    .0425;27690 P001.0387;27965 P001.0409;28031 P001.0388;28775 P001.0420;28853 P001.0389;29491 P0\
    01.0410;29582 P001.0390;29820 P001.0426;29866 P001.0395;30067 P001.0413;30158 P001.0396;30079 \
    P001.0422;30170 P001.0397;30236 P001.0414;30272 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05686 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1042571) 67108864, degreeTerms% "05686 1;0\
    5688 -1;18172 -1;18353 -1;22281 -1;22444 -1;19162 -1;19308 -1;23021 -1;23127 -1;25705 -1;2\
    5726 -1;26316 -1;26382 -1;26337 -1;26394 -1;27196 -1;27247 -1;27654 -1;27701 -1;28786 -1;2\
    8864 -1;27986 -1;28043 -1;29503 -1;29594 -1;29820 -1;29866 -1;30067 -1;30158 -1;30079 -1;3\
    0170 -1;30236 -1;30272 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05688 P000.0049;18172 P001.0427;18353 P001.0375;22281 P001.0403;22444 P001.0376;19162 P001.041\
    7;19308 P001.0377;23021 P001.0404;23127 P001.0378;25705 P001.0424;25726 P001.0379;26316 P001.0\
    405;26382 P001.0380;26337 P001.0418;26394 P001.0381;27196 P001.0406;27247 P001.0382;27654 P001\
    .0428;27701 P001.0391;28786 P001.0411;28864 P001.0392;27986 P001.0421;28043 P001.0393;29503 P0\
    01.0412;29594 P001.0394;29820 P001.0426;29866 P001.0395;30067 P001.0413;30158 P001.0396;30079 \
    P001.0422;30170 P001.0397;30236 P001.0414;30272 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05686 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (535649) 67108864, degreeTerms% "05686 1;05687 -\
    1;24516 -1;24599 -1;24931 -1;25017 -1;24941 -1;25024 -1;27336 -1;27374 -1;27635 -1;27690 -1;27\
    965 -1;28031 -1;28775 -1;28853 -1;29491 -1;29582 -1;27654 -1;27701 -1;28786 -1;28864 -1;27986 \
    -1;28043 -1;29503 -1;29594 -1;29820 -1;29866 -1;30067 -1;30158 -1;30079 -1;30170 -1;30236 -1;3\
    0272 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05687 P000.0049;24516 P001.0429;24599 P001.0383;24931 P001.0407;25017 P001.0384;24941 P001.041\
    9;25024 P001.0385;27336 P001.0408;27374 P001.0386;27635 P001.0425;27690 P001.0387;27965 P001.0\
    409;28031 P001.0388;28775 P001.0420;28853 P001.0389;29491 P001.0410;29582 P001.0390;27654 P001\
    .0428;27701 P001.0391;28786 P001.0411;28864 P001.0392;27986 P001.0421;28043 P001.0393;29503 P0\
    01.0412;29594 P001.0394;29820 P001.0426;29866 P001.0395;30067 P001.0413;30158 P001.0396;30079 \
    P001.0422;30170 P001.0397;30236 P001.0414;30272 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-69757) 8388608, degreeTerms% "02815 1;0281\
    8 -1;05697 -1;07878 -2;10737 -1;10069 -2;11274 -2;13150 -2;14063 -2;14614 -1;14905 -2;1529\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02818 P000.0080;05697 P000.0049;07878 P000.0050;07878 P000.0051;10737 P000.0052;10069 P000.005\
    3;11274 P000.0054;13150 P000.0055;14063 P000.0056;10069 P000.0057;13150 P000.0058;11274 P000.0\
    059;14063 P000.0060;14614 P000.0081;14905 P000.0062;14905 P000.0082;15299 P000.0064"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1167345) 67108864, degreeTerms% "02815 1;0\
    2817 -1;06436 -1;07878 -1;10225 -1;10737 -1;10451 -1;11274 -1;13634 -2;14063 -2;12599 -1;1\
    3150 -1;14701 -1;14905 -1;15137 -1;15299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02817 P000.0080;06436 P000.0065;07878 P000.0050;10225 P000.0066;10737 P000.0052;10451 P000.006\
    7;11274 P000.0054;13634 P000.0068;14063 P000.0056;12599 P000.0069;13150 P000.0058;13634 P000.0\
    070;14063 P000.0060;14701 P000.0071;14905 P000.0062;15137 P000.0072;15299 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06064
end
end
end

/- ENReplay.Batches.Degree.B0095 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows06080




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1167345) 67108864, degreeTerms% "02815 1;02817 \
    -1;06436 -1;07878 -1;10225 -1;10737 -1;12599 -1;13150 -1;13634 -2;14063 -2;10451 -1;11274 -1;1\
    4701 -1;14905 -1;15137 -1;15299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02817 P000.0080;06436 P000.0065;07878 P000.0050;10225 P000.0066;10737 P000.0052;10451 P000.006\
    7;11274 P000.0054;13634 P000.0068;14063 P000.0056;12599 P000.0069;13150 P000.0058;13634 P000.0\
    070;14063 P000.0060;14701 P000.0071;14905 P000.0062;15137 P000.0072;15299 P000.0064"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-472391) 67108864, degreeTerms% "02815 1;02816 -\
    1;08815 -1;10069 -1;10451 -1;11274 -1;12599 -1;13150 -1;13634 -1;14063 -1;13609 -1;14614 -1;14\
    701 -2;14905 -2;15137 -1;15299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02816 P000.0080;08815 P000.0077;10069 P000.0053;10451 P000.0067;11274 P000.0054;12599 P000.007\
    4;13150 P000.0055;13634 P000.0068;14063 P000.0056;13609 P000.0078;14614 P000.0081;14701 P000.0\
    071;14905 P000.0062;14701 P000.0076;14905 P000.0082;15137 P000.0072;15299 P000.0064"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02815 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-472391) 67108864, degreeTerms% "02815 1;02816 -\
    1;08815 -1;10069 -1;12599 -1;13150 -1;10451 -1;11274 -1;13634 -1;14063 -1;13609 -1;14614 -1;14\
    701 -2;14905 -2;15137 -1;15299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02816 P000.0080;08815 P000.0077;10069 P000.0053;10451 P000.0067;11274 P000.0054;12599 P000.007\
    4;13150 P000.0055;13634 P000.0068;14063 P000.0056;13609 P000.0078;14614 P000.0081;14701 P000.0\
    071;14905 P000.0062;14701 P000.0076;14905 P000.0082;15137 P000.0072;15299 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-635743) 67108864, degreeTerms% "05693 1;05697 -\
    1;16377 -1;17198 -2;18792 -1;18345 -2;19295 -2;22436 -2;23119 -2;25728 -1;26385 -2;27248 -1;24\
    600 -1;25018 -2;27375 -1;27693 -2;28034 -2;28854 -2;29583 -2;29867 -1;30159 -2;30273 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05697 P000.0049;16377 P001.0367;17198 P001.0368;17198 P001.0369;18792 P001.0370;18345 P001.037\
    1;19295 P001.0372;22436 P001.0373;23119 P001.0374;18345 P001.0375;22436 P001.0376;19295 P001.0\
    377;23119 P001.0378;25728 P001.0430;26385 P001.0380;26385 P001.0431;27248 P001.0382;24600 P001\
    .0383;25018 P001.0384;25018 P001.0385;27375 P001.0386;27693 P001.0387;28034 P001.0388;28854 P0\
    01.0389;29583 P001.0390;27693 P001.0432;28854 P001.0392;28034 P001.0433;29583 P001.0394;29867 \
    P001.0395;30159 P001.0396;30159 P001.0397;30273 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (314777) 16777216, degreeTerms% "05693 1;0569\
    6 -1;16970 -1;17198 -1;18679 -1;18792 -1;19145 -1;19295 -1;23011 -2;23119 -2;22272 -1;2243\
    6 -1;26318 -1;26385 -1;27197 -1;27248 -1;24932 -1;25018 -1;27337 -1;27375 -1;27967 -1;2803\
    4 -1;29492 -2;29583 -2;28776 -1;28854 -1;30068 -1;30159 -1;30237 -1;30273 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05696 P001.0434;16970 P001.0399;17198 P001.0368;18679 P001.0400;18792 P001.0370;19145 P001.040\
    1;19295 P001.0372;23011 P001.0402;23119 P001.0374;22272 P001.0403;22436 P001.0376;23011 P001.0\
    404;23119 P001.0378;26318 P001.0405;26385 P001.0380;27197 P001.0406;27248 P001.0382;24932 P001\
    .0407;25018 P001.0384;27337 P001.0408;27375 P001.0386;27967 P001.0409;28034 P001.0388;29492 P0\
    01.0410;29583 P001.0390;28776 P001.0411;28854 P001.0392;29492 P001.0412;29583 P001.0394;30068 \
    P001.0413;30159 P001.0396;30237 P001.0414;30273 P001.0398"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (314777) 16777216, degreeTerms% "05693 1;0569\
    6 -1;16970 -1;17198 -1;18679 -1;18792 -1;22272 -1;22436 -1;23011 -2;23119 -2;19145 -1;1929\
    5 -1;26318 -1;26385 -1;27197 -1;27248 -1;24932 -1;25018 -1;27337 -1;27375 -1;28776 -1;2885\
    4 -1;29492 -2;29583 -2;27967 -1;28034 -1;30068 -1;30159 -1;30237 -1;30273 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05696 P001.0434;16970 P001.0399;17198 P001.0368;18679 P001.0400;18792 P001.0370;19145 P001.040\
    1;19295 P001.0372;23011 P001.0402;23119 P001.0374;22272 P001.0403;22436 P001.0376;23011 P001.0\
    404;23119 P001.0378;26318 P001.0405;26385 P001.0380;27197 P001.0406;27248 P001.0382;24932 P001\
    .0407;25018 P001.0384;27337 P001.0408;27375 P001.0386;27967 P001.0409;28034 P001.0388;29492 P0\
    01.0410;29583 P001.0390;28776 P001.0411;28854 P001.0392;29492 P001.0412;29583 P001.0394;30068 \
    P001.0413;30159 P001.0396;30237 P001.0414;30273 P001.0398"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-25461) 33554432, degreeTerms% "05693 1;0569\
    5 -1;18165 -1;18345 -1;19145 -1;19295 -1;22272 -1;22436 -1;23011 -1;23119 -1;25706 -1;2572\
    8 -1;26318 -2;26385 -2;27197 -1;27248 -1;27637 -1;27693 -1;27967 -1;28034 -1;28776 -1;2885\
    4 -1;29492 -1;29583 -1;29821 -1;29867 -1;30068 -2;30159 -2;30237 -1;30273 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05695 P001.0434;18165 P001.0423;18345 P001.0371;19145 P001.0401;19295 P001.0372;22272 P001.041\
    6;22436 P001.0373;23011 P001.0402;23119 P001.0374;25706 P001.0424;25728 P001.0430;26318 P001.0\
    405;26385 P001.0380;26318 P001.0418;26385 P001.0431;27197 P001.0406;27248 P001.0382;27637 P001\
    .0425;27693 P001.0387;27967 P001.0409;28034 P001.0388;28776 P001.0420;28854 P001.0389;29492 P0\
    01.0410;29583 P001.0390;29821 P001.0426;29867 P001.0395;30068 P001.0413;30159 P001.0396;30068 \
    P001.0422;30159 P001.0397;30237 P001.0414;30273 P001.0398"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-25461) 33554432, degreeTerms% "05693 1;0569\
    5 -1;18165 -1;18345 -1;22272 -1;22436 -1;19145 -1;19295 -1;23011 -1;23119 -1;25706 -1;2572\
    8 -1;26318 -2;26385 -2;27197 -1;27248 -1;27637 -1;27693 -1;28776 -1;28854 -1;27967 -1;2803\
    4 -1;29492 -1;29583 -1;29821 -1;29867 -1;30068 -2;30159 -2;30237 -1;30273 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05695 P001.0434;18165 P001.0423;18345 P001.0371;19145 P001.0401;19295 P001.0372;22272 P001.041\
    6;22436 P001.0373;23011 P001.0402;23119 P001.0374;25706 P001.0424;25728 P001.0430;26318 P001.0\
    405;26385 P001.0380;26318 P001.0418;26385 P001.0431;27197 P001.0406;27248 P001.0382;27637 P001\
    .0425;27693 P001.0387;27967 P001.0409;28034 P001.0388;28776 P001.0420;28854 P001.0389;29492 P0\
    01.0410;29583 P001.0390;29821 P001.0426;29867 P001.0395;30068 P001.0413;30159 P001.0396;30068 \
    P001.0422;30159 P001.0397;30237 P001.0414;30273 P001.0398"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05693 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (56767) 16777216, degreeTerms% "05693 1;05694 -1;\
    24517 -1;24600 -1;24932 -2;25018 -2;27337 -1;27375 -1;27637 -2;27693 -2;27967 -2;28034 -2;2877\
    6 -2;28854 -2;29492 -2;29583 -2;29821 -1;29867 -1;30068 -2;30159 -2;30237 -1;30273 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05694 P000.0049;24517 P001.0429;24600 P001.0383;24932 P001.0407;25018 P001.0384;24932 P001.041\
    9;25018 P001.0385;27337 P001.0408;27375 P001.0386;27637 P001.0425;27693 P001.0387;27967 P001.0\
    409;28034 P001.0388;28776 P001.0420;28854 P001.0389;29492 P001.0410;29583 P001.0390;27637 P001\
    .0428;27693 P001.0432;28776 P001.0411;28854 P001.0392;27967 P001.0421;28034 P001.0433;29492 P0\
    01.0412;29583 P001.0394;29821 P001.0426;29867 P001.0395;30068 P001.0413;30159 P001.0396;30068 \
    P001.0422;30159 P001.0397;30237 P001.0414;30273 P001.0398"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1425247) 67108864, degreeTerms% "02834 1;02839 \
    -1;05704 -1;07884 -1;07929 -1;10751 -1;10062 -1;11267 -1;13157 -1;14069 -1;10123 -1;13207 -1;1\
    1359 -1;14128 -1;14609 -1;14898 -1;14973 -1;15306 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02839 P000.0048;05704 P000.0049;07884 P000.0050;07929 P000.0051;10751 P000.0052;10062 P000.005\
    3;11267 P000.0054;13157 P000.0055;14069 P000.0056;10123 P000.0083;13207 P000.0058;11359 P000.0\
    059;14128 P000.0060;14609 P000.0084;14898 P000.0062;14973 P000.0063;15306 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1126167) 67108864, degreeTerms% "02834 1;0\
    2838 -1;06443 -1;07884 -1;10232 -1;10751 -1;10444 -1;11267 -1;13641 -1;14069 -1;12663 -1;1\
    3207 -1;13681 -1;14128 -1;14694 -1;14898 -1;15144 -1;15306 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02838 P000.0048;06443 P000.0065;07884 P000.0050;10232 P000.0066;10751 P000.0052;10444 P000.006\
    7;11267 P000.0054;13641 P000.0068;14069 P000.0056;12663 P000.0069;13207 P000.0058;13681 P000.0\
    070;14128 P000.0060;14694 P000.0071;14898 P000.0062;15144 P000.0072;15306 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-969621) 67108864, degreeTerms% "02834 1;02837 \
    -1;06604 -1;07929 -1;10232 -1;10751 -1;12606 -1;13157 -1;13641 -1;14069 -1;10668 -1;11359 -1;1\
    3681 -1;14128 -1;14793 -1;14973 -1;15144 -1;15306 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02837 P000.0048;06604 P000.0073;07929 P000.0051;10232 P000.0066;10751 P000.0052;12606 P000.007\
    4;13157 P000.0055;13641 P000.0068;14069 P000.0056;10668 P000.0075;11359 P000.0059;13681 P000.0\
    070;14128 P000.0060;14793 P000.0076;14973 P000.0063;15144 P000.0072;15306 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-292395) 67108864, degreeTerms% "02834 1;02836 \
    -1;08682 -1;10062 -1;10444 -1;11267 -1;12606 -1;13157 -1;13641 -1;14069 -1;13502 -1;14609 -1;1\
    4694 -1;14898 -1;14793 -1;14973 -1;15144 -1;15306 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02836 P000.0048;08682 P000.0077;10062 P000.0053;10444 P000.0067;11267 P000.0054;12606 P000.007\
    4;13157 P000.0055;13641 P000.0068;14069 P000.0056;13502 P000.0078;14609 P000.0084;14694 P000.0\
    071;14898 P000.0062;14793 P000.0076;14973 P000.0063;15144 P000.0072;15306 P000.0064"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02834 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-542699) 67108864, degreeTerms% "02834 1;02835 \
    -1;08850 -1;10123 -1;12663 -1;13207 -1;10668 -1;11359 -1;13681 -1;14128 -1;13502 -1;14609 -1;1\
    4694 -1;14898 -1;14793 -1;14973 -1;15144 -1;15306 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02835 P000.0048;08850 P000.0079;10123 P000.0083;12663 P000.0069;13207 P000.0058;10668 P000.007\
    5;11359 P000.0059;13681 P000.0070;14128 P000.0060;13502 P000.0078;14609 P000.0084;14694 P000.0\
    071;14898 P000.0062;14793 P000.0076;14973 P000.0063;15144 P000.0072;15306 P000.0064"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-648025) 33554432, degreeTerms% "05698 1;05\
    704 -1;16378 -1;17199 -1;17207 -1;18794 -1;18344 -1;19294 -1;22437 -1;23120 -1;18354 -1;22\
    446 -1;19310 -1;23130 -1;25727 -1;26384 -1;26396 -1;27249 -1;24602 -1;25019 -1;25028 -1;27\
    376 -1;27692 -1;28033 -1;28855 -1;29584 -1;27703 -1;28866 -1;28045 -1;29596 -1;29868 -1;30\
    160 -1;30172 -1;30274 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05704 P000.0049;16378 P001.0367;17199 P001.0368;17207 P001.0369;18794 P001.0370;18344 P001.037\
    1;19294 P001.0372;22437 P001.0373;23120 P001.0374;18354 P001.0435;22446 P001.0376;19310 P001.0\
    377;23130 P001.0378;25727 P001.0436;26384 P001.0380;26396 P001.0381;27249 P001.0382;24602 P001\
    .0383;25019 P001.0437;25028 P001.0385;27376 P001.0438;27692 P001.0387;28033 P001.0388;28855 P0\
    01.0389;29584 P001.0390;27703 P001.0391;28866 P001.0392;28045 P001.0393;29596 P001.0394;29868 \
    P001.0395;30160 P001.0396;30172 P001.0397;30274 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-309805) 33554432, degreeTerms% "05698 1;05\
    703 -1;16971 -1;17199 -1;18680 -1;18794 -1;19144 -1;19294 -1;23012 -1;23120 -1;22283 -1;22\
    446 -1;23023 -1;23130 -1;26317 -1;26384 -1;27198 -1;27249 -1;24934 -1;25019 -1;27339 -1;27\
    376 -1;27966 -1;28033 -1;29493 -1;29584 -1;28788 -1;28866 -1;29505 -1;29596 -1;30069 -1;30\
    160 -1;30238 -1;30274 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05703 P000.0049;16971 P001.0399;17199 P001.0368;18680 P001.0400;18794 P001.0370;19144 P001.040\
    1;19294 P001.0372;23012 P001.0402;23120 P001.0374;22283 P001.0403;22446 P001.0376;23023 P001.0\
    404;23130 P001.0378;26317 P001.0405;26384 P001.0380;27198 P001.0406;27249 P001.0382;24934 P001\
    .0407;25019 P001.0437;27339 P001.0408;27376 P001.0438;27966 P001.0409;28033 P001.0388;29493 P0\
    01.0410;29584 P001.0390;28788 P001.0411;28866 P001.0392;29505 P001.0412;29596 P001.0394;30069 \
    P001.0413;30160 P001.0396;30238 P001.0414;30274 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06096




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (265757) 16777216, degreeTerms% "05698 1;0570\
    2 -1;16980 -1;17207 -1;18680 -1;18794 -1;22273 -1;22437 -1;23012 -1;23120 -1;19163 -1;1931\
    0 -1;23023 -1;23130 -1;26338 -1;26396 -1;27198 -1;27249 -1;24944 -1;25028 -1;27339 -1;2737\
    6 -1;28777 -1;28855 -1;29493 -1;29584 -1;27988 -1;28045 -1;29505 -1;29596 -1;30081 -1;3017\
    2 -1;30238 -1;30274 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05702 P000.0049;16980 P001.0415;17207 P001.0369;18680 P001.0400;18794 P001.0370;22273 P001.041\
    6;22437 P001.0373;23012 P001.0402;23120 P001.0374;19163 P001.0417;19310 P001.0377;23023 P001.0\
    404;23130 P001.0378;26338 P001.0418;26396 P001.0381;27198 P001.0406;27249 P001.0382;24944 P001\
    .0419;25028 P001.0385;27339 P001.0408;27376 P001.0438;28777 P001.0420;28855 P001.0389;29493 P0\
    01.0410;29584 P001.0390;27988 P001.0421;28045 P001.0393;29505 P001.0412;29596 P001.0394;30081 \
    P001.0422;30172 P001.0397;30238 P001.0414;30274 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-147445) 8388608, degreeTerms% "05698 1;0570\
    1 -1;18156 -1;18344 -1;19144 -1;19294 -1;22273 -1;22437 -1;23012 -1;23120 -1;25697 -1;2572\
    7 -1;26317 -1;26384 -1;26338 -1;26396 -1;27198 -1;27249 -1;27636 -1;27692 -1;27966 -1;2803\
    3 -1;28777 -1;28855 -1;29493 -1;29584 -1;29822 -1;29868 -1;30069 -1;30160 -1;30081 -1;3017\
    2 -1;30238 -1;30274 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05701 P000.0049;18156 P001.0423;18344 P001.0371;19144 P001.0401;19294 P001.0372;22273 P001.041\
    6;22437 P001.0373;23012 P001.0402;23120 P001.0374;25697 P001.0424;25727 P001.0436;26317 P001.0\
    405;26384 P001.0380;26338 P001.0418;26396 P001.0381;27198 P001.0406;27249 P001.0382;27636 P001\
    .0425;27692 P001.0387;27966 P001.0409;28033 P001.0388;28777 P001.0420;28855 P001.0389;29493 P0\
    01.0410;29584 P001.0390;29822 P001.0426;29868 P001.0395;30069 P001.0413;30160 P001.0396;30081 \
    P001.0422;30172 P001.0397;30238 P001.0414;30274 P001.0398"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-548121) 67108864, degreeTerms% "05698 1;05700 -\
    1;18173 -1;18354 -1;22283 -1;22446 -1;19163 -1;19310 -1;23023 -1;23130 -1;25697 -1;25727 -1;26\
    317 -1;26384 -1;26338 -1;26396 -1;27198 -1;27249 -1;27656 -1;27703 -1;28788 -1;28866 -1;27988 \
    -1;28045 -1;29505 -1;29596 -1;29822 -1;29868 -1;30069 -1;30160 -1;30081 -1;30172 -1;30238 -1;3\
    0274 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05700 P000.0049;18173 P001.0427;18354 P001.0435;22283 P001.0403;22446 P001.0376;19163 P001.041\
    7;19310 P001.0377;23023 P001.0404;23130 P001.0378;25697 P001.0424;25727 P001.0436;26317 P001.0\
    405;26384 P001.0380;26338 P001.0418;26396 P001.0381;27198 P001.0406;27249 P001.0382;27656 P001\
    .0428;27703 P001.0391;28788 P001.0411;28866 P001.0392;27988 P001.0421;28045 P001.0393;29505 P0\
    01.0412;29596 P001.0394;29822 P001.0426;29868 P001.0395;30069 P001.0413;30160 P001.0396;30081 \
    P001.0422;30172 P001.0397;30238 P001.0414;30274 P001.0398"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05698 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (76979) 33554432, degreeTerms% "05698 1;0569\
    9 -1;24519 -1;24602 -1;24934 -1;25019 -1;24944 -1;25028 -1;27339 -1;27376 -1;27636 -1;2769\
    2 -1;27966 -1;28033 -1;28777 -1;28855 -1;29493 -1;29584 -1;27656 -1;27703 -1;28788 -1;2886\
    6 -1;27988 -1;28045 -1;29505 -1;29596 -1;29822 -1;29868 -1;30069 -1;30160 -1;30081 -1;3017\
    2 -1;30238 -1;30274 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05699 P000.0049;24519 P001.0429;24602 P001.0383;24934 P001.0407;25019 P001.0437;24944 P001.041\
    9;25028 P001.0385;27339 P001.0408;27376 P001.0438;27636 P001.0425;27692 P001.0387;27966 P001.0\
    409;28033 P001.0388;28777 P001.0420;28855 P001.0389;29493 P001.0410;29584 P001.0390;27656 P001\
    .0428;27703 P001.0391;28788 P001.0411;28866 P001.0392;27988 P001.0421;28045 P001.0393;29505 P0\
    01.0412;29596 P001.0394;29822 P001.0426;29868 P001.0395;30069 P001.0413;30160 P001.0396;30081 \
    P001.0422;30172 P001.0397;30238 P001.0414;30274 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1006261) 67108864, degreeTerms% "02855 1;02860 \
    -1;05711 -1;07891 -1;07922 -1;10758 -1;10083 -1;11280 -1;13163 -1;14075 -1;10069 -1;13201 -1;1\
    1313 -1;14121 -1;14614 -1;14912 -1;14966 -1;15313 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02860 P000.0048;05711 P000.0049;07891 P000.0050;07922 P000.0051;10758 P000.0052;10083 P000.005\
    3;11280 P000.0054;13163 P000.0055;14075 P000.0056;10069 P000.0083;13201 P000.0058;11313 P000.0\
    059;14121 P000.0060;14614 P000.0085;14912 P000.0062;14966 P000.0082;15313 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (60053) 67108864, degreeTerms% "02855 1;02859 -1;\
    06450 -1;07891 -1;10239 -1;10758 -1;10458 -1;11280 -1;13648 -1;14075 -1;12656 -1;13201 -1;1367\
    4 -1;14121 -1;14708 -1;14912 -1;15151 -1;15313 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02859 P000.0048;06450 P000.0065;07891 P000.0050;10239 P000.0066;10758 P000.0052;10458 P000.006\
    7;11280 P000.0054;13648 P000.0068;14075 P000.0056;12656 P000.0069;13201 P000.0058;13674 P000.0\
    070;14121 P000.0060;14708 P000.0071;14912 P000.0062;15151 P000.0072;15313 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-590525) 67108864, degreeTerms% "02855 1;02858 -\
    1;06597 -1;07922 -1;10239 -1;10758 -1;12613 -1;13163 -1;13648 -1;14075 -1;10633 -1;11313 -1;13\
    674 -1;14121 -1;14733 -1;14966 -1;15151 -1;15313 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02858 P000.0048;06597 P000.0073;07922 P000.0051;10239 P000.0066;10758 P000.0052;12613 P000.007\
    4;13163 P000.0055;13648 P000.0068;14075 P000.0056;10633 P000.0075;11313 P000.0059;13674 P000.0\
    070;14121 P000.0060;14733 P000.0076;14966 P000.0082;15151 P000.0072;15313 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-281439) 33554432, degreeTerms% "02855 1;02857 -\
    1;08822 -1;10083 -1;10458 -1;11280 -1;12613 -1;13163 -1;13648 -1;14075 -1;13509 -1;14614 -1;14\
    708 -1;14912 -1;14733 -1;14966 -1;15151 -1;15313 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02857 P000.0048;08822 P000.0077;10083 P000.0053;10458 P000.0067;11280 P000.0054;12613 P000.007\
    4;13163 P000.0055;13648 P000.0068;14075 P000.0056;13509 P000.0086;14614 P000.0085;14708 P000.0\
    071;14912 P000.0062;14733 P000.0076;14966 P000.0082;15151 P000.0072;15313 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02855 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-132013) 67108864, degreeTerms% "02855 1;02856 -\
    1;08689 -1;10069 -1;12656 -1;13201 -1;10633 -1;11313 -1;13674 -1;14121 -1;13509 -1;14614 -1;14\
    708 -1;14912 -1;14733 -1;14966 -1;15151 -1;15313 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02856 P000.0048;08689 P000.0079;10069 P000.0083;12656 P000.0069;13201 P000.0058;10633 P000.007\
    5;11313 P000.0059;13674 P000.0070;14121 P000.0060;13509 P000.0086;14614 P000.0085;14708 P000.0\
    071;14912 P000.0062;14733 P000.0076;14966 P000.0082;15151 P000.0072;15313 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-821763) 67108864, degreeTerms% "05705 1;05711 -\
    1;16379 -1;17200 -1;17206 -1;18795 -1;18347 -1;19296 -1;22438 -1;23121 -1;18345 -1;22445 -1;19\
    302 -1;23129 -1;25728 -1;26386 -1;26395 -1;27250 -1;24603 -1;25020 -1;25027 -1;27377 -1;27695 \
    -1;28036 -1;28856 -1;29585 -1;27702 -1;28865 -1;28044 -1;29595 -1;29869 -1;30161 -1;30171 -1;3\
    0275 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05711 P000.0049;16379 P001.0367;17200 P001.0368;17206 P001.0369;18795 P001.0370;18347 P001.037\
    1;19296 P001.0372;22438 P001.0373;23121 P001.0374;18345 P001.0435;22445 P001.0376;19302 P001.0\
    377;23129 P001.0378;25728 P001.0439;26386 P001.0380;26395 P001.0431;27250 P001.0382;24603 P001\
    .0383;25020 P001.0384;25027 P001.0385;27377 P001.0386;27695 P001.0387;28036 P001.0388;28856 P0\
    01.0389;29585 P001.0390;27702 P001.0432;28865 P001.0392;28044 P001.0433;29595 P001.0394;29869 \
    P001.0395;30161 P001.0396;30171 P001.0397;30275 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (431965) 67108864, degreeTerms% "05705 1;05710 -\
    1;16972 -1;17200 -1;18681 -1;18795 -1;19146 -1;19296 -1;23013 -1;23121 -1;22282 -1;22445 -1;23\
    022 -1;23129 -1;26319 -1;26386 -1;27199 -1;27250 -1;24935 -1;25020 -1;27340 -1;27377 -1;27969 \
    -1;28036 -1;29494 -1;29585 -1;28787 -1;28865 -1;29504 -1;29595 -1;30070 -1;30161 -1;30239 -1;3\
    0275 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05710 P000.0049;16972 P001.0399;17200 P001.0368;18681 P001.0400;18795 P001.0370;19146 P001.040\
    1;19296 P001.0372;23013 P001.0402;23121 P001.0374;22282 P001.0403;22445 P001.0376;23022 P001.0\
    404;23129 P001.0378;26319 P001.0405;26386 P001.0380;27199 P001.0406;27250 P001.0382;24935 P001\
    .0407;25020 P001.0384;27340 P001.0408;27377 P001.0386;27969 P001.0409;28036 P001.0388;29494 P0\
    01.0410;29585 P001.0390;28787 P001.0411;28865 P001.0392;29504 P001.0412;29595 P001.0394;30070 \
    P001.0413;30161 P001.0396;30239 P001.0414;30275 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-190777) 33554432, degreeTerms% "05705 1;05\
    709 -1;16979 -1;17206 -1;18681 -1;18795 -1;22274 -1;22438 -1;23013 -1;23121 -1;19154 -1;19\
    302 -1;23022 -1;23129 -1;26328 -1;26395 -1;27199 -1;27250 -1;24943 -1;25027 -1;27340 -1;27\
    377 -1;28778 -1;28856 -1;29494 -1;29585 -1;27977 -1;28044 -1;29504 -1;29595 -1;30080 -1;30\
    171 -1;30239 -1;30275 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05709 P000.0049;16979 P001.0415;17206 P001.0369;18681 P001.0400;18795 P001.0370;22274 P001.041\
    6;22438 P001.0373;23013 P001.0402;23121 P001.0374;19154 P001.0417;19302 P001.0377;23022 P001.0\
    404;23129 P001.0378;26328 P001.0418;26395 P001.0431;27199 P001.0406;27250 P001.0382;24943 P001\
    .0419;25027 P001.0385;27340 P001.0408;27377 P001.0386;28778 P001.0420;28856 P001.0389;29494 P0\
    01.0410;29585 P001.0390;27977 P001.0421;28044 P001.0433;29504 P001.0412;29595 P001.0394;30080 \
    P001.0422;30171 P001.0397;30239 P001.0414;30275 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (224185) 67108864, degreeTerms% "05705 1;05708 -\
    1;18166 -1;18347 -1;19146 -1;19296 -1;22274 -1;22438 -1;23013 -1;23121 -1;25698 -1;25728 -1;26\
    319 -1;26386 -1;26328 -1;26395 -1;27199 -1;27250 -1;27639 -1;27695 -1;27969 -1;28036 -1;28778 \
    -1;28856 -1;29494 -1;29585 -1;29823 -1;29869 -1;30070 -1;30161 -1;30080 -1;30171 -1;30239 -1;3\
    0275 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05708 P000.0049;18166 P001.0423;18347 P001.0371;19146 P001.0401;19296 P001.0372;22274 P001.041\
    6;22438 P001.0373;23013 P001.0402;23121 P001.0374;25698 P001.0440;25728 P001.0439;26319 P001.0\
    405;26386 P001.0380;26328 P001.0418;26395 P001.0431;27199 P001.0406;27250 P001.0382;27639 P001\
    .0425;27695 P001.0387;27969 P001.0409;28036 P001.0388;28778 P001.0420;28856 P001.0389;29494 P0\
    01.0410;29585 P001.0390;29823 P001.0426;29869 P001.0395;30070 P001.0413;30161 P001.0396;30080 \
    P001.0422;30171 P001.0397;30239 P001.0414;30275 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (98963) 16777216, degreeTerms% "05705 1;0570\
    7 -1;18157 -1;18345 -1;22282 -1;22445 -1;19154 -1;19302 -1;23022 -1;23129 -1;25698 -1;2572\
    8 -1;26319 -1;26386 -1;26328 -1;26395 -1;27199 -1;27250 -1;27646 -1;27702 -1;28787 -1;2886\
    5 -1;27977 -1;28044 -1;29504 -1;29595 -1;29823 -1;29869 -1;30070 -1;30161 -1;30080 -1;3017\
    1 -1;30239 -1;30275 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05707 P000.0049;18157 P001.0427;18345 P001.0435;22282 P001.0403;22445 P001.0376;19154 P001.041\
    7;19302 P001.0377;23022 P001.0404;23129 P001.0378;25698 P001.0440;25728 P001.0439;26319 P001.0\
    405;26386 P001.0380;26328 P001.0418;26395 P001.0431;27199 P001.0406;27250 P001.0382;27646 P001\
    .0428;27702 P001.0432;28787 P001.0411;28865 P001.0392;27977 P001.0421;28044 P001.0433;29504 P0\
    01.0412;29595 P001.0394;29823 P001.0426;29869 P001.0395;30070 P001.0413;30161 P001.0396;30080 \
    P001.0422;30171 P001.0397;30239 P001.0414;30275 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05705 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1130547) 67108864, degreeTerms% "05705 1;05\
    706 -1;24520 -1;24603 -1;24935 -1;25020 -1;24943 -1;25027 -1;27340 -1;27377 -1;27639 -1;27\
    695 -1;27969 -1;28036 -1;28778 -1;28856 -1;29494 -1;29585 -1;27646 -1;27702 -1;28787 -1;28\
    865 -1;27977 -1;28044 -1;29504 -1;29595 -1;29823 -1;29869 -1;30070 -1;30161 -1;30080 -1;30\
    171 -1;30239 -1;30275 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05706 P000.0049;24520 P001.0429;24603 P001.0383;24935 P001.0407;25020 P001.0384;24943 P001.041\
    9;25027 P001.0385;27340 P001.0408;27377 P001.0386;27639 P001.0425;27695 P001.0387;27969 P001.0\
    409;28036 P001.0388;28778 P001.0420;28856 P001.0389;29494 P001.0410;29585 P001.0390;27646 P001\
    .0428;27702 P001.0432;28787 P001.0411;28865 P001.0392;27977 P001.0421;28044 P001.0433;29504 P0\
    01.0412;29595 P001.0394;29823 P001.0426;29869 P001.0395;30070 P001.0413;30161 P001.0396;30080 \
    P001.0422;30171 P001.0397;30239 P001.0414;30275 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-709355) 67108864, degreeTerms% "05712 1;05\
    718 -1;16380 -1;17201 -1;17208 -1;18796 -1;18348 -1;19297 -1;22439 -1;23122 -1;18355 -1;22\
    447 -1;19311 -1;23131 -1;25729 -1;26387 -1;26397 -1;27251 -1;24601 -1;25019 -1;25026 -1;27\
    376 -1;27694 -1;28035 -1;28857 -1;29586 -1;27704 -1;28867 -1;28046 -1;29597 -1;29870 -1;30\
    162 -1;30173 -1;30276 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05718 P000.0049;16380 P001.0367;17201 P001.0368;17208 P001.0369;18796 P001.0370;18348 P001.037\
    1;19297 P001.0372;22439 P001.0373;23122 P001.0374;18355 P001.0375;22447 P001.0376;19311 P001.0\
    377;23131 P001.0378;25729 P001.0379;26387 P001.0380;26397 P001.0381;27251 P001.0382;24601 P001\
    .0383;25019 P001.0384;25026 P001.0385;27376 P001.0386;27694 P001.0387;28035 P001.0388;28857 P0\
    01.0389;29586 P001.0390;27704 P001.0391;28867 P001.0392;28046 P001.0393;29597 P001.0394;29870 \
    P001.0395;30162 P001.0396;30173 P001.0397;30276 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06112




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (8215) 4194304, degreeTerms% "05712 1;05717 -1;16\
    973 -1;17201 -1;18682 -1;18796 -1;19147 -1;19297 -1;23014 -1;23122 -1;22284 -1;22447 -1;23024 \
    -1;23131 -1;26320 -1;26387 -1;27200 -1;27251 -1;24933 -1;25019 -1;27338 -1;27376 -1;27968 -1;2\
    8035 -1;29495 -1;29586 -1;28789 -1;28867 -1;29506 -1;29597 -1;30071 -1;30162 -1;30240 -1;3027\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05717 P000.0049;16973 P001.0399;17201 P001.0368;18682 P001.0400;18796 P001.0370;19147 P001.040\
    1;19297 P001.0372;23014 P001.0402;23122 P001.0374;22284 P001.0403;22447 P001.0376;23024 P001.0\
    404;23131 P001.0378;26320 P001.0405;26387 P001.0380;27200 P001.0406;27251 P001.0382;24933 P001\
    .0407;25019 P001.0384;27338 P001.0408;27376 P001.0386;27968 P001.0409;28035 P001.0388;29495 P0\
    01.0410;29586 P001.0390;28789 P001.0411;28867 P001.0392;29506 P001.0412;29597 P001.0394;30071 \
    P001.0413;30162 P001.0396;30240 P001.0414;30276 P001.0398"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (183227) 67108864, degreeTerms% "05712 1;0571\
    6 -1;16981 -1;17208 -1;18682 -1;18796 -1;22275 -1;22439 -1;23014 -1;23122 -1;19164 -1;1931\
    1 -1;23024 -1;23131 -1;26339 -1;26397 -1;27200 -1;27251 -1;24942 -1;25026 -1;27338 -1;2737\
    6 -1;28779 -1;28857 -1;29495 -1;29586 -1;27987 -1;28046 -1;29506 -1;29597 -1;30082 -1;3017\
    3 -1;30240 -1;30276 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05716 P000.0049;16981 P001.0415;17208 P001.0369;18682 P001.0400;18796 P001.0370;22275 P001.041\
    6;22439 P001.0373;23014 P001.0402;23122 P001.0374;19164 P001.0417;19311 P001.0377;23024 P001.0\
    404;23131 P001.0378;26339 P001.0418;26397 P001.0381;27200 P001.0406;27251 P001.0382;24942 P001\
    .0419;25026 P001.0385;27338 P001.0408;27376 P001.0386;28779 P001.0420;28857 P001.0389;29495 P0\
    01.0410;29586 P001.0390;27987 P001.0421;28046 P001.0393;29506 P001.0412;29597 P001.0394;30082 \
    P001.0422;30173 P001.0397;30240 P001.0414;30276 P001.0398"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-376795) 67108864, degreeTerms% "05712 1;05715 -\
    1;18167 -1;18348 -1;19147 -1;19297 -1;22275 -1;22439 -1;23014 -1;23122 -1;25707 -1;25729 -1;26\
    320 -1;26387 -1;26339 -1;26397 -1;27200 -1;27251 -1;27638 -1;27694 -1;27968 -1;28035 -1;28779 \
    -1;28857 -1;29495 -1;29586 -1;29824 -1;29870 -1;30071 -1;30162 -1;30082 -1;30173 -1;30240 -1;3\
    0276 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05715 P000.0049;18167 P001.0423;18348 P001.0371;19147 P001.0401;19297 P001.0372;22275 P001.041\
    6;22439 P001.0373;23014 P001.0402;23122 P001.0374;25707 P001.0424;25729 P001.0379;26320 P001.0\
    405;26387 P001.0380;26339 P001.0418;26397 P001.0381;27200 P001.0406;27251 P001.0382;27638 P001\
    .0425;27694 P001.0387;27968 P001.0409;28035 P001.0388;28779 P001.0420;28857 P001.0389;29495 P0\
    01.0410;29586 P001.0390;29824 P001.0426;29870 P001.0395;30071 P001.0413;30162 P001.0396;30082 \
    P001.0422;30173 P001.0397;30240 P001.0414;30276 P001.0398"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-424977) 67108864, degreeTerms% "05712 1;05714 -\
    1;18174 -1;18355 -1;22284 -1;22447 -1;19164 -1;19311 -1;23024 -1;23131 -1;25707 -1;25729 -1;26\
    320 -1;26387 -1;26339 -1;26397 -1;27200 -1;27251 -1;27655 -1;27704 -1;28789 -1;28867 -1;27987 \
    -1;28046 -1;29506 -1;29597 -1;29824 -1;29870 -1;30071 -1;30162 -1;30082 -1;30173 -1;30240 -1;3\
    0276 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05714 P000.0049;18174 P001.0427;18355 P001.0375;22284 P001.0403;22447 P001.0376;19164 P001.041\
    7;19311 P001.0377;23024 P001.0404;23131 P001.0378;25707 P001.0424;25729 P001.0379;26320 P001.0\
    405;26387 P001.0380;26339 P001.0418;26397 P001.0381;27200 P001.0406;27251 P001.0382;27655 P001\
    .0428;27704 P001.0391;28789 P001.0411;28867 P001.0392;27987 P001.0421;28046 P001.0393;29506 P0\
    01.0412;29597 P001.0394;29824 P001.0426;29870 P001.0395;30071 P001.0413;30162 P001.0396;30082 \
    P001.0422;30173 P001.0397;30240 P001.0414;30276 P001.0398"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05712 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (118589) 67108864, degreeTerms% "05712 1;0571\
    3 -1;24518 -1;24601 -1;24933 -1;25019 -1;24942 -1;25026 -1;27338 -1;27376 -1;27638 -1;2769\
    4 -1;27968 -1;28035 -1;28779 -1;28857 -1;29495 -1;29586 -1;27655 -1;27704 -1;28789 -1;2886\
    7 -1;27987 -1;28046 -1;29506 -1;29597 -1;29824 -1;29870 -1;30071 -1;30162 -1;30082 -1;3017\
    3 -1;30240 -1;30276 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05713 P000.0049;24518 P001.0429;24601 P001.0383;24933 P001.0407;25019 P001.0384;24942 P001.041\
    9;25026 P001.0385;27338 P001.0408;27376 P001.0386;27638 P001.0425;27694 P001.0387;27968 P001.0\
    409;28035 P001.0388;28779 P001.0420;28857 P001.0389;29495 P001.0410;29586 P001.0390;27655 P001\
    .0428;27704 P001.0391;28789 P001.0411;28867 P001.0392;27987 P001.0421;28046 P001.0393;29506 P0\
    01.0412;29597 P001.0394;29824 P001.0426;29870 P001.0395;30071 P001.0413;30162 P001.0396;30082 \
    P001.0422;30173 P001.0397;30240 P001.0414;30276 P001.0398"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-438319) 67108864, degreeTerms% "02876 1;02881 -\
    1;05725 -1;07897 -1;07935 -1;10765 -1;10090 -1;11287 -1;13169 -1;14082 -1;10130 -1;13213 -1;11\
    366 -1;14135 -1;14621 -1;14926 -1;15001 -1;15344 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02881 P000.0048;05725 P000.0049;07897 P000.0050;07935 P000.0051;10765 P000.0052;10090 P000.005\
    3;11287 P000.0054;13169 P000.0055;14082 P000.0056;10130 P000.0057;13213 P000.0058;11366 P000.0\
    059;14135 P000.0060;14621 P000.0081;14926 P000.0062;15001 P000.0063;15344 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (522993) 67108864, degreeTerms% "02876 1;0288\
    0 -1;06415 -1;07897 -1;10224 -1;10765 -1;10423 -1;11287 -1;13633 -1;14082 -1;12654 -1;1321\
    3 -1;13686 -1;14135 -1;14707 -1;14926 -1;15182 -1;15344 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02880 P000.0048;06415 P000.0065;07897 P000.0050;10224 P000.0093;10765 P000.0052;10423 P000.006\
    7;11287 P000.0054;13633 P000.0088;14082 P000.0056;12654 P000.0089;13213 P000.0058;13686 P000.0\
    094;14135 P000.0060;14707 P000.0090;14926 P000.0062;15182 P000.0072;15344 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (39293) 67108864, degreeTerms% "02876 1;02879 -1;\
    06485 -1;07935 -1;10224 -1;10765 -1;12620 -1;13169 -1;13633 -1;14082 -1;10507 -1;11366 -1;1368\
    6 -1;14135 -1;14800 -1;15001 -1;15182 -1;15344 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02879 P000.0048;06485 P000.0073;07935 P000.0051;10224 P000.0093;10765 P000.0052;12620 P000.007\
    4;13169 P000.0055;13633 P000.0088;14082 P000.0056;10507 P000.0075;11366 P000.0059;13686 P000.0\
    094;14135 P000.0060;14800 P000.0076;15001 P000.0063;15182 P000.0072;15344 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (138321) 67108864, degreeTerms% "02876 1;0287\
    8 -1;08829 -1;10090 -1;10423 -1;11287 -1;12620 -1;13169 -1;13633 -1;14082 -1;13615 -1;1462\
    1 -1;14707 -1;14926 -1;14800 -1;15001 -1;15182 -1;15344 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02878 P000.0048;08829 P000.0077;10090 P000.0053;10423 P000.0067;11287 P000.0054;12620 P000.007\
    4;13169 P000.0055;13633 P000.0088;14082 P000.0056;13615 P000.0078;14621 P000.0081;14707 P000.0\
    090;14926 P000.0062;14800 P000.0076;15001 P000.0063;15182 P000.0072;15344 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02876 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (3281) 2097152, degreeTerms% "02876 1;02877 -1;08\
    857 -1;10130 -1;12654 -1;13213 -1;10507 -1;11366 -1;13686 -1;14135 -1;13615 -1;14621 -1;14707 \
    -1;14926 -1;14800 -1;15001 -1;15182 -1;15344 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02877 P000.0048;08857 P000.0079;10130 P000.0057;12654 P000.0089;13213 P000.0058;10507 P000.007\
    5;11366 P000.0059;13686 P000.0094;14135 P000.0060;13615 P000.0078;14621 P000.0081;14707 P000.0\
    090;14926 P000.0062;14800 P000.0076;15001 P000.0063;15182 P000.0072;15344 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (145685) 33554432, degreeTerms% "05719 1;05725 -\
    1;16381 -1;17202 -1;17209 -1;18797 -1;18349 -1;19298 -1;22440 -1;23123 -1;18356 -1;22448 -1;19\
    312 -1;23132 -1;25730 -1;26389 -1;26401 -1;27256 -1;24604 -1;25021 -1;25029 -1;27378 -1;27696 \
    -1;28038 -1;28861 -1;29591 -1;27707 -1;28871 -1;28050 -1;29602 -1;29874 -1;30167 -1;30178 -1;3\
    0282 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05725 P000.0049;16381 P001.0367;17202 P001.0368;17209 P001.0369;18797 P001.0370;18349 P001.037\
    1;19298 P001.0372;22440 P001.0373;23123 P001.0374;18356 P001.0375;22448 P001.0376;19312 P001.0\
    377;23132 P001.0378;25730 P001.0430;26389 P001.0380;26401 P001.0381;27256 P001.0382;24604 P001\
    .0383;25021 P001.0384;25029 P001.0385;27378 P001.0386;27696 P001.0387;28038 P001.0388;28861 P0\
    01.0389;29591 P001.0390;27707 P001.0391;28871 P001.0392;28050 P001.0393;29602 P001.0394;29874 \
    P001.0395;30167 P001.0396;30178 P001.0397;30282 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-460149) 67108864, degreeTerms% "05719 1;05\
    724 -1;16974 -1;17202 -1;18683 -1;18797 -1;19148 -1;19298 -1;23015 -1;23123 -1;22285 -1;22\
    448 -1;23025 -1;23132 -1;26322 -1;26389 -1;27205 -1;27256 -1;24936 -1;25021 -1;27341 -1;27\
    378 -1;27971 -1;28038 -1;29500 -1;29591 -1;28793 -1;28871 -1;29511 -1;29602 -1;30076 -1;30\
    167 -1;30246 -1;30282 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05724 P000.0049;16974 P001.0399;17202 P001.0368;18683 P001.0400;18797 P001.0370;19148 P001.040\
    1;19298 P001.0372;23015 P001.0402;23123 P001.0374;22285 P001.0403;22448 P001.0376;23025 P001.0\
    404;23132 P001.0378;26322 P001.0405;26389 P001.0380;27205 P001.0406;27256 P001.0382;24936 P001\
    .0407;25021 P001.0384;27341 P001.0408;27378 P001.0386;27971 P001.0409;28038 P001.0388;29500 P0\
    01.0410;29591 P001.0390;28793 P001.0411;28871 P001.0392;29511 P001.0412;29602 P001.0394;30076 \
    P001.0413;30167 P001.0396;30246 P001.0414;30282 P001.0398"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (600947) 33554432, degreeTerms% "05719 1;05723 -\
    1;16982 -1;17209 -1;18683 -1;18797 -1;22276 -1;22440 -1;23015 -1;23123 -1;19165 -1;19312 -1;23\
    025 -1;23132 -1;26341 -1;26401 -1;27205 -1;27256 -1;24945 -1;25029 -1;27341 -1;27378 -1;28783 \
    -1;28861 -1;29500 -1;29591 -1;27990 -1;28050 -1;29511 -1;29602 -1;30087 -1;30178 -1;30246 -1;3\
    0282 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05723 P000.0049;16982 P001.0415;17209 P001.0369;18683 P001.0400;18797 P001.0370;22276 P001.041\
    6;22440 P001.0373;23015 P001.0402;23123 P001.0374;19165 P001.0417;19312 P001.0377;23025 P001.0\
    404;23132 P001.0378;26341 P001.0418;26401 P001.0381;27205 P001.0406;27256 P001.0382;24945 P001\
    .0419;25029 P001.0385;27341 P001.0408;27378 P001.0386;28783 P001.0420;28861 P001.0389;29500 P0\
    01.0410;29591 P001.0390;27990 P001.0421;28050 P001.0393;29511 P001.0412;29602 P001.0394;30087 \
    P001.0422;30178 P001.0397;30246 P001.0414;30282 P001.0398"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-288001) 33554432, degreeTerms% "05719 1;05\
    722 -1;18170 -1;18349 -1;19148 -1;19298 -1;22276 -1;22440 -1;23015 -1;23123 -1;25712 -1;25\
    730 -1;26322 -1;26389 -1;26341 -1;26401 -1;27205 -1;27256 -1;27640 -1;27696 -1;27971 -1;28\
    038 -1;28783 -1;28861 -1;29500 -1;29591 -1;29828 -1;29874 -1;30076 -1;30167 -1;30087 -1;30\
    178 -1;30246 -1;30282 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05722 P000.0049;18170 P001.0423;18349 P001.0371;19148 P001.0401;19298 P001.0372;22276 P001.041\
    6;22440 P001.0373;23015 P001.0402;23123 P001.0374;25712 P001.0424;25730 P001.0430;26322 P001.0\
    405;26389 P001.0380;26341 P001.0418;26401 P001.0381;27205 P001.0406;27256 P001.0382;27640 P001\
    .0425;27696 P001.0387;27971 P001.0409;28038 P001.0388;28783 P001.0420;28861 P001.0389;29500 P0\
    01.0410;29591 P001.0390;29828 P001.0426;29874 P001.0395;30076 P001.0413;30167 P001.0396;30087 \
    P001.0422;30178 P001.0397;30246 P001.0414;30282 P001.0398"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (91425) 67108864, degreeTerms% "05719 1;0572\
    1 -1;18177 -1;18356 -1;22285 -1;22448 -1;19165 -1;19312 -1;23025 -1;23132 -1;25712 -1;2573\
    0 -1;26322 -1;26389 -1;26341 -1;26401 -1;27205 -1;27256 -1;27657 -1;27707 -1;28793 -1;2887\
    1 -1;27990 -1;28050 -1;29511 -1;29602 -1;29828 -1;29874 -1;30076 -1;30167 -1;30087 -1;3017\
    8 -1;30246 -1;30282 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05721 P000.0049;18177 P001.0427;18356 P001.0375;22285 P001.0403;22448 P001.0376;19165 P001.041\
    7;19312 P001.0377;23025 P001.0404;23132 P001.0378;25712 P001.0424;25730 P001.0430;26322 P001.0\
    405;26389 P001.0380;26341 P001.0418;26401 P001.0381;27205 P001.0406;27256 P001.0382;27657 P001\
    .0428;27707 P001.0391;28793 P001.0411;28871 P001.0392;27990 P001.0421;28050 P001.0393;29511 P0\
    01.0412;29602 P001.0394;29828 P001.0426;29874 P001.0395;30076 P001.0413;30167 P001.0396;30087 \
    P001.0422;30178 P001.0397;30246 P001.0414;30282 P001.0398"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05719 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1069561) 67108864, degreeTerms% "05719 1;05\
    720 -1;24521 -1;24604 -1;24936 -1;25021 -1;24945 -1;25029 -1;27341 -1;27378 -1;27640 -1;27\
    696 -1;27971 -1;28038 -1;28783 -1;28861 -1;29500 -1;29591 -1;27657 -1;27707 -1;28793 -1;28\
    871 -1;27990 -1;28050 -1;29511 -1;29602 -1;29828 -1;29874 -1;30076 -1;30167 -1;30087 -1;30\
    178 -1;30246 -1;30282 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05720 P000.0049;24521 P001.0429;24604 P001.0383;24936 P001.0407;25021 P001.0384;24945 P001.041\
    9;25029 P001.0385;27341 P001.0408;27378 P001.0386;27640 P001.0425;27696 P001.0387;27971 P001.0\
    409;28038 P001.0388;28783 P001.0420;28861 P001.0389;29500 P001.0410;29591 P001.0390;27657 P001\
    .0428;27707 P001.0391;28793 P001.0411;28871 P001.0392;27990 P001.0421;28050 P001.0393;29511 P0\
    01.0412;29602 P001.0394;29828 P001.0426;29874 P001.0395;30076 P001.0413;30167 P001.0396;30087 \
    P001.0422;30178 P001.0397;30246 P001.0414;30282 P001.0398"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06128




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-390105) 33554432, degreeTerms% "02897 1;02902 -\
    1;05732 -1;07904 -1;07948 -1;10779 -1;10097 -1;11293 -1;13175 -1;14088 -1;10130 -1;13226 -1;11\
    387 -1;14163 -1;14621 -1;14933 -1;15015 -1;15351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02902 P000.0048;05732 P000.0049;07904 P000.0050;07948 P000.0051;10779 P000.0052;10097 P000.005\
    3;11293 P000.0054;13175 P000.0055;14088 P000.0056;10130 P000.0083;13226 P000.0058;11387 P000.0\
    059;14163 P000.0060;14621 P000.0061;14933 P000.0062;15015 P000.0063;15351 P000.0064"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-794629) 67108864, degreeTerms% "02897 1;02901 -\
    1;06422 -1;07904 -1;10238 -1;10779 -1;10437 -1;11293 -1;13647 -1;14088 -1;12597 -1;13226 -1;13\
    714 -1;14163 -1;14700 -1;14933 -1;15189 -1;15351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02901 P000.0048;06422 P000.0065;07904 P000.0050;10238 P000.0087;10779 P000.0052;10437 P000.006\
    7;11293 P000.0054;13647 P000.0088;14088 P000.0056;12597 P000.0089;13226 P000.0058;13714 P000.0\
    070;14163 P000.0060;14700 P000.0090;14933 P000.0062;15189 P000.0072;15351 P000.0064"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-271211) 16777216, degreeTerms% "02897 1;02900 -\
    1;06611 -1;07948 -1;10238 -1;10779 -1;12627 -1;13175 -1;13647 -1;14088 -1;10675 -1;11387 -1;13\
    714 -1;14163 -1;14825 -1;15015 -1;15189 -1;15351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02900 P000.0048;06611 P000.0073;07948 P000.0051;10238 P000.0087;10779 P000.0052;12627 P000.007\
    4;13175 P000.0055;13647 P000.0088;14088 P000.0056;10675 P000.0075;11387 P000.0059;13714 P000.0\
    070;14163 P000.0060;14825 P000.0076;15015 P000.0063;15189 P000.0072;15351 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-832179) 67108864, degreeTerms% "02897 1;02899 -\
    1;08836 -1;10097 -1;10437 -1;11293 -1;12627 -1;13175 -1;13647 -1;14088 -1;13556 -1;14621 -1;14\
    700 -1;14933 -1;14825 -1;15015 -1;15189 -1;15351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02899 P000.0048;08836 P000.0077;10097 P000.0053;10437 P000.0067;11293 P000.0054;12627 P000.007\
    4;13175 P000.0055;13647 P000.0088;14088 P000.0056;13556 P000.0086;14621 P000.0061;14700 P000.0\
    090;14933 P000.0062;14825 P000.0076;15015 P000.0063;15189 P000.0072;15351 P000.0064"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02897 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-754169) 67108864, degreeTerms% "02897 1;02898 -\
    1;08738 -1;10130 -1;12597 -1;13226 -1;10675 -1;11387 -1;13714 -1;14163 -1;13556 -1;14621 -1;14\
    700 -1;14933 -1;14825 -1;15015 -1;15189 -1;15351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02898 P000.0048;08738 P000.0079;10130 P000.0083;12597 P000.0089;13226 P000.0058;10675 P000.007\
    5;11387 P000.0059;13714 P000.0070;14163 P000.0060;13556 P000.0086;14621 P000.0061;14700 P000.0\
    090;14933 P000.0062;14825 P000.0076;15015 P000.0063;15189 P000.0072;15351 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1247685) 67108864, degreeTerms% "05726 1;05\
    732 -1;16382 -1;17203 -1;17211 -1;18799 -1;18350 -1;19299 -1;22441 -1;23124 -1;18356 -1;22\
    450 -1;19315 -1;23136 -1;25730 -1;26390 -1;26403 -1;27257 -1;24605 -1;25022 -1;25032 -1;27\
    379 -1;27697 -1;28039 -1;28862 -1;29592 -1;27709 -1;28873 -1;28052 -1;29604 -1;29875 -1;30\
    168 -1;30180 -1;30283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05732 P000.0049;16382 P001.0367;17203 P001.0368;17211 P001.0369;18799 P001.0370;18350 P001.037\
    1;19299 P001.0372;22441 P001.0373;23124 P001.0374;18356 P001.0435;22450 P001.0376;19315 P001.0\
    377;23136 P001.0378;25730 P001.0379;26390 P001.0380;26403 P001.0381;27257 P001.0382;24605 P001\
    .0383;25022 P001.0384;25032 P001.0385;27379 P001.0386;27697 P001.0387;28039 P001.0388;28862 P0\
    01.0389;29592 P001.0390;27709 P001.0391;28873 P001.0392;28052 P001.0393;29604 P001.0394;29875 \
    P001.0395;30168 P001.0396;30180 P001.0397;30283 P001.0398"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (32407) 8388608, degreeTerms% "05726 1;05731 \
    -1;16975 -1;17203 -1;18685 -1;18799 -1;19150 -1;19299 -1;23017 -1;23124 -1;22287 -1;22450 \
    -1;23029 -1;23136 -1;26323 -1;26390 -1;27206 -1;27257 -1;24938 -1;25022 -1;27343 -1;27379 \
    -1;27972 -1;28039 -1;29501 -1;29592 -1;28795 -1;28873 -1;29513 -1;29604 -1;30077 -1;30168 \
    -1;30247 -1;30283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05731 P000.0049;16975 P001.0399;17203 P001.0368;18685 P001.0400;18799 P001.0370;19150 P001.040\
    1;19299 P001.0372;23017 P001.0402;23124 P001.0374;22287 P001.0403;22450 P001.0376;23029 P001.0\
    404;23136 P001.0378;26323 P001.0405;26390 P001.0380;27206 P001.0406;27257 P001.0382;24938 P001\
    .0407;25022 P001.0384;27343 P001.0408;27379 P001.0386;27972 P001.0409;28039 P001.0388;29501 P0\
    01.0410;29592 P001.0390;28795 P001.0411;28873 P001.0392;29513 P001.0412;29604 P001.0394;30077 \
    P001.0413;30168 P001.0396;30247 P001.0414;30283 P001.0398"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (14875) 67108864, degreeTerms% "05726 1;0573\
    0 -1;16985 -1;17211 -1;18685 -1;18799 -1;22277 -1;22441 -1;23017 -1;23124 -1;19168 -1;1931\
    5 -1;23029 -1;23136 -1;26345 -1;26403 -1;27206 -1;27257 -1;24948 -1;25032 -1;27343 -1;2737\
    9 -1;28784 -1;28862 -1;29501 -1;29592 -1;27994 -1;28052 -1;29513 -1;29604 -1;30089 -1;3018\
    0 -1;30247 -1;30283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05730 P000.0049;16985 P001.0415;17211 P001.0369;18685 P001.0400;18799 P001.0370;22277 P001.041\
    6;22441 P001.0373;23017 P001.0402;23124 P001.0374;19168 P001.0417;19315 P001.0377;23029 P001.0\
    404;23136 P001.0378;26345 P001.0418;26403 P001.0381;27206 P001.0406;27257 P001.0382;24948 P001\
    .0419;25032 P001.0385;27343 P001.0408;27379 P001.0386;28784 P001.0420;28862 P001.0389;29501 P0\
    01.0410;29592 P001.0390;27994 P001.0421;28052 P001.0393;29513 P001.0412;29604 P001.0394;30089 \
    P001.0422;30180 P001.0397;30247 P001.0414;30283 P001.0398"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-186003) 67108864, degreeTerms% "05726 1;05729 -\
    1;18171 -1;18350 -1;19150 -1;19299 -1;22277 -1;22441 -1;23017 -1;23124 -1;25710 -1;25730 -1;26\
    323 -1;26390 -1;26345 -1;26403 -1;27206 -1;27257 -1;27641 -1;27697 -1;27972 -1;28039 -1;28784 \
    -1;28862 -1;29501 -1;29592 -1;29829 -1;29875 -1;30077 -1;30168 -1;30089 -1;30180 -1;30247 -1;3\
    0283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05729 P000.0049;18171 P001.0423;18350 P001.0371;19150 P001.0401;19299 P001.0372;22277 P001.041\
    6;22441 P001.0373;23017 P001.0402;23124 P001.0374;25710 P001.0424;25730 P001.0379;26323 P001.0\
    405;26390 P001.0380;26345 P001.0418;26403 P001.0381;27206 P001.0406;27257 P001.0382;27641 P001\
    .0425;27697 P001.0387;27972 P001.0409;28039 P001.0388;28784 P001.0420;28862 P001.0389;29501 P0\
    01.0410;29592 P001.0390;29829 P001.0426;29875 P001.0395;30077 P001.0413;30168 P001.0396;30089 \
    P001.0422;30180 P001.0397;30247 P001.0414;30283 P001.0398"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-185669) 33554432, degreeTerms% "05726 1;05728 -\
    1;18175 -1;18356 -1;22287 -1;22450 -1;19168 -1;19315 -1;23029 -1;23136 -1;25710 -1;25730 -1;26\
    323 -1;26390 -1;26345 -1;26403 -1;27206 -1;27257 -1;27661 -1;27709 -1;28795 -1;28873 -1;27994 \
    -1;28052 -1;29513 -1;29604 -1;29829 -1;29875 -1;30077 -1;30168 -1;30089 -1;30180 -1;30247 -1;3\
    0283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05728 P000.0049;18175 P001.0427;18356 P001.0435;22287 P001.0403;22450 P001.0376;19168 P001.041\
    7;19315 P001.0377;23029 P001.0404;23136 P001.0378;25710 P001.0424;25730 P001.0379;26323 P001.0\
    405;26390 P001.0380;26345 P001.0418;26403 P001.0381;27206 P001.0406;27257 P001.0382;27661 P001\
    .0428;27709 P001.0391;28795 P001.0411;28873 P001.0392;27994 P001.0421;28052 P001.0393;29513 P0\
    01.0412;29604 P001.0394;29829 P001.0426;29875 P001.0395;30077 P001.0413;30168 P001.0396;30089 \
    P001.0422;30180 P001.0397;30247 P001.0414;30283 P001.0398"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨703, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05726 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1435301) 67108864, degreeTerms% "05726 1;0\
    5727 -1;24522 -1;24605 -1;24938 -1;25022 -1;24948 -1;25032 -1;27343 -1;27379 -1;27641 -1;2\
    7697 -1;27972 -1;28039 -1;28784 -1;28862 -1;29501 -1;29592 -1;27661 -1;27709 -1;28795 -1;2\
    8873 -1;27994 -1;28052 -1;29513 -1;29604 -1;29829 -1;29875 -1;30077 -1;30168 -1;30089 -1;3\
    0180 -1;30247 -1;30283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05727 P000.0049;24522 P001.0429;24605 P001.0383;24938 P001.0407;25022 P001.0384;24948 P001.041\
    9;25032 P001.0385;27343 P001.0408;27379 P001.0386;27641 P001.0425;27697 P001.0387;27972 P001.0\
    409;28039 P001.0388;28784 P001.0420;28862 P001.0389;29501 P001.0410;29592 P001.0390;27661 P001\
    .0428;27709 P001.0391;28795 P001.0411;28873 P001.0392;27994 P001.0421;28052 P001.0393;29513 P0\
    01.0412;29604 P001.0394;29829 P001.0426;29875 P001.0395;30077 P001.0413;30168 P001.0396;30089 \
    P001.0422;30180 P001.0397;30247 P001.0414;30283 P001.0398"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00703.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2678109) 67108864, degreeTerms% "02918 1;0\
    2923 -1;05739 -1;07910 -1;07942 -1;10793 -1;10104 -1;11300 -1;13182 -1;14101 -1;10137 -1;1\
    3219 -1;11380 -1;14149 -1;14633 -1;14954 -1;15008 -1;15358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02923 P000.0048;05739 P000.0049;07910 P000.0050;07942 P000.0051;10793 P000.0052;10104 P000.005\
    3;11300 P000.0054;13182 P000.0055;14101 P000.0056;10137 P000.0057;13219 P000.0058;11380 P000.0\
    059;14149 P000.0060;14633 P000.0061;14954 P000.0062;15008 P000.0063;15358 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4191469) 67108864, degreeTerms% "02918 1;0\
    2922 -1;06457 -1;07910 -1;10245 -1;10793 -1;10465 -1;11300 -1;13654 -1;14101 -1;12670 -1;1\
    3219 -1;13700 -1;14149 -1;14718 -1;14954 -1;15196 -1;15358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02922 P000.0048;06457 P000.0065;07910 P000.0050;10245 P000.0087;10793 P000.0052;10465 P000.006\
    7;11300 P000.0054;13654 P000.0088;14101 P000.0056;12670 P000.0069;13219 P000.0058;13700 P000.0\
    070;14149 P000.0060;14718 P000.0090;14954 P000.0062;15196 P000.0072;15358 P000.0064"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-700325) 67108864, degreeTerms% "02918 1;02921 \
    -1;06527 -1;07942 -1;10245 -1;10793 -1;12631 -1;13182 -1;13654 -1;14101 -1;10598 -1;11380 -1;1\
    3700 -1;14149 -1;14804 -1;15008 -1;15196 -1;15358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02921 P000.0048;06527 P000.0073;07942 P000.0051;10245 P000.0087;10793 P000.0052;12631 P000.009\
    5;13182 P000.0055;13654 P000.0088;14101 P000.0056;10598 P000.0075;11380 P000.0059;13700 P000.0\
    070;14149 P000.0060;14804 P000.0096;15008 P000.0063;15196 P000.0072;15358 P000.0064"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-862391) 67108864, degreeTerms% "02918 1;02920 \
    -1;08731 -1;10104 -1;10465 -1;11300 -1;12631 -1;13182 -1;13654 -1;14101 -1;13549 -1;14633 -1;1\
    4718 -1;14954 -1;14804 -1;15008 -1;15196 -1;15358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02920 P000.0048;08731 P000.0077;10104 P000.0053;10465 P000.0067;11300 P000.0054;12631 P000.009\
    5;13182 P000.0055;13654 P000.0088;14101 P000.0056;13549 P000.0078;14633 P000.0061;14718 P000.0\
    090;14954 P000.0062;14804 P000.0096;15008 P000.0063;15196 P000.0072;15358 P000.0064"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02918 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1227859) 33554432, degreeTerms% "02918 1;0\
    2919 -1;08864 -1;10137 -1;12670 -1;13219 -1;10598 -1;11380 -1;13700 -1;14149 -1;13549 -1;1\
    4633 -1;14718 -1;14954 -1;14804 -1;15008 -1;15196 -1;15358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02919 P000.0048;08864 P000.0079;10137 P000.0057;12670 P000.0069;13219 P000.0058;10598 P000.007\
    5;11380 P000.0059;13700 P000.0070;14149 P000.0060;13549 P000.0078;14633 P000.0061;14718 P000.0\
    090;14954 P000.0062;14804 P000.0096;15008 P000.0063;15196 P000.0072;15358 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06128
end
end
