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
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P068

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0184 -/
section
/- ENReplay.Batches.Degree.B0184 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11776


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09631 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3604643) 67108864, degreeTerms% "09631 1;09\
    632 -1;25744 -1;27566 -1;28328 -1;31675 -1;27324 -1;29176 -1;29245 -1;31813 -1;32619 -1;35\
    048 -1;38299 -1;38406 -1;37231 -1;37340 -1;38919 -1;39058 -1;37049 -1;38804 -1;37258 -1;38\
    963 -1;37291 -1;39000 -1;37554 -1;39834 -1;41138 -1;41169 -1;41231 -1;41322 -1;41237 -1;41\
    328 -1;41387 -1;41444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09632 B11712.83;25744 B11712.146;27566 B11712.100;28328 B11712.124;31675 B11712.101;27324 B117\
    12.136;29176 B11712.102;29245 B11712.125;31813 B11712.103;32619 B11712.142;35048 B11712.104;38\
    299 B11712.126;38406 B11712.105;37231 B11712.150;37340 B11712.106;38919 B11712.127;39058 B1171\
    2.107;37049 B11712.145;38804 B11712.108;37258 B11712.128;38963 B11712.109;37291 B11712.138;390\
    00 B11712.110;37554 B11712.129;39834 B11712.111;41138 B11712.143;41169 B11712.112;41231 B11712\
    .130;41322 B11712.113;41237 B11712.139;41328 B11712.114;41387 B11712.131;41444 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09638 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (314419) 67108864, degreeTerms% "09638 1;0964\
    4 -1;18257 -1;20170 -1;20179 -1;21137 -1;24991 -1;28593 -1;28606 -1;31479 -1;27560 -1;2913\
    9 -1;31651 -1;31771 -1;35056 -1;37322 -1;38399 -1;39038 -1;27581 -1;31678 -1;29180 -1;3181\
    7 -1;35069 -1;38411 -1;37347 -1;39066 -1;38798 -1;38957 -1;38998 -1;39827 -1;41170 -1;4132\
    3 -1;41332 -1;41445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09644 B11712.83;18257 B11712.84;20170 B11712.85;20179 B11712.86;21137 B11712.87;24991 B11712.8\
    8;28593 B11712.89;28606 B11712.90;31479 B11712.91;27560 B11712.92;29139 B11712.93;31651 B11712\
    .94;31771 B11712.95;35056 B11712.96;37322 B11712.97;38399 B11712.98;39038 B11712.99;27581 B117\
    12.100;31678 B11712.101;29180 B11712.102;31817 B11712.103;35069 B11712.104;38411 B11712.105;37\
    347 B11712.106;39066 B11712.107;38798 B11712.108;38957 B11712.109;38998 B11712.110;39827 B1171\
    2.111;41170 B11712.112;41323 B11712.113;41332 B11712.114;41445 B11712.115"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09638 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1850127) 67108864, degreeTerms% "09638 1;09\
    643 -1;18634 -1;20170 -1;20416 -1;21137 -1;28282 -1;28593 -1;31353 -1;31479 -1;27303 -1;29\
    139 -1;29206 -1;31771 -1;37226 -1;37322 -1;38913 -1;39038 -1;28324 -1;31678 -1;29244 -1;31\
    817 -1;38304 -1;38411 -1;38927 -1;39066 -1;37253 -1;38957 -1;37548 -1;39827 -1;41232 -1;41\
    323 -1;41388 -1;41445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09643 B11712.83;18634 B11712.116;20170 B11712.85;20416 B11712.117;21137 B11712.87;28282 B11712\
    .151;28593 B11712.89;31353 B11712.119;31479 B11712.91;27303 B11712.149;29139 B11712.93;29206 B\
    11712.121;31771 B11712.95;37226 B11712.152;37322 B11712.97;38913 B11712.153;39038 B11712.99;28\
    324 B11712.124;31678 B11712.101;29244 B11712.125;31817 B11712.103;38304 B11712.126;38411 B1171\
    2.105;38927 B11712.127;39066 B11712.107;37253 B11712.128;38957 B11712.109;37548 B11712.129;398\
    27 B11712.111;41232 B11712.130;41323 B11712.113;41388 B11712.131;41445 B11712.115"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09638 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1973835) 67108864, degreeTerms% "09638 1;09\
    642 -1;18667 -1;20179 -1;20416 -1;21137 -1;28293 -1;28606 -1;31353 -1;31479 -1;28348 -1;31\
    651 -1;29206 -1;31771 -1;38291 -1;38399 -1;38913 -1;39038 -1;27327 -1;29180 -1;29244 -1;31\
    817 -1;37238 -1;37347 -1;38927 -1;39066 -1;37290 -1;38998 -1;37548 -1;39827 -1;41241 -1;41\
    332 -1;41388 -1;41445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09642 B11712.83;18667 B11712.132;20179 B11712.86;20416 B11712.117;21137 B11712.87;28293 B11712\
    .133;28606 B11712.90;31353 B11712.119;31479 B11712.91;28348 B11712.134;31651 B11712.94;29206 B\
    11712.121;31771 B11712.95;38291 B11712.135;38399 B11712.98;38913 B11712.153;39038 B11712.99;27\
    327 B11712.136;29180 B11712.102;29244 B11712.125;31817 B11712.103;37238 B11712.137;37347 B1171\
    2.106;38927 B11712.127;39066 B11712.107;37290 B11712.138;38998 B11712.110;37548 B11712.129;398\
    27 B11712.111;41241 B11712.139;41332 B11712.114;41388 B11712.131;41445 B11712.115"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09638 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-594383) 33554432, degreeTerms% "09638 1;09641 -\
    1;24215 -1;24991 -1;28282 -1;28593 -1;28293 -1;28606 -1;31353 -1;31479 -1;32593 -1;35056 -1;37\
    226 -1;37322 -1;38291 -1;38399 -1;38913 -1;39038 -1;32604 -1;35069 -1;38304 -1;38411 -1;37238 \
    -1;37347 -1;38927 -1;39066 -1;41129 -1;41170 -1;41232 -1;41323 -1;41241 -1;41332 -1;41388 -1;4\
    1445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09641 B11712.83;24215 B11712.140;24991 B11712.88;28282 B11712.151;28593 B11712.89;28293 B11712\
    .133;28606 B11712.90;31353 B11712.119;31479 B11712.91;32593 B11712.141;35056 B11712.96;37226 B\
    11712.152;37322 B11712.97;38291 B11712.135;38399 B11712.98;38913 B11712.153;39038 B11712.99;32\
    604 B11712.142;35069 B11712.104;38304 B11712.126;38411 B11712.105;37238 B11712.137;37347 B1171\
    2.106;38927 B11712.127;39066 B11712.107;41129 B11712.154;41170 B11712.112;41232 B11712.130;413\
    23 B11712.113;41241 B11712.139;41332 B11712.114;41388 B11712.131;41445 B11712.115"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09638 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-932563) 67108864, degreeTerms% "09638 1;09640 -\
    1;25763 -1;27560 -1;27303 -1;29139 -1;28348 -1;31651 -1;29206 -1;31771 -1;32593 -1;35056 -1;37\
    226 -1;37322 -1;38291 -1;38399 -1;38913 -1;39038 -1;37044 -1;38798 -1;37253 -1;38957 -1;37290 \
    -1;38998 -1;37548 -1;39827 -1;41129 -1;41170 -1;41232 -1;41323 -1;41241 -1;41332 -1;41388 -1;4\
    1445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09640 B11712.83;25763 B11712.144;27560 B11712.92;27303 B11712.149;29139 B11712.93;28348 B11712\
    .134;31651 B11712.94;29206 B11712.121;31771 B11712.95;32593 B11712.141;35056 B11712.96;37226 B\
    11712.152;37322 B11712.97;38291 B11712.135;38399 B11712.98;38913 B11712.153;39038 B11712.99;37\
    044 B11712.145;38798 B11712.108;37253 B11712.128;38957 B11712.109;37290 B11712.138;38998 B1171\
    2.110;37548 B11712.129;39827 B11712.111;41129 B11712.154;41170 B11712.112;41232 B11712.130;413\
    23 B11712.113;41241 B11712.139;41332 B11712.114;41388 B11712.131;41445 B11712.115"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09638 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-843877) 33554432, degreeTerms% "09638 1;09639 -\
    1;25779 -1;27581 -1;28324 -1;31678 -1;27327 -1;29180 -1;29244 -1;31817 -1;32604 -1;35069 -1;38\
    304 -1;38411 -1;37238 -1;37347 -1;38927 -1;39066 -1;37044 -1;38798 -1;37253 -1;38957 -1;37290 \
    -1;38998 -1;37548 -1;39827 -1;41129 -1;41170 -1;41232 -1;41323 -1;41241 -1;41332 -1;41388 -1;4\
    1445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09639 B11712.83;25779 B11712.146;27581 B11712.100;28324 B11712.124;31678 B11712.101;27327 B117\
    12.136;29180 B11712.102;29244 B11712.125;31817 B11712.103;32604 B11712.142;35069 B11712.104;38\
    304 B11712.126;38411 B11712.105;37238 B11712.137;37347 B11712.106;38927 B11712.127;39066 B1171\
    2.107;37044 B11712.145;38798 B11712.108;37253 B11712.128;38957 B11712.109;37290 B11712.138;389\
    98 B11712.110;37548 B11712.129;39827 B11712.111;41129 B11712.154;41170 B11712.112;41232 B11712\
    .130;41323 B11712.113;41241 B11712.139;41332 B11712.114;41388 B11712.131;41445 B11712.115"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09645 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-325301) 33554432, degreeTerms% "09645 1;09651 -\
    1;18258 -1;20171 -1;20180 -1;21138 -1;24994 -1;28595 -1;28607 -1;31480 -1;27561 -1;29140 -1;31\
    652 -1;31772 -1;35059 -1;37323 -1;38400 -1;39039 -1;27579 -1;31677 -1;29179 -1;31816 -1;35071 \
    -1;38412 -1;37348 -1;39067 -1;38797 -1;38956 -1;38997 -1;39826 -1;41171 -1;41324 -1;41333 -1;4\
    1446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09651 B11712.83;18258 B11712.84;20171 B11712.85;20180 B11712.86;21138 B11712.87;24994 B11712.8\
    8;28595 B11712.89;28607 B11712.90;31480 B11712.91;27561 B11712.92;29140 B11712.93;31652 B11712\
    .94;31772 B11712.95;35059 B11712.96;37323 B11712.97;38400 B11712.98;39039 B11712.99;27579 B117\
    12.100;31677 B11712.101;29179 B11712.102;31816 B11712.103;35071 B11712.104;38412 B11712.105;37\
    348 B11712.106;39067 B11712.107;38797 B11712.108;38956 B11712.109;38997 B11712.110;39826 B1171\
    2.111;41171 B11712.112;41324 B11712.113;41333 B11712.114;41446 B11712.115"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09645 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-516857) 33554432, degreeTerms% "09645 1;09650 -\
    1;18635 -1;20171 -1;20415 -1;21138 -1;28284 -1;28595 -1;31354 -1;31480 -1;27304 -1;29140 -1;29\
    205 -1;31772 -1;37227 -1;37323 -1;38914 -1;39039 -1;28313 -1;31677 -1;29242 -1;31816 -1;38305 \
    -1;38412 -1;38928 -1;39067 -1;37252 -1;38956 -1;37547 -1;39826 -1;41233 -1;41324 -1;41389 -1;4\
    1446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09650 B11712.83;18635 B11712.116;20171 B11712.85;20415 B11712.117;21138 B11712.87;28284 B11712\
    .151;28595 B11712.89;31354 B11712.119;31480 B11712.91;27304 B11712.120;29140 B11712.93;29205 B\
    11712.121;31772 B11712.95;37227 B11712.152;37323 B11712.97;38914 B11712.153;39039 B11712.99;28\
    313 B11712.124;31677 B11712.101;29242 B11712.125;31816 B11712.103;38305 B11712.126;38412 B1171\
    2.105;38928 B11712.127;39067 B11712.107;37252 B11712.128;38956 B11712.109;37547 B11712.129;398\
    26 B11712.111;41233 B11712.130;41324 B11712.113;41389 B11712.131;41446 B11712.115"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09645 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-227191) 33554432, degreeTerms% "09645 1;09649 -\
    1;18666 -1;20180 -1;20415 -1;21138 -1;28294 -1;28607 -1;31354 -1;31480 -1;28347 -1;31652 -1;29\
    205 -1;31772 -1;38292 -1;38400 -1;38914 -1;39039 -1;27326 -1;29179 -1;29242 -1;31816 -1;37239 \
    -1;37348 -1;38928 -1;39067 -1;37289 -1;38997 -1;37547 -1;39826 -1;41242 -1;41333 -1;41389 -1;4\
    1446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09649 B11712.83;18666 B11712.132;20180 B11712.86;20415 B11712.117;21138 B11712.87;28294 B11712\
    .133;28607 B11712.90;31354 B11712.119;31480 B11712.91;28347 B11712.134;31652 B11712.94;29205 B\
    11712.121;31772 B11712.95;38292 B11712.135;38400 B11712.98;38914 B11712.153;39039 B11712.99;27\
    326 B11712.136;29179 B11712.102;29242 B11712.125;31816 B11712.103;37239 B11712.137;37348 B1171\
    2.106;38928 B11712.127;39067 B11712.107;37289 B11712.138;38997 B11712.110;37547 B11712.129;398\
    26 B11712.111;41242 B11712.139;41333 B11712.114;41389 B11712.131;41446 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09645 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1560397) 67108864, degreeTerms% "09645 1;0\
    9648 -1;24229 -1;24994 -1;28284 -1;28595 -1;28294 -1;28607 -1;31354 -1;31480 -1;32635 -1;3\
    5059 -1;37227 -1;37323 -1;38292 -1;38400 -1;38914 -1;39039 -1;32625 -1;35071 -1;38305 -1;3\
    8412 -1;37239 -1;37348 -1;38928 -1;39067 -1;41139 -1;41171 -1;41233 -1;41324 -1;41242 -1;4\
    1333 -1;41389 -1;41446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09648 B11712.83;24229 B11712.140;24994 B11712.88;28284 B11712.151;28595 B11712.89;28294 B11712\
    .133;28607 B11712.90;31354 B11712.119;31480 B11712.91;32635 B11712.141;35059 B11712.96;37227 B\
    11712.152;37323 B11712.97;38292 B11712.135;38400 B11712.98;38914 B11712.153;39039 B11712.99;32\
    625 B11712.142;35071 B11712.104;38305 B11712.126;38412 B11712.105;37239 B11712.137;37348 B1171\
    2.106;38928 B11712.127;39067 B11712.107;41139 B11712.143;41171 B11712.112;41233 B11712.130;413\
    24 B11712.113;41242 B11712.139;41333 B11712.114;41389 B11712.131;41446 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09645 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1603731) 67108864, degreeTerms% "09645 1;0\
    9647 -1;25764 -1;27561 -1;27304 -1;29140 -1;28347 -1;31652 -1;29205 -1;31772 -1;32635 -1;3\
    5059 -1;37227 -1;37323 -1;38292 -1;38400 -1;38914 -1;39039 -1;37038 -1;38797 -1;37252 -1;3\
    8956 -1;37289 -1;38997 -1;37547 -1;39826 -1;41139 -1;41171 -1;41233 -1;41324 -1;41242 -1;4\
    1333 -1;41389 -1;41446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09647 B11712.83;25764 B11712.144;27561 B11712.92;27304 B11712.120;29140 B11712.93;28347 B11712\
    .134;31652 B11712.94;29205 B11712.121;31772 B11712.95;32635 B11712.141;35059 B11712.96;37227 B\
    11712.152;37323 B11712.97;38292 B11712.135;38400 B11712.98;38914 B11712.153;39039 B11712.99;37\
    038 B11712.145;38797 B11712.108;37252 B11712.128;38956 B11712.109;37289 B11712.138;38997 B1171\
    2.110;37547 B11712.129;39826 B11712.111;41139 B11712.143;41171 B11712.112;41233 B11712.130;413\
    24 B11712.113;41242 B11712.139;41333 B11712.114;41389 B11712.131;41446 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09645 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-52531) 2097152, degreeTerms% "09645 1;0964\
    6 -1;25752 -1;27579 -1;28313 -1;31677 -1;27326 -1;29179 -1;29242 -1;31816 -1;32625 -1;3507\
    1 -1;38305 -1;38412 -1;37239 -1;37348 -1;38928 -1;39067 -1;37038 -1;38797 -1;37252 -1;3895\
    6 -1;37289 -1;38997 -1;37547 -1;39826 -1;41139 -1;41171 -1;41233 -1;41324 -1;41242 -1;4133\
    3 -1;41389 -1;41446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09646 B11712.83;25752 B11712.146;27579 B11712.100;28313 B11712.124;31677 B11712.101;27326 B117\
    12.136;29179 B11712.102;29242 B11712.125;31816 B11712.103;32625 B11712.142;35071 B11712.104;38\
    305 B11712.126;38412 B11712.105;37239 B11712.137;37348 B11712.106;38928 B11712.127;39067 B1171\
    2.107;37038 B11712.145;38797 B11712.108;37252 B11712.128;38956 B11712.109;37289 B11712.138;389\
    97 B11712.110;37547 B11712.129;39826 B11712.111;41139 B11712.143;41171 B11712.112;41233 B11712\
    .130;41324 B11712.113;41242 B11712.139;41333 B11712.114;41389 B11712.131;41446 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09652 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1424437) 67108864, degreeTerms% "09652 1;09\
    658 -1;18259 -1;20172 -1;20177 -1;21140 -1;24992 -1;28596 -1;28603 -1;31482 -1;27564 -1;29\
    146 -1;31657 -1;31779 -1;35057 -1;37326 -1;38402 -1;39043 -1;27577 -1;31661 -1;29160 -1;31\
    794 -1;35068 -1;38408 -1;37343 -1;39061 -1;38801 -1;38960 -1;38988 -1;39831 -1;41172 -1;41\
    325 -1;41330 -1;41447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09658 B11712.83;18259 B11712.84;20172 B11712.85;20177 B11712.86;21140 B11712.87;24992 B11712.8\
    8;28596 B11712.89;28603 B11712.90;31482 B11712.91;27564 B11712.92;29146 B11712.93;31657 B11712\
    .94;31779 B11712.95;35057 B11712.96;37326 B11712.97;38402 B11712.98;39043 B11712.99;27577 B117\
    12.100;31661 B11712.101;29160 B11712.102;31794 B11712.103;35068 B11712.104;38408 B11712.105;37\
    343 B11712.106;39061 B11712.107;38801 B11712.108;38960 B11712.109;38988 B11712.110;39831 B1171\
    2.111;41172 B11712.112;41325 B11712.113;41330 B11712.114;41447 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09652 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (132525) 16777216, degreeTerms% "09652 1;09657 -\
    1;18641 -1;20172 -1;20419 -1;21140 -1;28285 -1;28596 -1;31355 -1;31482 -1;27308 -1;29146 -1;29\
    210 -1;31779 -1;37229 -1;37326 -1;38917 -1;39043 -1;28327 -1;31661 -1;29234 -1;31794 -1;38301 \
    -1;38408 -1;38922 -1;39061 -1;37256 -1;38960 -1;37552 -1;39831 -1;41234 -1;41325 -1;41390 -1;4\
    1447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09657 B11712.83;18641 B11712.116;20172 B11712.85;20419 B11712.117;21140 B11712.87;28285 B11712\
    .118;28596 B11712.89;31355 B11712.119;31482 B11712.91;27308 B11712.120;29146 B11712.93;29210 B\
    11712.121;31779 B11712.95;37229 B11712.122;37326 B11712.97;38917 B11712.153;39043 B11712.99;28\
    327 B11712.124;31661 B11712.101;29234 B11712.125;31794 B11712.103;38301 B11712.126;38408 B1171\
    2.105;38922 B11712.127;39061 B11712.107;37256 B11712.128;38960 B11712.109;37552 B11712.129;398\
    31 B11712.111;41234 B11712.130;41325 B11712.113;41390 B11712.131;41447 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09652 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (33807) 2097152, degreeTerms% "09652 1;0965\
    6 -1;18645 -1;20177 -1;20419 -1;21140 -1;28290 -1;28603 -1;31355 -1;31482 -1;28340 -1;3165\
    7 -1;29210 -1;31779 -1;38294 -1;38402 -1;38917 -1;39043 -1;27313 -1;29160 -1;29234 -1;3179\
    4 -1;37234 -1;37343 -1;38922 -1;39061 -1;37281 -1;38988 -1;37552 -1;39831 -1;41239 -1;4133\
    0 -1;41390 -1;41447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09656 B11712.83;18645 B11712.132;20177 B11712.86;20419 B11712.117;21140 B11712.87;28290 B11712\
    .133;28603 B11712.90;31355 B11712.119;31482 B11712.91;28340 B11712.134;31657 B11712.94;29210 B\
    11712.121;31779 B11712.95;38294 B11712.135;38402 B11712.98;38917 B11712.153;39043 B11712.99;27\
    313 B11712.155;29160 B11712.102;29234 B11712.125;31794 B11712.103;37234 B11712.137;37343 B1171\
    2.106;38922 B11712.127;39061 B11712.107;37281 B11712.138;38988 B11712.110;37552 B11712.129;398\
    31 B11712.111;41239 B11712.139;41330 B11712.114;41390 B11712.131;41447 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11792


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09652 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3113691) 67108864, degreeTerms% "09652 1;09\
    655 -1;24216 -1;24992 -1;28285 -1;28596 -1;28290 -1;28603 -1;31355 -1;31482 -1;32602 -1;35\
    057 -1;37229 -1;37326 -1;38294 -1;38402 -1;38917 -1;39043 -1;32595 -1;35068 -1;38301 -1;38\
    408 -1;37234 -1;37343 -1;38922 -1;39061 -1;41130 -1;41172 -1;41234 -1;41325 -1;41239 -1;41\
    330 -1;41390 -1;41447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09655 B11712.83;24216 B11712.156;24992 B11712.88;28285 B11712.118;28596 B11712.89;28290 B11712\
    .133;28603 B11712.90;31355 B11712.119;31482 B11712.91;32602 B11712.141;35057 B11712.96;37229 B\
    11712.122;37326 B11712.97;38294 B11712.135;38402 B11712.98;38917 B11712.153;39043 B11712.99;32\
    595 B11712.142;35068 B11712.104;38301 B11712.126;38408 B11712.105;37234 B11712.137;37343 B1171\
    2.106;38922 B11712.127;39061 B11712.107;41130 B11712.157;41172 B11712.112;41234 B11712.130;413\
    25 B11712.113;41239 B11712.139;41330 B11712.114;41390 B11712.131;41447 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09652 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1197857) 33554432, degreeTerms% "09652 1;09\
    654 -1;25767 -1;27564 -1;27308 -1;29146 -1;28340 -1;31657 -1;29210 -1;31779 -1;32602 -1;35\
    057 -1;37229 -1;37326 -1;38294 -1;38402 -1;38917 -1;39043 -1;37046 -1;38801 -1;37256 -1;38\
    960 -1;37281 -1;38988 -1;37552 -1;39831 -1;41130 -1;41172 -1;41234 -1;41325 -1;41239 -1;41\
    330 -1;41390 -1;41447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09654 B11712.83;25767 B11712.144;27564 B11712.92;27308 B11712.120;29146 B11712.93;28340 B11712\
    .134;31657 B11712.94;29210 B11712.121;31779 B11712.95;32602 B11712.141;35057 B11712.96;37229 B\
    11712.122;37326 B11712.97;38294 B11712.135;38402 B11712.98;38917 B11712.153;39043 B11712.99;37\
    046 B11712.145;38801 B11712.108;37256 B11712.128;38960 B11712.109;37281 B11712.138;38988 B1171\
    2.110;37552 B11712.129;39831 B11712.111;41130 B11712.157;41172 B11712.112;41234 B11712.130;413\
    25 B11712.113;41239 B11712.139;41330 B11712.114;41390 B11712.131;41447 B11712.115"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09652 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3303283) 67108864, degreeTerms% "09652 1;09\
    653 -1;25770 -1;27577 -1;28327 -1;31661 -1;27313 -1;29160 -1;29234 -1;31794 -1;32595 -1;35\
    068 -1;38301 -1;38408 -1;37234 -1;37343 -1;38922 -1;39061 -1;37046 -1;38801 -1;37256 -1;38\
    960 -1;37281 -1;38988 -1;37552 -1;39831 -1;41130 -1;41172 -1;41234 -1;41325 -1;41239 -1;41\
    330 -1;41390 -1;41447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09653 B11712.83;25770 B11712.146;27577 B11712.100;28327 B11712.124;31661 B11712.101;27313 B117\
    12.155;29160 B11712.102;29234 B11712.125;31794 B11712.103;32595 B11712.142;35068 B11712.104;38\
    301 B11712.126;38408 B11712.105;37234 B11712.137;37343 B11712.106;38922 B11712.127;39061 B1171\
    2.107;37046 B11712.145;38801 B11712.108;37256 B11712.128;38960 B11712.109;37281 B11712.138;389\
    88 B11712.110;37552 B11712.129;39831 B11712.111;41130 B11712.157;41172 B11712.112;41234 B11712\
    .130;41325 B11712.113;41239 B11712.139;41330 B11712.114;41390 B11712.131;41447 B11712.115"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09659 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1189333) 67108864, degreeTerms% "09659 1;09\
    665 -1;18260 -1;20173 -1;20178 -1;21141 -1;24995 -1;28597 -1;28605 -1;31483 -1;27562 -1;29\
    145 -1;31656 -1;31778 -1;35058 -1;37327 -1;38403 -1;39044 -1;27578 -1;31668 -1;29168 -1;31\
    803 -1;35073 -1;38409 -1;37344 -1;39062 -1;38800 -1;38959 -1;38979 -1;39830 -1;41173 -1;41\
    326 -1;41331 -1;41448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09665 B11712.83;18260 B11712.84;20173 B11712.85;20178 B11712.86;21141 B11712.87;24995 B11712.8\
    8;28597 B11712.89;28605 B11712.90;31483 B11712.91;27562 B11712.92;29145 B11712.93;31656 B11712\
    .94;31778 B11712.95;35058 B11712.96;37327 B11712.97;38403 B11712.98;39044 B11712.99;27578 B117\
    12.100;31668 B11712.101;29168 B11712.102;31803 B11712.103;35073 B11712.104;38409 B11712.105;37\
    344 B11712.106;39062 B11712.107;38800 B11712.108;38959 B11712.109;38979 B11712.110;39830 B1171\
    2.111;41173 B11712.112;41326 B11712.113;41331 B11712.114;41448 B11712.115"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09659 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3557453) 67108864, degreeTerms% "09659 1;09\
    664 -1;18640 -1;20173 -1;20418 -1;21141 -1;28286 -1;28597 -1;31356 -1;31483 -1;27307 -1;29\
    145 -1;29208 -1;31778 -1;37228 -1;37327 -1;38916 -1;39044 -1;28326 -1;31668 -1;29226 -1;31\
    803 -1;38302 -1;38409 -1;38923 -1;39062 -1;37255 -1;38959 -1;37551 -1;39830 -1;41235 -1;41\
    326 -1;41391 -1;41448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09664 B11712.83;18640 B11712.116;20173 B11712.85;20418 B11712.117;21141 B11712.87;28286 B11712\
    .118;28597 B11712.89;31356 B11712.119;31483 B11712.91;27307 B11712.120;29145 B11712.93;29208 B\
    11712.121;31778 B11712.95;37228 B11712.152;37327 B11712.97;38916 B11712.153;39044 B11712.99;28\
    326 B11712.124;31668 B11712.101;29226 B11712.125;31803 B11712.103;38302 B11712.126;38409 B1171\
    2.105;38923 B11712.127;39062 B11712.107;37255 B11712.128;38959 B11712.109;37551 B11712.129;398\
    30 B11712.111;41235 B11712.130;41326 B11712.113;41391 B11712.131;41448 B11712.115"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09659 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-584273) 16777216, degreeTerms% "09659 1;09663 -\
    1;18652 -1;20178 -1;20418 -1;21141 -1;28292 -1;28605 -1;31356 -1;31483 -1;28316 -1;31656 -1;29\
    208 -1;31778 -1;38295 -1;38403 -1;38916 -1;39044 -1;27319 -1;29168 -1;29226 -1;31803 -1;37235 \
    -1;37344 -1;38923 -1;39062 -1;37273 -1;38979 -1;37551 -1;39830 -1;41240 -1;41331 -1;41391 -1;4\
    1448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09663 B11712.83;18652 B11712.132;20178 B11712.86;20418 B11712.117;21141 B11712.87;28292 B11712\
    .133;28605 B11712.90;31356 B11712.119;31483 B11712.91;28316 B11712.134;31656 B11712.94;29208 B\
    11712.121;31778 B11712.95;38295 B11712.135;38403 B11712.98;38916 B11712.153;39044 B11712.99;27\
    319 B11712.136;29168 B11712.102;29226 B11712.125;31803 B11712.103;37235 B11712.137;37344 B1171\
    2.106;38923 B11712.127;39062 B11712.107;37273 B11712.138;38979 B11712.110;37551 B11712.129;398\
    30 B11712.111;41240 B11712.139;41331 B11712.114;41391 B11712.131;41448 B11712.115"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09659 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4222155) 67108864, degreeTerms% "09659 1;09\
    662 -1;24230 -1;24995 -1;28286 -1;28597 -1;28292 -1;28605 -1;31356 -1;31483 -1;32623 -1;35\
    058 -1;37228 -1;37327 -1;38295 -1;38403 -1;38916 -1;39044 -1;32640 -1;35073 -1;38302 -1;38\
    409 -1;37235 -1;37344 -1;38923 -1;39062 -1;41140 -1;41173 -1;41235 -1;41326 -1;41240 -1;41\
    331 -1;41391 -1;41448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09662 B11712.83;24230 B11712.140;24995 B11712.88;28286 B11712.118;28597 B11712.89;28292 B11712\
    .133;28605 B11712.90;31356 B11712.119;31483 B11712.91;32623 B11712.141;35058 B11712.96;37228 B\
    11712.152;37327 B11712.97;38295 B11712.135;38403 B11712.98;38916 B11712.153;39044 B11712.99;32\
    640 B11712.142;35073 B11712.104;38302 B11712.126;38409 B11712.105;37235 B11712.137;37344 B1171\
    2.106;38923 B11712.127;39062 B11712.107;41140 B11712.143;41173 B11712.112;41235 B11712.130;413\
    26 B11712.113;41240 B11712.139;41331 B11712.114;41391 B11712.131;41448 B11712.115"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09659 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1723549) 33554432, degreeTerms% "09659 1;09\
    661 -1;25749 -1;27562 -1;27307 -1;29145 -1;28316 -1;31656 -1;29208 -1;31778 -1;32623 -1;35\
    058 -1;37228 -1;37327 -1;38295 -1;38403 -1;38916 -1;39044 -1;37041 -1;38800 -1;37255 -1;38\
    959 -1;37273 -1;38979 -1;37551 -1;39830 -1;41140 -1;41173 -1;41235 -1;41326 -1;41240 -1;41\
    331 -1;41391 -1;41448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09661 B11712.83;25749 B11712.144;27562 B11712.92;27307 B11712.120;29145 B11712.93;28316 B11712\
    .134;31656 B11712.94;29208 B11712.121;31778 B11712.95;32623 B11712.141;35058 B11712.96;37228 B\
    11712.152;37327 B11712.97;38295 B11712.135;38403 B11712.98;38916 B11712.153;39044 B11712.99;37\
    041 B11712.158;38800 B11712.108;37255 B11712.128;38959 B11712.109;37273 B11712.138;38979 B1171\
    2.110;37551 B11712.129;39830 B11712.111;41140 B11712.143;41173 B11712.112;41235 B11712.130;413\
    26 B11712.113;41240 B11712.139;41331 B11712.114;41391 B11712.131;41448 B11712.115"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09659 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-503297) 16777216, degreeTerms% "09659 1;09660 -\
    1;25774 -1;27578 -1;28326 -1;31668 -1;27319 -1;29168 -1;29226 -1;31803 -1;32640 -1;35073 -1;38\
    302 -1;38409 -1;37235 -1;37344 -1;38923 -1;39062 -1;37041 -1;38800 -1;37255 -1;38959 -1;37273 \
    -1;38979 -1;37551 -1;39830 -1;41140 -1;41173 -1;41235 -1;41326 -1;41240 -1;41331 -1;41391 -1;4\
    1448 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09660 B11712.83;25774 B11712.146;27578 B11712.100;28326 B11712.124;31668 B11712.101;27319 B117\
    12.136;29168 B11712.102;29226 B11712.125;31803 B11712.103;32640 B11712.142;35073 B11712.104;38\
    302 B11712.126;38409 B11712.105;37235 B11712.137;37344 B11712.106;38923 B11712.127;39062 B1171\
    2.107;37041 B11712.158;38800 B11712.108;37255 B11712.128;38959 B11712.109;37273 B11712.138;389\
    79 B11712.110;37551 B11712.129;39830 B11712.111;41140 B11712.143;41173 B11712.112;41235 B11712\
    .130;41326 B11712.113;41240 B11712.139;41331 B11712.114;41391 B11712.131;41448 B11712.115"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09666 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (625293) 67108864, degreeTerms% "09666 1;0967\
    2 -1;18261 -1;20181 -1;20187 -1;21147 -1;24996 -1;28618 -1;28626 -1;31491 -1;27565 -1;2918\
    2 -1;31680 -1;31826 -1;35045 -1;37349 -1;38415 -1;39068 -1;27589 -1;31687 -1;29193 -1;3183\
    2 -1;35060 -1;38422 -1;37358 -1;39078 -1;38826 -1;39022 -1;39026 -1;39851 -1;41174 -1;4133\
    4 -1;41340 -1;41449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09672 B11712.83;18261 B11712.84;20181 B11712.85;20187 B11712.86;21147 B11712.87;24996 B11712.8\
    8;28618 B11712.89;28626 B11712.90;31491 B11712.91;27565 B11712.92;29182 B11712.93;31680 B11712\
    .94;31826 B11712.95;35045 B11712.96;37349 B11712.97;38415 B11712.98;39068 B11712.99;27589 B117\
    12.100;31687 B11712.101;29193 B11712.102;31832 B11712.103;35060 B11712.104;38422 B11712.105;37\
    358 B11712.106;39078 B11712.107;38826 B11712.108;39022 B11712.109;39026 B11712.110;39851 B1171\
    2.111;41174 B11712.112;41334 B11712.113;41340 B11712.114;41449 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09666 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1134699) 67108864, degreeTerms% "09666 1;0\
    9671 -1;18668 -1;20181 -1;20434 -1;21147 -1;28296 -1;28618 -1;31358 -1;31491 -1;27323 -1;2\
    9182 -1;29263 -1;31826 -1;37230 -1;37349 -1;38929 -1;39068 -1;28366 -1;31687 -1;29266 -1;3\
    1832 -1;38317 -1;38422 -1;38938 -1;39078 -1;37306 -1;39022 -1;37567 -1;39851 -1;41243 -1;4\
    1334 -1;41392 -1;41449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09671 B11712.83;18668 B11712.116;20181 B11712.85;20434 B11712.117;21147 B11712.87;28296 B11712\
    .118;28618 B11712.89;31358 B11712.119;31491 B11712.91;27323 B11712.149;29182 B11712.93;29263 B\
    11712.121;31826 B11712.95;37230 B11712.122;37349 B11712.97;38929 B11712.123;39068 B11712.99;28\
    366 B11712.124;31687 B11712.101;29266 B11712.125;31832 B11712.103;38317 B11712.126;38422 B1171\
    2.105;38938 B11712.127;39078 B11712.107;37306 B11712.128;39022 B11712.109;37567 B11712.129;398\
    51 B11712.111;41243 B11712.130;41334 B11712.113;41392 B11712.131;41449 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09666 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-453705) 8388608, degreeTerms% "09666 1;09670 -\
    1;18672 -1;20187 -1;20434 -1;21147 -1;28303 -1;28626 -1;31358 -1;31491 -1;28361 -1;31680 -1;29\
    263 -1;31826 -1;38308 -1;38415 -1;38929 -1;39068 -1;27329 -1;29193 -1;29266 -1;31832 -1;37240 \
    -1;37358 -1;38938 -1;39078 -1;37310 -1;39026 -1;37567 -1;39851 -1;41249 -1;41340 -1;41392 -1;4\
    1449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09670 B11712.83;18672 B11712.132;20187 B11712.86;20434 B11712.117;21147 B11712.87;28303 B11712\
    .133;28626 B11712.90;31358 B11712.119;31491 B11712.91;28361 B11712.134;31680 B11712.94;29263 B\
    11712.121;31826 B11712.95;38308 B11712.135;38415 B11712.98;38929 B11712.123;39068 B11712.99;27\
    329 B11712.136;29193 B11712.102;29266 B11712.125;31832 B11712.103;37240 B11712.150;37358 B1171\
    2.106;38938 B11712.127;39078 B11712.107;37310 B11712.138;39026 B11712.110;37567 B11712.129;398\
    51 B11712.111;41249 B11712.139;41340 B11712.114;41392 B11712.131;41449 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09666 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (858885) 67108864, degreeTerms% "09666 1;09669 -\
    1;24231 -1;24996 -1;28296 -1;28618 -1;28303 -1;28626 -1;31358 -1;31491 -1;32614 -1;35045 -1;37\
    230 -1;37349 -1;38308 -1;38415 -1;38929 -1;39068 -1;32636 -1;35060 -1;38317 -1;38422 -1;37240 \
    -1;37358 -1;38938 -1;39078 -1;41135 -1;41174 -1;41243 -1;41334 -1;41249 -1;41340 -1;41392 -1;4\
    1449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09669 B11712.83;24231 B11712.140;24996 B11712.88;28296 B11712.118;28618 B11712.89;28303 B11712\
    .133;28626 B11712.90;31358 B11712.119;31491 B11712.91;32614 B11712.141;35045 B11712.96;37230 B\
    11712.122;37349 B11712.97;38308 B11712.135;38415 B11712.98;38929 B11712.123;39068 B11712.99;32\
    636 B11712.142;35060 B11712.104;38317 B11712.126;38422 B11712.105;37240 B11712.150;37358 B1171\
    2.106;38938 B11712.127;39078 B11712.107;41135 B11712.154;41174 B11712.112;41243 B11712.130;413\
    34 B11712.113;41249 B11712.139;41340 B11712.114;41392 B11712.131;41449 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09666 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (51683) 16777216, degreeTerms% "09666 1;0966\
    8 -1;25738 -1;27565 -1;27323 -1;29182 -1;28361 -1;31680 -1;29263 -1;31826 -1;32614 -1;3504\
    5 -1;37230 -1;37349 -1;38308 -1;38415 -1;38929 -1;39068 -1;37043 -1;38826 -1;37306 -1;3902\
    2 -1;37310 -1;39026 -1;37567 -1;39851 -1;41135 -1;41174 -1;41243 -1;41334 -1;41249 -1;4134\
    0 -1;41392 -1;41449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09668 B11712.83;25738 B11712.144;27565 B11712.92;27323 B11712.149;29182 B11712.93;28361 B11712\
    .134;31680 B11712.94;29263 B11712.121;31826 B11712.95;32614 B11712.141;35045 B11712.96;37230 B\
    11712.122;37349 B11712.97;38308 B11712.135;38415 B11712.98;38929 B11712.123;39068 B11712.99;37\
    043 B11712.159;38826 B11712.108;37306 B11712.128;39022 B11712.109;37310 B11712.138;39026 B1171\
    2.110;37567 B11712.129;39851 B11712.111;41135 B11712.154;41174 B11712.112;41243 B11712.130;413\
    34 B11712.113;41249 B11712.139;41340 B11712.114;41392 B11712.131;41449 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09666 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-614469) 16777216, degreeTerms% "09666 1;09\
    667 -1;25780 -1;27589 -1;28366 -1;31687 -1;27329 -1;29193 -1;29266 -1;31832 -1;32636 -1;35\
    060 -1;38317 -1;38422 -1;37240 -1;37358 -1;38938 -1;39078 -1;37043 -1;38826 -1;37306 -1;39\
    022 -1;37310 -1;39026 -1;37567 -1;39851 -1;41135 -1;41174 -1;41243 -1;41334 -1;41249 -1;41\
    340 -1;41392 -1;41449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09667 B11712.83;25780 B11712.146;27589 B11712.100;28366 B11712.124;31687 B11712.101;27329 B117\
    12.136;29193 B11712.102;29266 B11712.125;31832 B11712.103;32636 B11712.142;35060 B11712.104;38\
    317 B11712.126;38422 B11712.105;37240 B11712.150;37358 B11712.106;38938 B11712.127;39078 B1171\
    2.107;37043 B11712.159;38826 B11712.108;37306 B11712.128;39022 B11712.109;37310 B11712.138;390\
    26 B11712.110;37567 B11712.129;39851 B11712.111;41135 B11712.154;41174 B11712.112;41243 B11712\
    .130;41334 B11712.113;41249 B11712.139;41340 B11712.114;41392 B11712.131;41449 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09673 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-823161) 33554432, degreeTerms% "09673 1;09677 \
    -1;18262 -1;20182 -2;21148 -1;24997 -1;28619 -2;31492 -1;27568 -2;29184 -2;31682 -2;31827 -2;3\
    5047 -2;37350 -2;38416 -2;39069 -2;38827 -1;39023 -2;39852 -1;41175 -1;41335 -2;41450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09677 B11712.147;18262 B11712.84;20182 B11712.85;20182 B11712.86;21148 B11712.87;24997 B11712.\
    88;28619 B11712.89;28619 B11712.90;31492 B11712.91;27568 B11712.92;29184 B11712.93;31682 B1171\
    2.94;31827 B11712.95;35047 B11712.96;37350 B11712.97;38416 B11712.98;39069 B11712.99;27568 B11\
    712.100;31682 B11712.101;29184 B11712.102;31827 B11712.103;35047 B11712.104;38416 B11712.105;3\
    7350 B11712.106;39069 B11712.107;38827 B11712.108;39023 B11712.109;39023 B11712.110;39852 B117\
    12.111;41175 B11712.112;41335 B11712.113;41335 B11712.114;41450 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11808


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09673 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (209079) 67108864, degreeTerms% "09673 1;0967\
    6 -1;18669 -1;20182 -1;20435 -1;21148 -1;28297 -1;28619 -1;31359 -1;31492 -1;27325 -1;2918\
    4 -1;29264 -2;31827 -2;37232 -1;37350 -1;38930 -2;39069 -2;28363 -1;31682 -1;38309 -1;3841\
    6 -1;37307 -1;39023 -1;37568 -1;39852 -1;41244 -1;41335 -1;41393 -1;41450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09676 B11712.147;18669 B11712.116;20182 B11712.85;20435 B11712.117;21148 B11712.87;28297 B1171\
    2.118;28619 B11712.89;31359 B11712.119;31492 B11712.91;27325 B11712.149;29184 B11712.93;29264 \
    B11712.121;31827 B11712.95;37232 B11712.122;37350 B11712.97;38930 B11712.123;39069 B11712.99;2\
    8363 B11712.124;31682 B11712.101;29264 B11712.125;31827 B11712.103;38309 B11712.126;38416 B117\
    12.105;38930 B11712.127;39069 B11712.107;37307 B11712.128;39023 B11712.109;37568 B11712.129;39\
    852 B11712.111;41244 B11712.130;41335 B11712.113;41393 B11712.131;41450 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09673 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (209079) 67108864, degreeTerms% "09673 1;0967\
    6 -1;18669 -1;20182 -1;20435 -1;21148 -1;28297 -1;28619 -1;31359 -1;31492 -1;28363 -1;3168\
    2 -1;29264 -2;31827 -2;38309 -1;38416 -1;38930 -2;39069 -2;27325 -1;29184 -1;37232 -1;3735\
    0 -1;37307 -1;39023 -1;37568 -1;39852 -1;41244 -1;41335 -1;41393 -1;41450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09676 B11712.147;18669 B11712.116;20182 B11712.85;20435 B11712.117;21148 B11712.87;28297 B1171\
    2.118;28619 B11712.89;31359 B11712.119;31492 B11712.91;27325 B11712.149;29184 B11712.93;29264 \
    B11712.121;31827 B11712.95;37232 B11712.122;37350 B11712.97;38930 B11712.123;39069 B11712.99;2\
    8363 B11712.124;31682 B11712.101;29264 B11712.125;31827 B11712.103;38309 B11712.126;38416 B117\
    12.105;38930 B11712.127;39069 B11712.107;37307 B11712.128;39023 B11712.109;37568 B11712.129;39\
    852 B11712.111;41244 B11712.130;41335 B11712.113;41393 B11712.131;41450 B11712.115"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09673 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3048789) 33554432, degreeTerms% "09673 1;09675 \
    -1;24232 -1;24997 -1;28297 -2;28619 -2;31359 -1;31492 -1;32618 -2;35047 -2;37232 -2;37350 -2;3\
    8309 -2;38416 -2;38930 -2;39069 -2;41136 -1;41175 -1;41244 -2;41335 -2;41393 -1;41450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09675 B11712.147;24232 B11712.140;24997 B11712.88;28297 B11712.118;28619 B11712.89;28297 B1171\
    2.133;28619 B11712.90;31359 B11712.119;31492 B11712.91;32618 B11712.141;35047 B11712.96;37232 \
    B11712.122;37350 B11712.97;38309 B11712.135;38416 B11712.98;38930 B11712.123;39069 B11712.99;3\
    2618 B11712.142;35047 B11712.104;38309 B11712.126;38416 B11712.105;37232 B11712.150;37350 B117\
    12.106;38930 B11712.127;39069 B11712.107;41136 B11712.154;41175 B11712.112;41244 B11712.130;41\
    335 B11712.113;41244 B11712.139;41335 B11712.114;41393 B11712.131;41450 B11712.115"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09673 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (52197) 8388608, degreeTerms% "09673 1;09674 \
    -1;25745 -1;27568 -1;27325 -1;29184 -1;28363 -1;31682 -1;29264 -1;31827 -1;32618 -1;35047 \
    -1;37232 -1;37350 -1;38309 -1;38416 -1;38930 -1;39069 -1;37045 -1;38827 -1;37307 -2;39023 \
    -2;37568 -1;39852 -1;41136 -1;41175 -1;41244 -2;41335 -2;41393 -1;41450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09674 B11712.147;25745 B11712.144;27568 B11712.92;27325 B11712.149;29184 B11712.93;28363 B1171\
    2.134;31682 B11712.94;29264 B11712.121;31827 B11712.95;32618 B11712.141;35047 B11712.96;37232 \
    B11712.122;37350 B11712.97;38309 B11712.135;38416 B11712.98;38930 B11712.123;39069 B11712.99;3\
    7045 B11712.159;38827 B11712.108;37307 B11712.128;39023 B11712.109;37307 B11712.138;39023 B117\
    12.110;37568 B11712.129;39852 B11712.111;41136 B11712.154;41175 B11712.112;41244 B11712.130;41\
    335 B11712.113;41244 B11712.139;41335 B11712.114;41393 B11712.131;41450 B11712.115"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09673 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (52197) 8388608, degreeTerms% "09673 1;09674 \
    -1;25745 -1;27568 -1;28363 -1;31682 -1;27325 -1;29184 -1;29264 -1;31827 -1;32618 -1;35047 \
    -1;38309 -1;38416 -1;37232 -1;37350 -1;38930 -1;39069 -1;37045 -1;38827 -1;37307 -2;39023 \
    -2;37568 -1;39852 -1;41136 -1;41175 -1;41244 -2;41335 -2;41393 -1;41450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09674 B11712.147;25745 B11712.144;27568 B11712.92;27325 B11712.149;29184 B11712.93;28363 B1171\
    2.134;31682 B11712.94;29264 B11712.121;31827 B11712.95;32618 B11712.141;35047 B11712.96;37232 \
    B11712.122;37350 B11712.97;38309 B11712.135;38416 B11712.98;38930 B11712.123;39069 B11712.99;3\
    7045 B11712.159;38827 B11712.108;37307 B11712.128;39023 B11712.109;37307 B11712.138;39023 B117\
    12.110;37568 B11712.129;39852 B11712.111;41136 B11712.154;41175 B11712.112;41244 B11712.130;41\
    335 B11712.113;41244 B11712.139;41335 B11712.114;41393 B11712.131;41450 B11712.115"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09678 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (922957) 67108864, degreeTerms% "09678 1;0968\
    4 -1;18264 -1;20183 -1;20192 -1;21150 -1;24999 -1;28620 -1;28630 -1;31494 -1;27569 -1;2916\
    1 -1;31662 -1;31796 -1;35049 -1;37352 -1;38417 -1;39071 -1;27594 -1;31689 -1;29195 -1;3183\
    5 -1;35063 -1;38426 -1;37364 -1;39085 -1;38819 -1;38992 -1;39014 -1;39847 -1;41176 -1;4133\
    6 -1;41343 -1;41451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09684 B11712.83;18264 B11712.84;20183 B11712.85;20192 B11712.86;21150 B11712.87;24999 B11712.8\
    8;28620 B11712.89;28630 B11712.90;31494 B11712.91;27569 B11712.92;29161 B11712.93;31662 B11712\
    .94;31796 B11712.95;35049 B11712.96;37352 B11712.97;38417 B11712.98;39071 B11712.99;27594 B117\
    12.100;31689 B11712.101;29195 B11712.102;31835 B11712.103;35063 B11712.104;38426 B11712.105;37\
    364 B11712.106;39085 B11712.107;38819 B11712.108;38992 B11712.109;39014 B11712.110;39847 B1171\
    2.111;41176 B11712.112;41336 B11712.113;41343 B11712.114;41451 B11712.115"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09678 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-716487) 16777216, degreeTerms% "09678 1;09683 -\
    1;18646 -1;20183 -1;20432 -1;21150 -1;28291 -1;28620 -1;31360 -1;31494 -1;27312 -1;29161 -1;29\
    238 -1;31796 -1;37233 -1;37352 -1;38931 -1;39071 -1;28345 -1;31689 -1;29261 -1;31835 -1;38321 \
    -1;38426 -1;38943 -1;39085 -1;37284 -1;38992 -1;37565 -1;39847 -1;41245 -1;41336 -1;41394 -1;4\
    1451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09683 B11712.83;18646 B11712.116;20183 B11712.85;20432 B11712.117;21150 B11712.87;28291 B11712\
    .151;28620 B11712.89;31360 B11712.119;31494 B11712.91;27312 B11712.149;29161 B11712.93;29238 B\
    11712.121;31796 B11712.95;37233 B11712.122;37352 B11712.97;38931 B11712.123;39071 B11712.99;28\
    345 B11712.124;31689 B11712.101;29261 B11712.125;31835 B11712.103;38321 B11712.126;38426 B1171\
    2.105;38943 B11712.127;39085 B11712.107;37284 B11712.128;38992 B11712.109;37565 B11712.129;398\
    47 B11712.111;41245 B11712.130;41336 B11712.113;41394 B11712.131;41451 B11712.115"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09678 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-180757) 67108864, degreeTerms% "09678 1;09682 -\
    1;18674 -1;20192 -1;20432 -1;21150 -1;28305 -1;28630 -1;31360 -1;31494 -1;28358 -1;31662 -1;29\
    238 -1;31796 -1;38310 -1;38417 -1;38931 -1;39071 -1;27331 -1;29195 -1;29261 -1;31835 -1;37243 \
    -1;37364 -1;38943 -1;39085 -1;37303 -1;39014 -1;37565 -1;39847 -1;41252 -1;41343 -1;41394 -1;4\
    1451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09682 B11712.83;18674 B11712.132;20192 B11712.86;20432 B11712.117;21150 B11712.87;28305 B11712\
    .133;28630 B11712.90;31360 B11712.119;31494 B11712.91;28358 B11712.134;31662 B11712.94;29238 B\
    11712.121;31796 B11712.95;38310 B11712.135;38417 B11712.98;38931 B11712.123;39071 B11712.99;27\
    331 B11712.136;29195 B11712.102;29261 B11712.125;31835 B11712.103;37243 B11712.150;37364 B1171\
    2.106;38943 B11712.127;39085 B11712.107;37303 B11712.138;39014 B11712.110;37565 B11712.129;398\
    47 B11712.111;41252 B11712.139;41343 B11712.114;41394 B11712.131;41451 B11712.115"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09678 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-327931) 16777216, degreeTerms% "09678 1;09681 -\
    1;24217 -1;24999 -1;28291 -1;28620 -1;28305 -1;28630 -1;31360 -1;31494 -1;32590 -1;35049 -1;37\
    233 -1;37352 -1;38310 -1;38417 -1;38931 -1;39071 -1;32603 -1;35063 -1;38321 -1;38426 -1;37243 \
    -1;37364 -1;38943 -1;39085 -1;41127 -1;41176 -1;41245 -1;41336 -1;41252 -1;41343 -1;41394 -1;4\
    1451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09681 B11712.83;24217 B11712.140;24999 B11712.88;28291 B11712.151;28620 B11712.89;28305 B11712\
    .133;28630 B11712.90;31360 B11712.119;31494 B11712.91;32590 B11712.141;35049 B11712.96;37233 B\
    11712.122;37352 B11712.97;38310 B11712.135;38417 B11712.98;38931 B11712.123;39071 B11712.99;32\
    603 B11712.142;35063 B11712.104;38321 B11712.126;38426 B11712.105;37243 B11712.150;37364 B1171\
    2.106;38943 B11712.127;39085 B11712.107;41127 B11712.154;41176 B11712.112;41245 B11712.130;413\
    36 B11712.113;41252 B11712.139;41343 B11712.114;41394 B11712.131;41451 B11712.115"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09678 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1574053) 67108864, degreeTerms% "09678 1;09\
    680 -1;25742 -1;27569 -1;27312 -1;29161 -1;28358 -1;31662 -1;29238 -1;31796 -1;32590 -1;35\
    049 -1;37233 -1;37352 -1;38310 -1;38417 -1;38931 -1;39071 -1;37048 -1;38819 -1;37284 -1;38\
    992 -1;37303 -1;39014 -1;37565 -1;39847 -1;41127 -1;41176 -1;41245 -1;41336 -1;41252 -1;41\
    343 -1;41394 -1;41451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09680 B11712.83;25742 B11712.144;27569 B11712.92;27312 B11712.149;29161 B11712.93;28358 B11712\
    .134;31662 B11712.94;29238 B11712.121;31796 B11712.95;32590 B11712.141;35049 B11712.96;37233 B\
    11712.122;37352 B11712.97;38310 B11712.135;38417 B11712.98;38931 B11712.123;39071 B11712.99;37\
    048 B11712.159;38819 B11712.108;37284 B11712.128;38992 B11712.109;37303 B11712.138;39014 B1171\
    2.110;37565 B11712.129;39847 B11712.111;41127 B11712.154;41176 B11712.112;41245 B11712.130;413\
    36 B11712.113;41252 B11712.139;41343 B11712.114;41394 B11712.131;41451 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09678 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-65859) 2097152, degreeTerms% "09678 1;0967\
    9 -1;25781 -1;27594 -1;28345 -1;31689 -1;27331 -1;29195 -1;29261 -1;31835 -1;32603 -1;3506\
    3 -1;38321 -1;38426 -1;37243 -1;37364 -1;38943 -1;39085 -1;37048 -1;38819 -1;37284 -1;3899\
    2 -1;37303 -1;39014 -1;37565 -1;39847 -1;41127 -1;41176 -1;41245 -1;41336 -1;41252 -1;4134\
    3 -1;41394 -1;41451 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09679 B11712.83;25781 B11712.146;27594 B11712.100;28345 B11712.124;31689 B11712.101;27331 B117\
    12.136;29195 B11712.102;29261 B11712.125;31835 B11712.103;32603 B11712.142;35063 B11712.104;38\
    321 B11712.126;38426 B11712.105;37243 B11712.150;37364 B11712.106;38943 B11712.127;39085 B1171\
    2.107;37048 B11712.159;38819 B11712.108;37284 B11712.128;38992 B11712.109;37303 B11712.138;390\
    14 B11712.110;37565 B11712.129;39847 B11712.111;41127 B11712.154;41176 B11712.112;41245 B11712\
    .130;41336 B11712.113;41252 B11712.139;41343 B11712.114;41394 B11712.131;41451 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09685 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1036359) 67108864, degreeTerms% "09685 1;0\
    9691 -1;18265 -1;20184 -1;20193 -1;21151 -1;25002 -1;28622 -1;28631 -1;31495 -1;27570 -1;2\
    9169 -1;31669 -1;31805 -1;35052 -1;37353 -1;38418 -1;39072 -1;27592 -1;31688 -1;29194 -1;3\
    1834 -1;35064 -1;38427 -1;37365 -1;39086 -1;38812 -1;38983 -1;39008 -1;39842 -1;41177 -1;4\
    1337 -1;41344 -1;41452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09691 B11712.83;18265 B11712.84;20184 B11712.85;20193 B11712.86;21151 B11712.87;25002 B11712.8\
    8;28622 B11712.89;28631 B11712.90;31495 B11712.91;27570 B11712.92;29169 B11712.93;31669 B11712\
    .94;31805 B11712.95;35052 B11712.96;37353 B11712.97;38418 B11712.98;39072 B11712.99;27592 B117\
    12.100;31688 B11712.101;29194 B11712.102;31834 B11712.103;35064 B11712.104;38427 B11712.105;37\
    365 B11712.106;39086 B11712.107;38812 B11712.108;38983 B11712.109;39008 B11712.110;39842 B1171\
    2.111;41177 B11712.112;41337 B11712.113;41344 B11712.114;41452 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09685 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2304545) 67108864, degreeTerms% "09685 1;0\
    9690 -1;18653 -1;20184 -1;20426 -1;21151 -1;28299 -1;28622 -1;31361 -1;31495 -1;27319 -1;2\
    9169 -1;29230 -1;31805 -1;37235 -1;37353 -1;38932 -1;39072 -1;28321 -1;31688 -1;29252 -1;3\
    1834 -1;38322 -1;38427 -1;38944 -1;39086 -1;37276 -1;38983 -1;37561 -1;39842 -1;41246 -1;4\
    1337 -1;41395 -1;41452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09690 B11712.83;18653 B11712.116;20184 B11712.85;20426 B11712.117;21151 B11712.87;28299 B11712\
    .118;28622 B11712.89;31361 B11712.119;31495 B11712.91;27319 B11712.149;29169 B11712.93;29230 B\
    11712.121;31805 B11712.95;37235 B11712.122;37353 B11712.97;38932 B11712.123;39072 B11712.99;28\
    321 B11712.124;31688 B11712.101;29252 B11712.125;31834 B11712.103;38322 B11712.126;38427 B1171\
    2.105;38944 B11712.127;39086 B11712.107;37276 B11712.128;38983 B11712.109;37561 B11712.129;398\
    42 B11712.111;41246 B11712.130;41337 B11712.113;41395 B11712.131;41452 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09685 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1542373) 67108864, degreeTerms% "09685 1;0\
    9689 -1;18673 -1;20193 -1;20426 -1;21151 -1;28306 -1;28631 -1;31361 -1;31495 -1;28354 -1;3\
    1669 -1;29230 -1;31805 -1;38311 -1;38418 -1;38932 -1;39072 -1;27330 -1;29194 -1;29252 -1;3\
    1834 -1;37244 -1;37365 -1;38944 -1;39086 -1;37298 -1;39008 -1;37561 -1;39842 -1;41253 -1;4\
    1344 -1;41395 -1;41452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09689 B11712.83;18673 B11712.132;20193 B11712.86;20426 B11712.117;21151 B11712.87;28306 B11712\
    .133;28631 B11712.90;31361 B11712.119;31495 B11712.91;28354 B11712.134;31669 B11712.94;29230 B\
    11712.121;31805 B11712.95;38311 B11712.135;38418 B11712.98;38932 B11712.123;39072 B11712.99;27\
    330 B11712.136;29194 B11712.102;29252 B11712.125;31834 B11712.103;37244 B11712.150;37365 B1171\
    2.106;38944 B11712.127;39086 B11712.107;37298 B11712.138;39008 B11712.110;37561 B11712.129;398\
    42 B11712.111;41253 B11712.139;41344 B11712.114;41395 B11712.131;41452 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09685 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2278073) 67108864, degreeTerms% "09685 1;0\
    9688 -1;24233 -1;25002 -1;28299 -1;28622 -1;28306 -1;28631 -1;31361 -1;31495 -1;32620 -1;3\
    5052 -1;37235 -1;37353 -1;38311 -1;38418 -1;38932 -1;39072 -1;32624 -1;35064 -1;38322 -1;3\
    8427 -1;37244 -1;37365 -1;38944 -1;39086 -1;41140 -1;41177 -1;41246 -1;41337 -1;41253 -1;4\
    1344 -1;41395 -1;41452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09688 B11712.83;24233 B11712.140;25002 B11712.88;28299 B11712.118;28622 B11712.89;28306 B11712\
    .133;28631 B11712.90;31361 B11712.119;31495 B11712.91;32620 B11712.141;35052 B11712.96;37235 B\
    11712.122;37353 B11712.97;38311 B11712.135;38418 B11712.98;38932 B11712.123;39072 B11712.99;32\
    624 B11712.142;35064 B11712.104;38322 B11712.126;38427 B11712.105;37244 B11712.150;37365 B1171\
    2.106;38944 B11712.127;39086 B11712.107;41140 B11712.154;41177 B11712.112;41246 B11712.130;413\
    37 B11712.113;41253 B11712.139;41344 B11712.114;41395 B11712.131;41452 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09685 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-10413) 1048576, degreeTerms% "09685 1;0968\
    7 -1;25743 -1;27570 -1;27319 -1;29169 -1;28354 -1;31669 -1;29230 -1;31805 -1;32620 -1;3505\
    2 -1;37235 -1;37353 -1;38311 -1;38418 -1;38932 -1;39072 -1;37041 -1;38812 -1;37276 -1;3898\
    3 -1;37298 -1;39008 -1;37561 -1;39842 -1;41140 -1;41177 -1;41246 -1;41337 -1;41253 -1;4134\
    4 -1;41395 -1;41452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09687 B11712.83;25743 B11712.144;27570 B11712.92;27319 B11712.149;29169 B11712.93;28354 B11712\
    .134;31669 B11712.94;29230 B11712.121;31805 B11712.95;32620 B11712.141;35052 B11712.96;37235 B\
    11712.122;37353 B11712.97;38311 B11712.135;38418 B11712.98;38932 B11712.123;39072 B11712.99;37\
    041 B11712.160;38812 B11712.108;37276 B11712.128;38983 B11712.109;37298 B11712.138;39008 B1171\
    2.110;37561 B11712.129;39842 B11712.111;41140 B11712.154;41177 B11712.112;41246 B11712.130;413\
    37 B11712.113;41253 B11712.139;41344 B11712.114;41395 B11712.131;41452 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11824


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09685 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1020561) 67108864, degreeTerms% "09685 1;09\
    686 -1;25753 -1;27592 -1;28321 -1;31688 -1;27330 -1;29194 -1;29252 -1;31834 -1;32624 -1;35\
    064 -1;38322 -1;38427 -1;37244 -1;37365 -1;38944 -1;39086 -1;37041 -1;38812 -1;37276 -1;38\
    983 -1;37298 -1;39008 -1;37561 -1;39842 -1;41140 -1;41177 -1;41246 -1;41337 -1;41253 -1;41\
    344 -1;41395 -1;41452 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09686 B11712.83;25753 B11712.146;27592 B11712.100;28321 B11712.124;31688 B11712.101;27330 B117\
    12.136;29194 B11712.102;29252 B11712.125;31834 B11712.103;32624 B11712.142;35064 B11712.104;38\
    322 B11712.126;38427 B11712.105;37244 B11712.150;37365 B11712.106;38944 B11712.127;39086 B1171\
    2.107;37041 B11712.160;38812 B11712.108;37276 B11712.128;38983 B11712.109;37298 B11712.138;390\
    08 B11712.110;37561 B11712.129;39842 B11712.111;41140 B11712.154;41177 B11712.112;41246 B11712\
    .130;41337 B11712.113;41253 B11712.139;41344 B11712.114;41395 B11712.131;41452 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09692 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-23735) 16777216, degreeTerms% "09692 1;0969\
    8 -1;18266 -1;20185 -1;20189 -1;21153 -1;25000 -1;28623 -1;28627 -1;31497 -1;27573 -1;2918\
    6 -1;31685 -1;31830 -1;35050 -1;37356 -1;38420 -1;39076 -1;27590 -1;31663 -1;29163 -1;3179\
    7 -1;35062 -1;38423 -1;37360 -1;39080 -1;38820 -1;39013 -1;38993 -1;39848 -1;41178 -1;4133\
    8 -1;41341 -1;41453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09698 B11712.83;18266 B11712.84;20185 B11712.85;20189 B11712.86;21153 B11712.87;25000 B11712.8\
    8;28623 B11712.89;28627 B11712.90;31497 B11712.91;27573 B11712.92;29186 B11712.93;31685 B11712\
    .94;31830 B11712.95;35050 B11712.96;37356 B11712.97;38420 B11712.98;39076 B11712.99;27590 B117\
    12.100;31663 B11712.101;29163 B11712.102;31797 B11712.103;35062 B11712.104;38423 B11712.105;37\
    360 B11712.106;39080 B11712.107;38820 B11712.161;39013 B11712.109;38993 B11712.110;39848 B1171\
    2.162;41178 B11712.112;41338 B11712.113;41341 B11712.114;41453 B11712.115"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09692 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2812383) 67108864, degreeTerms% "09692 1;09\
    697 -1;18671 -1;20185 -1;20433 -1;21153 -1;28300 -1;28623 -1;31362 -1;31497 -1;27328 -1;29\
    186 -1;29260 -1;31830 -1;37237 -1;37356 -1;38936 -1;39076 -1;28360 -1;31663 -1;29239 -1;31\
    797 -1;38318 -1;38423 -1;38932 -1;39080 -1;37302 -1;39013 -1;37566 -1;39848 -1;41247 -1;41\
    338 -1;41396 -1;41453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09697 B11712.83;18671 B11712.116;20185 B11712.85;20433 B11712.163;21153 B11712.87;28300 B11712\
    .118;28623 B11712.89;31362 B11712.119;31497 B11712.91;27328 B11712.149;29186 B11712.93;29260 B\
    11712.121;31830 B11712.95;37237 B11712.122;37356 B11712.97;38936 B11712.123;39076 B11712.99;28\
    360 B11712.124;31663 B11712.101;29239 B11712.125;31797 B11712.103;38318 B11712.126;38423 B1171\
    2.105;38932 B11712.164;39080 B11712.107;37302 B11712.128;39013 B11712.109;37566 B11712.165;398\
    48 B11712.162;41247 B11712.130;41338 B11712.113;41396 B11712.131;41453 B11712.115"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09692 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2782963) 67108864, degreeTerms% "09692 1;09\
    696 -1;18647 -1;20189 -1;20433 -1;21153 -1;28292 -1;28627 -1;31362 -1;31497 -1;28343 -1;31\
    685 -1;29260 -1;31830 -1;38313 -1;38420 -1;38936 -1;39076 -1;27314 -1;29163 -1;29239 -1;31\
    797 -1;37235 -1;37360 -1;38932 -1;39080 -1;37285 -1;38993 -1;37566 -1;39848 -1;41250 -1;41\
    341 -1;41396 -1;41453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09696 B11712.83;18647 B11712.132;20189 B11712.86;20433 B11712.163;21153 B11712.87;28292 B11712\
    .166;28627 B11712.90;31362 B11712.119;31497 B11712.91;28343 B11712.134;31685 B11712.94;29260 B\
    11712.121;31830 B11712.95;38313 B11712.135;38420 B11712.98;38936 B11712.123;39076 B11712.99;27\
    314 B11712.155;29163 B11712.102;29239 B11712.125;31797 B11712.103;37235 B11712.167;37360 B1171\
    2.106;38932 B11712.164;39080 B11712.107;37285 B11712.138;38993 B11712.110;37566 B11712.165;398\
    48 B11712.162;41250 B11712.139;41341 B11712.114;41396 B11712.131;41453 B11712.115"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09692 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2197695) 33554432, degreeTerms% "09692 1;09\
    695 -1;24218 -1;25000 -1;28300 -1;28623 -1;28292 -1;28627 -1;31362 -1;31497 -1;32599 -1;35\
    050 -1;37237 -1;37356 -1;38313 -1;38420 -1;38936 -1;39076 -1;32594 -1;35062 -1;38318 -1;38\
    423 -1;37235 -1;37360 -1;38932 -1;39080 -1;41128 -1;41178 -1;41247 -1;41338 -1;41250 -1;41\
    341 -1;41396 -1;41453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09695 B11712.83;24218 B11712.156;25000 B11712.88;28300 B11712.118;28623 B11712.89;28292 B11712\
    .166;28627 B11712.90;31362 B11712.119;31497 B11712.91;32599 B11712.141;35050 B11712.96;37237 B\
    11712.122;37356 B11712.97;38313 B11712.135;38420 B11712.98;38936 B11712.123;39076 B11712.99;32\
    594 B11712.142;35062 B11712.104;38318 B11712.126;38423 B11712.105;37235 B11712.167;37360 B1171\
    2.106;38932 B11712.164;39080 B11712.107;41128 B11712.157;41178 B11712.112;41247 B11712.130;413\
    38 B11712.113;41250 B11712.139;41341 B11712.114;41396 B11712.131;41453 B11712.115"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09692 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-435161) 8388608, degreeTerms% "09692 1;0969\
    4 -1;25746 -1;27573 -1;27328 -1;29186 -1;28343 -1;31685 -1;29260 -1;31830 -1;32599 -1;3505\
    0 -1;37237 -1;37356 -1;38313 -1;38420 -1;38936 -1;39076 -1;37050 -1;38820 -1;37302 -1;3901\
    3 -1;37285 -1;38993 -1;37566 -1;39848 -1;41128 -1;41178 -1;41247 -1;41338 -1;41250 -1;4134\
    1 -1;41396 -1;41453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09694 B11712.83;25746 B11712.144;27573 B11712.92;27328 B11712.149;29186 B11712.93;28343 B11712\
    .134;31685 B11712.94;29260 B11712.121;31830 B11712.95;32599 B11712.141;35050 B11712.96;37237 B\
    11712.122;37356 B11712.97;38313 B11712.135;38420 B11712.98;38936 B11712.123;39076 B11712.99;37\
    050 B11712.159;38820 B11712.161;37302 B11712.128;39013 B11712.109;37285 B11712.138;38993 B1171\
    2.110;37566 B11712.165;39848 B11712.162;41128 B11712.157;41178 B11712.112;41247 B11712.130;413\
    38 B11712.113;41250 B11712.139;41341 B11712.114;41396 B11712.131;41453 B11712.115"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09692 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-6183451) 67108864, degreeTerms% "09692 1;09\
    693 -1;25771 -1;27590 -1;28360 -1;31663 -1;27314 -1;29163 -1;29239 -1;31797 -1;32594 -1;35\
    062 -1;38318 -1;38423 -1;37235 -1;37360 -1;38932 -1;39080 -1;37050 -1;38820 -1;37302 -1;39\
    013 -1;37285 -1;38993 -1;37566 -1;39848 -1;41128 -1;41178 -1;41247 -1;41338 -1;41250 -1;41\
    341 -1;41396 -1;41453 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09693 B11712.83;25771 B11712.146;27590 B11712.100;28360 B11712.124;31663 B11712.101;27314 B117\
    12.155;29163 B11712.102;29239 B11712.125;31797 B11712.103;32594 B11712.142;35062 B11712.104;38\
    318 B11712.126;38423 B11712.105;37235 B11712.167;37360 B11712.106;38932 B11712.164;39080 B1171\
    2.107;37050 B11712.159;38820 B11712.161;37302 B11712.128;39013 B11712.109;37285 B11712.138;389\
    93 B11712.110;37566 B11712.165;39848 B11712.162;41128 B11712.157;41178 B11712.112;41247 B11712\
    .130;41338 B11712.113;41250 B11712.139;41341 B11712.114;41396 B11712.131;41453 B11712.115"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09699 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-92861) 33554432, degreeTerms% "09699 1;0970\
    5 -1;18267 -1;20186 -1;20190 -1;21154 -1;25003 -1;28624 -1;28629 -1;31498 -1;27571 -1;2918\
    5 -1;31683 -1;31829 -1;35051 -1;37357 -1;38421 -1;39077 -1;27591 -1;31670 -1;29171 -1;3180\
    6 -1;35065 -1;38424 -1;37361 -1;39081 -1;38813 -1;39007 -1;38984 -1;39843 -1;41179 -1;4133\
    9 -1;41342 -1;41454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09705 B11712.83;18267 B11712.84;20186 B11712.85;20190 B11712.86;21154 B11712.87;25003 B11712.8\
    8;28624 B11712.89;28629 B11712.90;31498 B11712.91;27571 B11712.92;29185 B11712.93;31683 B11712\
    .94;31829 B11712.95;35051 B11712.96;37357 B11712.97;38421 B11712.98;39077 B11712.99;27591 B117\
    12.100;31670 B11712.101;29171 B11712.102;31806 B11712.103;35065 B11712.104;38424 B11712.105;37\
    361 B11712.106;39081 B11712.107;38813 B11712.161;39007 B11712.109;38984 B11712.110;39843 B1171\
    2.162;41179 B11712.112;41339 B11712.113;41342 B11712.114;41454 B11712.115"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09699 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-309287) 33554432, degreeTerms% "09699 1;09704 -\
    1;18670 -1;20186 -1;20427 -1;21154 -1;28301 -1;28624 -1;31363 -1;31498 -1;27326 -1;29185 -1;29\
    251 -1;31829 -1;37239 -1;37357 -1;38937 -1;39077 -1;28356 -1;31670 -1;29231 -1;31806 -1;38319 \
    -1;38424 -1;38939 -1;39081 -1;37297 -1;39007 -1;37562 -1;39843 -1;41248 -1;41339 -1;41397 -1;4\
    1454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09704 B11712.83;18670 B11712.116;20186 B11712.85;20427 B11712.163;21154 B11712.87;28301 B11712\
    .118;28624 B11712.89;31363 B11712.119;31498 B11712.91;27326 B11712.149;29185 B11712.93;29251 B\
    11712.121;31829 B11712.95;37239 B11712.122;37357 B11712.97;38937 B11712.123;39077 B11712.99;28\
    356 B11712.124;31670 B11712.101;29231 B11712.125;31806 B11712.103;38319 B11712.126;38424 B1171\
    2.105;38939 B11712.127;39081 B11712.107;37297 B11712.128;39007 B11712.109;37562 B11712.165;398\
    43 B11712.162;41248 B11712.130;41339 B11712.113;41397 B11712.131;41454 B11712.115"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09699 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-668987) 67108864, degreeTerms% "09699 1;09703 -\
    1;18654 -1;20190 -1;20427 -1;21154 -1;28304 -1;28629 -1;31363 -1;31498 -1;28319 -1;31683 -1;29\
    251 -1;31829 -1;38314 -1;38421 -1;38937 -1;39077 -1;27320 -1;29171 -1;29231 -1;31806 -1;37241 \
    -1;37361 -1;38939 -1;39081 -1;37277 -1;38984 -1;37562 -1;39843 -1;41251 -1;41342 -1;41397 -1;4\
    1454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09703 B11712.83;18654 B11712.132;20190 B11712.86;20427 B11712.163;21154 B11712.87;28304 B11712\
    .133;28629 B11712.90;31363 B11712.119;31498 B11712.91;28319 B11712.134;31683 B11712.94;29251 B\
    11712.121;31829 B11712.95;38314 B11712.135;38421 B11712.98;38937 B11712.123;39077 B11712.99;27\
    320 B11712.136;29171 B11712.102;29231 B11712.125;31806 B11712.103;37241 B11712.150;37361 B1171\
    2.106;38939 B11712.127;39081 B11712.107;37277 B11712.138;38984 B11712.110;37562 B11712.165;398\
    43 B11712.162;41251 B11712.139;41342 B11712.114;41397 B11712.131;41454 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09699 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2163121) 67108864, degreeTerms% "09699 1;0\
    9702 -1;24234 -1;25003 -1;28301 -1;28624 -1;28304 -1;28629 -1;31363 -1;31498 -1;32615 -1;3\
    5051 -1;37239 -1;37357 -1;38314 -1;38421 -1;38937 -1;39077 -1;32638 -1;35065 -1;38319 -1;3\
    8424 -1;37241 -1;37361 -1;38939 -1;39081 -1;41139 -1;41179 -1;41248 -1;41339 -1;41251 -1;4\
    1342 -1;41397 -1;41454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09702 B11712.83;24234 B11712.140;25003 B11712.88;28301 B11712.118;28624 B11712.89;28304 B11712\
    .133;28629 B11712.90;31363 B11712.119;31498 B11712.91;32615 B11712.141;35051 B11712.96;37239 B\
    11712.122;37357 B11712.97;38314 B11712.135;38421 B11712.98;38937 B11712.123;39077 B11712.99;32\
    638 B11712.142;35065 B11712.104;38319 B11712.126;38424 B11712.105;37241 B11712.150;37361 B1171\
    2.106;38939 B11712.127;39081 B11712.107;41139 B11712.154;41179 B11712.112;41248 B11712.130;413\
    39 B11712.113;41251 B11712.139;41342 B11712.114;41397 B11712.131;41454 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09699 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-867897) 67108864, degreeTerms% "09699 1;09\
    701 -1;25739 -1;27571 -1;27326 -1;29185 -1;28319 -1;31683 -1;29251 -1;31829 -1;32615 -1;35\
    051 -1;37239 -1;37357 -1;38314 -1;38421 -1;38937 -1;39077 -1;37038 -1;38813 -1;37297 -1;39\
    007 -1;37277 -1;38984 -1;37562 -1;39843 -1;41139 -1;41179 -1;41248 -1;41339 -1;41251 -1;41\
    342 -1;41397 -1;41454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09701 B11712.83;25739 B11712.144;27571 B11712.92;27326 B11712.149;29185 B11712.93;28319 B11712\
    .134;31683 B11712.94;29251 B11712.121;31829 B11712.95;32615 B11712.141;35051 B11712.96;37239 B\
    11712.122;37357 B11712.97;38314 B11712.135;38421 B11712.98;38937 B11712.123;39077 B11712.99;37\
    038 B11712.159;38813 B11712.161;37297 B11712.128;39007 B11712.109;37277 B11712.138;38984 B1171\
    2.110;37562 B11712.165;39843 B11712.162;41139 B11712.154;41179 B11712.112;41248 B11712.130;413\
    39 B11712.113;41251 B11712.139;41342 B11712.114;41397 B11712.131;41454 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09699 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-185465) 8388608, degreeTerms% "09699 1;09700 -\
    1;25775 -1;27591 -1;28356 -1;31670 -1;27320 -1;29171 -1;29231 -1;31806 -1;32638 -1;35065 -1;38\
    319 -1;38424 -1;37241 -1;37361 -1;38939 -1;39081 -1;37038 -1;38813 -1;37297 -1;39007 -1;37277 \
    -1;38984 -1;37562 -1;39843 -1;41139 -1;41179 -1;41248 -1;41339 -1;41251 -1;41342 -1;41397 -1;4\
    1454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09700 B11712.83;25775 B11712.146;27591 B11712.100;28356 B11712.124;31670 B11712.101;27320 B117\
    12.136;29171 B11712.102;29231 B11712.125;31806 B11712.103;32638 B11712.142;35065 B11712.104;38\
    319 B11712.126;38424 B11712.105;37241 B11712.150;37361 B11712.106;38939 B11712.127;39081 B1171\
    2.107;37038 B11712.159;38813 B11712.161;37297 B11712.128;39007 B11712.109;37277 B11712.138;389\
    84 B11712.110;37562 B11712.165;39843 B11712.162;41139 B11712.154;41179 B11712.112;41248 B11712\
    .130;41339 B11712.113;41251 B11712.139;41342 B11712.114;41397 B11712.131;41454 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09706 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (2208359) 67108864, degreeTerms% "09706 1;09\
    712 -1;18271 -1;20194 -1;20202 -1;21161 -1;25008 -1;28633 -1;28648 -1;31507 -1;27595 -1;29\
    158 -1;31659 -1;31792 -1;35074 -1;37373 -1;38428 -1;39095 -1;27609 -1;31695 -1;29200 -1;31\
    844 -1;35078 -1;38440 -1;37391 -1;39120 -1;38816 -1;38987 -1;39011 -1;39844 -1;41180 -1;41\
    345 -1;41352 -1;41455 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09712 B11712.83;18271 B11712.84;20194 B11712.85;20202 B11712.86;21161 B11712.87;25008 B11712.8\
    8;28633 B11712.89;28648 B11712.90;31507 B11712.91;27595 B11712.92;29158 B11712.93;31659 B11712\
    .94;31792 B11712.95;35074 B11712.96;37373 B11712.97;38428 B11712.98;39095 B11712.99;27609 B117\
    12.100;31695 B11712.101;29200 B11712.102;31844 B11712.103;35078 B11712.104;38440 B11712.105;37\
    391 B11712.106;39120 B11712.107;38816 B11712.108;38987 B11712.109;39011 B11712.110;39844 B1171\
    2.111;41180 B11712.112;41345 B11712.113;41352 B11712.114;41455 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09706 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-699725) 67108864, degreeTerms% "09706 1;09\
    711 -1;18642 -1;20194 -1;20428 -1;21161 -1;28287 -1;28633 -1;31365 -1;31507 -1;27309 -1;29\
    158 -1;29233 -1;31792 -1;37230 -1;37373 -1;38929 -1;39095 -1;28339 -1;31695 -1;29259 -1;31\
    844 -1;38343 -1;38440 -1;38952 -1;39120 -1;37280 -1;38987 -1;37563 -1;39844 -1;41254 -1;41\
    345 -1;41398 -1;41455 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09711 B11712.83;18642 B11712.116;20194 B11712.85;20428 B11712.117;21161 B11712.87;28287 B11712\
    .151;28633 B11712.89;31365 B11712.119;31507 B11712.91;27309 B11712.149;29158 B11712.93;29233 B\
    11712.121;31792 B11712.95;37230 B11712.152;37373 B11712.97;38929 B11712.153;39095 B11712.99;28\
    339 B11712.124;31695 B11712.101;29259 B11712.125;31844 B11712.103;38343 B11712.126;38440 B1171\
    2.105;38952 B11712.164;39120 B11712.107;37280 B11712.128;38987 B11712.109;37563 B11712.129;398\
    44 B11712.111;41254 B11712.130;41345 B11712.113;41398 B11712.131;41455 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09706 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-837363) 67108864, degreeTerms% "09706 1;09\
    710 -1;18677 -1;20202 -1;20428 -1;21161 -1;28308 -1;28648 -1;31365 -1;31507 -1;28357 -1;31\
    659 -1;29233 -1;31792 -1;38325 -1;38428 -1;38929 -1;39095 -1;27334 -1;29200 -1;29259 -1;31\
    844 -1;37248 -1;37391 -1;38952 -1;39120 -1;37301 -1;39011 -1;37563 -1;39844 -1;41261 -1;41\
    352 -1;41398 -1;41455 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09710 B11712.83;18677 B11712.132;20202 B11712.86;20428 B11712.117;21161 B11712.87;28308 B11712\
    .133;28648 B11712.90;31365 B11712.119;31507 B11712.91;28357 B11712.134;31659 B11712.94;29233 B\
    11712.121;31792 B11712.95;38325 B11712.135;38428 B11712.98;38929 B11712.153;39095 B11712.99;27\
    334 B11712.136;29200 B11712.102;29259 B11712.125;31844 B11712.103;37248 B11712.150;37391 B1171\
    2.106;38952 B11712.164;39120 B11712.107;37301 B11712.138;39011 B11712.110;37563 B11712.129;398\
    44 B11712.111;41261 B11712.139;41352 B11712.114;41398 B11712.131;41455 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11824
end
end

/- ENReplay.Batches.Degree.B0185 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11840


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09706 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-176643) 33554432, degreeTerms% "09706 1;09709 -\
    1;24212 -1;25008 -1;28287 -1;28633 -1;28308 -1;28648 -1;31365 -1;31507 -1;32587 -1;35074 -1;37\
    230 -1;37373 -1;38325 -1;38428 -1;38929 -1;39095 -1;32597 -1;35078 -1;38343 -1;38440 -1;37248 \
    -1;37391 -1;38952 -1;39120 -1;41125 -1;41180 -1;41254 -1;41345 -1;41261 -1;41352 -1;41398 -1;4\
    1455 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09709 B11712.83;24212 B11712.140;25008 B11712.88;28287 B11712.151;28633 B11712.89;28308 B11712\
    .133;28648 B11712.90;31365 B11712.119;31507 B11712.91;32587 B11712.141;35074 B11712.96;37230 B\
    11712.152;37373 B11712.97;38325 B11712.135;38428 B11712.98;38929 B11712.153;39095 B11712.99;32\
    597 B11712.142;35078 B11712.104;38343 B11712.126;38440 B11712.105;37248 B11712.150;37391 B1171\
    2.106;38952 B11712.164;39120 B11712.107;41125 B11712.154;41180 B11712.112;41254 B11712.130;413\
    45 B11712.113;41261 B11712.139;41352 B11712.114;41398 B11712.131;41455 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09706 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-641955) 16777216, degreeTerms% "09706 1;09708 -\
    1;25768 -1;27595 -1;27309 -1;29158 -1;28357 -1;31659 -1;29233 -1;31792 -1;32587 -1;35074 -1;37\
    230 -1;37373 -1;38325 -1;38428 -1;38929 -1;39095 -1;37051 -1;38816 -1;37280 -1;38987 -1;37301 \
    -1;39011 -1;37563 -1;39844 -1;41125 -1;41180 -1;41254 -1;41345 -1;41261 -1;41352 -1;41398 -1;4\
    1455 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09708 B11712.83;25768 B11712.144;27595 B11712.92;27309 B11712.149;29158 B11712.93;28357 B11712\
    .134;31659 B11712.94;29233 B11712.121;31792 B11712.95;32587 B11712.141;35074 B11712.96;37230 B\
    11712.152;37373 B11712.97;38325 B11712.135;38428 B11712.98;38929 B11712.153;39095 B11712.99;37\
    051 B11712.145;38816 B11712.108;37280 B11712.128;38987 B11712.109;37301 B11712.138;39011 B1171\
    2.110;37563 B11712.129;39844 B11712.111;41125 B11712.154;41180 B11712.112;41254 B11712.130;413\
    45 B11712.113;41261 B11712.139;41352 B11712.114;41398 B11712.131;41455 B11712.115"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09706 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2330983) 67108864, degreeTerms% "09706 1;09\
    707 -1;25782 -1;27609 -1;28339 -1;31695 -1;27334 -1;29200 -1;29259 -1;31844 -1;32597 -1;35\
    078 -1;38343 -1;38440 -1;37248 -1;37391 -1;38952 -1;39120 -1;37051 -1;38816 -1;37280 -1;38\
    987 -1;37301 -1;39011 -1;37563 -1;39844 -1;41125 -1;41180 -1;41254 -1;41345 -1;41261 -1;41\
    352 -1;41398 -1;41455 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09707 B11712.83;25782 B11712.146;27609 B11712.100;28339 B11712.124;31695 B11712.101;27334 B117\
    12.136;29200 B11712.102;29259 B11712.125;31844 B11712.103;32597 B11712.142;35078 B11712.104;38\
    343 B11712.126;38440 B11712.105;37248 B11712.150;37391 B11712.106;38952 B11712.164;39120 B1171\
    2.107;37051 B11712.145;38816 B11712.108;37280 B11712.128;38987 B11712.109;37301 B11712.138;390\
    11 B11712.110;37563 B11712.129;39844 B11712.111;41125 B11712.154;41180 B11712.112;41254 B11712\
    .130;41345 B11712.113;41261 B11712.139;41352 B11712.114;41398 B11712.131;41455 B11712.115"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09713 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1122079) 33554432, degreeTerms% "09713 1;09\
    719 -1;18272 -1;20195 -1;20203 -1;21162 -1;25011 -1;28635 -1;28649 -1;31508 -1;27596 -1;29\
    159 -1;31660 -1;31793 -1;35077 -1;37374 -1;38429 -1;39096 -1;27606 -1;31693 -1;29198 -1;31\
    842 -1;35080 -1;38441 -1;37392 -1;39121 -1;38808 -1;38978 -1;39005 -1;39838 -1;41181 -1;41\
    346 -1;41353 -1;41456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09719 B11712.83;18272 B11712.84;20195 B11712.85;20203 B11712.86;21162 B11712.87;25011 B11712.8\
    8;28635 B11712.89;28649 B11712.90;31508 B11712.91;27596 B11712.92;29159 B11712.93;31660 B11712\
    .94;31793 B11712.95;35077 B11712.96;37374 B11712.97;38429 B11712.98;39096 B11712.99;27606 B117\
    12.100;31693 B11712.101;29198 B11712.102;31842 B11712.103;35080 B11712.104;38441 B11712.105;37\
    392 B11712.106;39121 B11712.107;38808 B11712.108;38978 B11712.109;39005 B11712.110;39838 B1171\
    2.111;41181 B11712.112;41346 B11712.113;41353 B11712.114;41456 B11712.115"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09713 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (184097) 16777216, degreeTerms% "09713 1;0971\
    8 -1;18643 -1;20195 -1;20423 -1;21162 -1;28289 -1;28635 -1;31367 -1;31508 -1;27311 -1;2915\
    9 -1;29225 -1;31793 -1;37232 -1;37374 -1;38930 -1;39096 -1;28315 -1;31693 -1;29250 -1;3184\
    2 -1;38344 -1;38441 -1;38949 -1;39121 -1;37272 -1;38978 -1;37558 -1;39838 -1;41255 -1;4134\
    6 -1;41399 -1;41456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09718 B11712.83;18643 B11712.116;20195 B11712.85;20423 B11712.117;21162 B11712.87;28289 B11712\
    .151;28635 B11712.89;31367 B11712.119;31508 B11712.91;27311 B11712.149;29159 B11712.93;29225 B\
    11712.121;31793 B11712.95;37232 B11712.152;37374 B11712.97;38930 B11712.153;39096 B11712.99;28\
    315 B11712.124;31693 B11712.101;29250 B11712.125;31842 B11712.103;38344 B11712.126;38441 B1171\
    2.105;38949 B11712.164;39121 B11712.107;37272 B11712.128;38978 B11712.109;37558 B11712.129;398\
    38 B11712.111;41255 B11712.130;41346 B11712.113;41399 B11712.131;41456 B11712.115"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09713 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-694551) 67108864, degreeTerms% "09713 1;09717 -\
    1;18676 -1;20203 -1;20423 -1;21162 -1;28309 -1;28649 -1;31367 -1;31508 -1;28353 -1;31660 -1;29\
    225 -1;31793 -1;38326 -1;38429 -1;38930 -1;39096 -1;27333 -1;29198 -1;29250 -1;31842 -1;37246 \
    -1;37392 -1;38949 -1;39121 -1;37296 -1;39005 -1;37558 -1;39838 -1;41262 -1;41353 -1;41399 -1;4\
    1456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09717 B11712.83;18676 B11712.132;20203 B11712.86;20423 B11712.117;21162 B11712.87;28309 B11712\
    .133;28649 B11712.90;31367 B11712.119;31508 B11712.91;28353 B11712.134;31660 B11712.94;29225 B\
    11712.121;31793 B11712.95;38326 B11712.135;38429 B11712.98;38930 B11712.153;39096 B11712.99;27\
    333 B11712.136;29198 B11712.102;29250 B11712.125;31842 B11712.103;37246 B11712.168;37392 B1171\
    2.106;38949 B11712.164;39121 B11712.107;37296 B11712.138;39005 B11712.110;37558 B11712.129;398\
    38 B11712.111;41262 B11712.139;41353 B11712.114;41399 B11712.131;41456 B11712.115"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09713 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1086225) 33554432, degreeTerms% "09713 1;09\
    716 -1;24219 -1;25011 -1;28289 -1;28635 -1;28309 -1;28649 -1;31367 -1;31508 -1;32596 -1;35\
    077 -1;37232 -1;37374 -1;38326 -1;38429 -1;38930 -1;39096 -1;32600 -1;35080 -1;38344 -1;38\
    441 -1;37246 -1;37392 -1;38949 -1;39121 -1;41134 -1;41181 -1;41255 -1;41346 -1;41262 -1;41\
    353 -1;41399 -1;41456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09716 B11712.83;24219 B11712.140;25011 B11712.88;28289 B11712.151;28635 B11712.89;28309 B11712\
    .133;28649 B11712.90;31367 B11712.119;31508 B11712.91;32596 B11712.141;35077 B11712.96;37232 B\
    11712.152;37374 B11712.97;38326 B11712.135;38429 B11712.98;38930 B11712.153;39096 B11712.99;32\
    600 B11712.142;35080 B11712.104;38344 B11712.126;38441 B11712.105;37246 B11712.168;37392 B1171\
    2.106;38949 B11712.164;39121 B11712.107;41134 B11712.154;41181 B11712.112;41255 B11712.130;413\
    46 B11712.113;41262 B11712.139;41353 B11712.114;41399 B11712.131;41456 B11712.115"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09713 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1446987) 67108864, degreeTerms% "09713 1;09\
    715 -1;25769 -1;27596 -1;27311 -1;29159 -1;28353 -1;31660 -1;29225 -1;31793 -1;32596 -1;35\
    077 -1;37232 -1;37374 -1;38326 -1;38429 -1;38930 -1;39096 -1;37039 -1;38808 -1;37272 -1;38\
    978 -1;37296 -1;39005 -1;37558 -1;39838 -1;41134 -1;41181 -1;41255 -1;41346 -1;41262 -1;41\
    353 -1;41399 -1;41456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09715 B11712.83;25769 B11712.144;27596 B11712.92;27311 B11712.149;29159 B11712.93;28353 B11712\
    .134;31660 B11712.94;29225 B11712.121;31793 B11712.95;32596 B11712.141;35077 B11712.96;37232 B\
    11712.152;37374 B11712.97;38326 B11712.135;38429 B11712.98;38930 B11712.153;39096 B11712.99;37\
    039 B11712.145;38808 B11712.108;37272 B11712.128;38978 B11712.109;37296 B11712.138;39005 B1171\
    2.110;37558 B11712.129;39838 B11712.111;41134 B11712.154;41181 B11712.112;41255 B11712.130;413\
    46 B11712.113;41262 B11712.139;41353 B11712.114;41399 B11712.131;41456 B11712.115"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09713 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1272135) 33554432, degreeTerms% "09713 1;09\
    714 -1;25754 -1;27606 -1;28315 -1;31693 -1;27333 -1;29198 -1;29250 -1;31842 -1;32600 -1;35\
    080 -1;38344 -1;38441 -1;37246 -1;37392 -1;38949 -1;39121 -1;37039 -1;38808 -1;37272 -1;38\
    978 -1;37296 -1;39005 -1;37558 -1;39838 -1;41134 -1;41181 -1;41255 -1;41346 -1;41262 -1;41\
    353 -1;41399 -1;41456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09714 B11712.83;25754 B11712.146;27606 B11712.100;28315 B11712.124;31693 B11712.101;27333 B117\
    12.136;29198 B11712.102;29250 B11712.125;31842 B11712.103;32600 B11712.142;35080 B11712.104;38\
    344 B11712.126;38441 B11712.105;37246 B11712.168;37392 B11712.106;38949 B11712.164;39121 B1171\
    2.107;37039 B11712.145;38808 B11712.108;37272 B11712.128;38978 B11712.109;37296 B11712.138;390\
    05 B11712.110;37558 B11712.129;39838 B11712.111;41134 B11712.154;41181 B11712.112;41255 B11712\
    .130;41346 B11712.113;41262 B11712.139;41353 B11712.114;41399 B11712.131;41456 B11712.115"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09720 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1079) 8388608, degreeTerms% "09720 1;09724 -1;18\
    273 -1;20196 -2;21163 -1;25009 -1;28636 -2;31509 -1;27599 -2;29165 -2;31665 -2;31800 -2;35075 \
    -2;37377 -2;38431 -2;39100 -2;38817 -1;38990 -2;39845 -1;41182 -1;41347 -2;41457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09724 B11712.147;18273 B11712.84;20196 B11712.85;20196 B11712.86;21163 B11712.87;25009 B11712.\
    88;28636 B11712.89;28636 B11712.90;31509 B11712.91;27599 B11712.92;29165 B11712.93;31665 B1171\
    2.94;31800 B11712.95;35075 B11712.96;37377 B11712.97;38431 B11712.98;39100 B11712.99;27599 B11\
    712.100;31665 B11712.101;29165 B11712.102;31800 B11712.103;35075 B11712.104;38431 B11712.105;3\
    7377 B11712.106;39100 B11712.107;38817 B11712.108;38990 B11712.109;38990 B11712.110;39845 B117\
    12.111;41182 B11712.112;41347 B11712.113;41347 B11712.114;41457 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09720 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-192797) 67108864, degreeTerms% "09720 1;09723 \
    -1;18649 -1;20196 -1;20430 -1;21163 -1;28293 -1;28636 -1;31368 -1;31509 -1;27317 -1;29165 -1;2\
    9237 -2;31800 -2;37238 -1;37377 -1;38935 -2;39100 -2;28342 -1;31665 -1;38328 -1;38431 -1;3728\
    3 -1;38990 -1;37564 -1;39845 -1;41256 -1;41347 -1;41400 -1;41457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09723 B11712.147;18649 B11712.116;20196 B11712.85;20430 B11712.117;21163 B11712.87;28293 B1171\
    2.151;28636 B11712.89;31368 B11712.119;31509 B11712.91;27317 B11712.149;29165 B11712.93;29237 \
    B11712.121;31800 B11712.95;37238 B11712.152;37377 B11712.97;38935 B11712.153;39100 B11712.99;2\
    8342 B11712.124;31665 B11712.101;29237 B11712.125;31800 B11712.103;38328 B11712.126;38431 B117\
    12.105;38935 B11712.164;39100 B11712.107;37283 B11712.128;38990 B11712.109;37564 B11712.129;39\
    845 B11712.111;41256 B11712.130;41347 B11712.113;41400 B11712.131;41457 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09720 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-192797) 67108864, degreeTerms% "09720 1;09723 \
    -1;18649 -1;20196 -1;20430 -1;21163 -1;28293 -1;28636 -1;31368 -1;31509 -1;28342 -1;31665 -1;2\
    9237 -2;31800 -2;38328 -1;38431 -1;38935 -2;39100 -2;27317 -1;29165 -1;37238 -1;37377 -1;3728\
    3 -1;38990 -1;37564 -1;39845 -1;41256 -1;41347 -1;41400 -1;41457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09723 B11712.147;18649 B11712.116;20196 B11712.85;20430 B11712.117;21163 B11712.87;28293 B1171\
    2.151;28636 B11712.89;31368 B11712.119;31509 B11712.91;27317 B11712.149;29165 B11712.93;29237 \
    B11712.121;31800 B11712.95;37238 B11712.152;37377 B11712.97;38935 B11712.153;39100 B11712.99;2\
    8342 B11712.124;31665 B11712.101;29237 B11712.125;31800 B11712.103;38328 B11712.126;38431 B117\
    12.105;38935 B11712.164;39100 B11712.107;37283 B11712.128;38990 B11712.109;37564 B11712.129;39\
    845 B11712.111;41256 B11712.130;41347 B11712.113;41400 B11712.131;41457 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09720 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-7585399) 67108864, degreeTerms% "09720 1;0\
    9722 -1;24213 -1;25009 -1;28293 -2;28636 -2;31368 -1;31509 -1;32588 -2;35075 -2;37238 -2;3\
    7377 -2;38328 -2;38431 -2;38935 -2;39100 -2;41126 -1;41182 -1;41256 -2;41347 -2;41400 -1;4\
    1457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09722 B11712.147;24213 B11712.140;25009 B11712.88;28293 B11712.151;28636 B11712.89;28293 B1171\
    2.166;28636 B11712.90;31368 B11712.119;31509 B11712.91;32588 B11712.141;35075 B11712.96;37238 \
    B11712.152;37377 B11712.97;38328 B11712.135;38431 B11712.98;38935 B11712.153;39100 B11712.99;3\
    2588 B11712.142;35075 B11712.104;38328 B11712.126;38431 B11712.105;37238 B11712.167;37377 B117\
    12.106;38935 B11712.164;39100 B11712.107;41126 B11712.154;41182 B11712.112;41256 B11712.130;41\
    347 B11712.113;41256 B11712.139;41347 B11712.114;41400 B11712.131;41457 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09720 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3412745) 67108864, degreeTerms% "09720 1;0\
    9721 -1;25772 -1;27599 -1;27317 -1;29165 -1;28342 -1;31665 -1;29237 -1;31800 -1;32588 -1;3\
    5075 -1;37238 -1;37377 -1;38328 -1;38431 -1;38935 -1;39100 -1;37052 -1;38817 -1;37283 -2;3\
    8990 -2;37564 -1;39845 -1;41126 -1;41182 -1;41256 -2;41347 -2;41400 -1;41457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09721 B11712.147;25772 B11712.144;27599 B11712.92;27317 B11712.149;29165 B11712.93;28342 B1171\
    2.134;31665 B11712.94;29237 B11712.121;31800 B11712.95;32588 B11712.141;35075 B11712.96;37238 \
    B11712.152;37377 B11712.97;38328 B11712.135;38431 B11712.98;38935 B11712.153;39100 B11712.99;3\
    7052 B11712.145;38817 B11712.108;37283 B11712.128;38990 B11712.109;37283 B11712.138;38990 B117\
    12.110;37564 B11712.129;39845 B11712.111;41126 B11712.154;41182 B11712.112;41256 B11712.130;41\
    347 B11712.113;41256 B11712.139;41347 B11712.114;41400 B11712.131;41457 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09720 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3412745) 67108864, degreeTerms% "09720 1;0\
    9721 -1;25772 -1;27599 -1;28342 -1;31665 -1;27317 -1;29165 -1;29237 -1;31800 -1;32588 -1;3\
    5075 -1;38328 -1;38431 -1;37238 -1;37377 -1;38935 -1;39100 -1;37052 -1;38817 -1;37283 -2;3\
    8990 -2;37564 -1;39845 -1;41126 -1;41182 -1;41256 -2;41347 -2;41400 -1;41457 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09721 B11712.147;25772 B11712.144;27599 B11712.92;27317 B11712.149;29165 B11712.93;28342 B1171\
    2.134;31665 B11712.94;29237 B11712.121;31800 B11712.95;32588 B11712.141;35075 B11712.96;37238 \
    B11712.152;37377 B11712.97;38328 B11712.135;38431 B11712.98;38935 B11712.153;39100 B11712.99;3\
    7052 B11712.145;38817 B11712.108;37283 B11712.128;38990 B11712.109;37283 B11712.138;38990 B117\
    12.110;37564 B11712.129;39845 B11712.111;41126 B11712.154;41182 B11712.112;41256 B11712.130;41\
    347 B11712.113;41256 B11712.139;41347 B11712.114;41400 B11712.131;41457 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09725 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-440373) 16777216, degreeTerms% "09725 1;09\
    731 -1;18274 -1;20197 -1;20200 -1;21164 -1;25012 -1;28637 -1;28645 -1;31510 -1;27597 -1;29\
    164 -1;31664 -1;31799 -1;35076 -1;37378 -1;38432 -1;39101 -1;27603 -1;31672 -1;29173 -1;31\
    809 -1;35082 -1;38435 -1;37382 -1;39106 -1;38810 -1;38989 -1;38981 -1;39840 -1;41183 -1;41\
    348 -1;41350 -1;41458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09731 B11712.83;18274 B11712.84;20197 B11712.85;20200 B11712.86;21164 B11712.87;25012 B11712.8\
    8;28637 B11712.89;28645 B11712.90;31510 B11712.91;27597 B11712.92;29164 B11712.93;31664 B11712\
    .94;31799 B11712.95;35076 B11712.96;37378 B11712.97;38432 B11712.98;39101 B11712.99;27603 B117\
    12.100;31672 B11712.101;29173 B11712.102;31809 B11712.103;35082 B11712.104;38435 B11712.105;37\
    382 B11712.106;39106 B11712.107;38810 B11712.161;38989 B11712.109;38981 B11712.110;39840 B1171\
    2.162;41183 B11712.112;41348 B11712.113;41350 B11712.114;41458 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11856


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09725 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3310549) 67108864, degreeTerms% "09725 1;09\
    730 -1;18648 -1;20197 -1;20425 -1;21164 -1;28295 -1;28637 -1;31370 -1;31510 -1;27315 -1;29\
    164 -1;29235 -1;31799 -1;37236 -1;37378 -1;38934 -1;39101 -1;28341 -1;31672 -1;29229 -1;31\
    809 -1;38334 -1;38435 -1;38942 -1;39106 -1;37282 -1;38989 -1;37560 -1;39840 -1;41257 -1;41\
    348 -1;41401 -1;41458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09730 B11712.83;18648 B11712.116;20197 B11712.85;20425 B11712.163;21164 B11712.87;28295 B11712\
    .151;28637 B11712.89;31370 B11712.119;31510 B11712.91;27315 B11712.149;29164 B11712.93;29235 B\
    11712.121;31799 B11712.95;37236 B11712.152;37378 B11712.97;38934 B11712.153;39101 B11712.99;28\
    341 B11712.124;31672 B11712.101;29229 B11712.125;31809 B11712.103;38334 B11712.126;38435 B1171\
    2.105;38942 B11712.164;39106 B11712.107;37282 B11712.128;38989 B11712.109;37560 B11712.165;398\
    40 B11712.162;41257 B11712.130;41348 B11712.113;41401 B11712.131;41458 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09725 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (321691) 16777216, degreeTerms% "09725 1;0972\
    9 -1;18656 -1;20200 -1;20425 -1;21164 -1;28305 -1;28645 -1;31370 -1;31510 -1;28318 -1;3166\
    4 -1;29235 -1;31799 -1;38329 -1;38432 -1;38934 -1;39101 -1;27322 -1;29173 -1;29229 -1;3180\
    9 -1;37243 -1;37382 -1;38942 -1;39106 -1;37275 -1;38981 -1;37560 -1;39840 -1;41259 -1;4135\
    0 -1;41401 -1;41458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09729 B11712.83;18656 B11712.132;20200 B11712.86;20425 B11712.163;21164 B11712.87;28305 B11712\
    .166;28645 B11712.90;31370 B11712.119;31510 B11712.91;28318 B11712.134;31664 B11712.94;29235 B\
    11712.121;31799 B11712.95;38329 B11712.135;38432 B11712.98;38934 B11712.153;39101 B11712.99;27\
    322 B11712.136;29173 B11712.102;29229 B11712.125;31809 B11712.103;37243 B11712.168;37382 B1171\
    2.106;38942 B11712.164;39106 B11712.107;37275 B11712.138;38981 B11712.110;37560 B11712.165;398\
    40 B11712.162;41259 B11712.139;41350 B11712.114;41401 B11712.131;41458 B11712.115"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09725 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-861225) 33554432, degreeTerms% "09725 1;09728 -\
    1;24220 -1;25012 -1;28295 -1;28637 -1;28305 -1;28645 -1;31370 -1;31510 -1;32591 -1;35076 -1;37\
    236 -1;37378 -1;38329 -1;38432 -1;38934 -1;39101 -1;32605 -1;35082 -1;38334 -1;38435 -1;37243 \
    -1;37382 -1;38942 -1;39106 -1;41132 -1;41183 -1;41257 -1;41348 -1;41259 -1;41350 -1;41401 -1;4\
    1458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09728 B11712.83;24220 B11712.140;25012 B11712.88;28295 B11712.151;28637 B11712.89;28305 B11712\
    .166;28645 B11712.90;31370 B11712.119;31510 B11712.91;32591 B11712.141;35076 B11712.96;37236 B\
    11712.152;37378 B11712.97;38329 B11712.135;38432 B11712.98;38934 B11712.153;39101 B11712.99;32\
    605 B11712.142;35082 B11712.104;38334 B11712.126;38435 B11712.105;37243 B11712.168;37382 B1171\
    2.106;38942 B11712.164;39106 B11712.107;41132 B11712.154;41183 B11712.112;41257 B11712.130;413\
    48 B11712.113;41259 B11712.139;41350 B11712.114;41401 B11712.131;41458 B11712.115"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09725 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3237261) 67108864, degreeTerms% "09725 1;09\
    727 -1;25750 -1;27597 -1;27315 -1;29164 -1;28318 -1;31664 -1;29235 -1;31799 -1;32591 -1;35\
    076 -1;37236 -1;37378 -1;38329 -1;38432 -1;38934 -1;39101 -1;37042 -1;38810 -1;37282 -1;38\
    989 -1;37275 -1;38981 -1;37560 -1;39840 -1;41132 -1;41183 -1;41257 -1;41348 -1;41259 -1;41\
    350 -1;41401 -1;41458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09727 B11712.83;25750 B11712.144;27597 B11712.92;27315 B11712.149;29164 B11712.93;28318 B11712\
    .134;31664 B11712.94;29235 B11712.121;31799 B11712.95;32591 B11712.141;35076 B11712.96;37236 B\
    11712.152;37378 B11712.97;38329 B11712.135;38432 B11712.98;38934 B11712.153;39101 B11712.99;37\
    042 B11712.158;38810 B11712.161;37282 B11712.128;38989 B11712.109;37275 B11712.138;38981 B1171\
    2.110;37560 B11712.165;39840 B11712.162;41132 B11712.154;41183 B11712.112;41257 B11712.130;413\
    48 B11712.113;41259 B11712.139;41350 B11712.114;41401 B11712.131;41458 B11712.115"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09725 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-79453) 67108864, degreeTerms% "09725 1;0972\
    6 -1;25776 -1;27603 -1;28341 -1;31672 -1;27322 -1;29173 -1;29229 -1;31809 -1;32605 -1;3508\
    2 -1;38334 -1;38435 -1;37243 -1;37382 -1;38942 -1;39106 -1;37042 -1;38810 -1;37282 -1;3898\
    9 -1;37275 -1;38981 -1;37560 -1;39840 -1;41132 -1;41183 -1;41257 -1;41348 -1;41259 -1;4135\
    0 -1;41401 -1;41458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09726 B11712.83;25776 B11712.146;27603 B11712.100;28341 B11712.124;31672 B11712.101;27322 B117\
    12.136;29173 B11712.102;29229 B11712.125;31809 B11712.103;32605 B11712.142;35082 B11712.104;38\
    334 B11712.126;38435 B11712.105;37243 B11712.168;37382 B11712.106;38942 B11712.164;39106 B1171\
    2.107;37042 B11712.158;38810 B11712.161;37282 B11712.128;38989 B11712.109;37275 B11712.138;389\
    81 B11712.110;37560 B11712.165;39840 B11712.162;41132 B11712.154;41183 B11712.112;41257 B11712\
    .130;41348 B11712.113;41259 B11712.139;41350 B11712.114;41401 B11712.131;41458 B11712.115"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09732 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-743933) 67108864, degreeTerms% "09732 1;09738 -\
    1;18275 -1;20198 -1;20204 -1;21165 -1;25015 -1;28644 -1;28651 -1;31512 -1;27600 -1;29167 -1;31\
    667 -1;31802 -1;35086 -1;37379 -1;38433 -1;39102 -1;27604 -1;31691 -1;29197 -1;31841 -1;35083 \
    -1;38444 -1;37393 -1;39122 -1;38807 -1;38977 -1;39004 -1;39837 -1;41184 -1;41349 -1;41354 -1;4\
    1459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09738 B11712.83;18275 B11712.84;20198 B11712.85;20204 B11712.86;21165 B11712.87;25015 B11712.8\
    8;28644 B11712.89;28651 B11712.90;31512 B11712.91;27600 B11712.92;29167 B11712.93;31667 B11712\
    .94;31802 B11712.95;35086 B11712.96;37379 B11712.97;38433 B11712.98;39102 B11712.99;27604 B117\
    12.100;31691 B11712.101;29197 B11712.102;31841 B11712.103;35083 B11712.104;38444 B11712.105;37\
    393 B11712.106;39122 B11712.107;38807 B11712.108;38977 B11712.109;39004 B11712.110;39837 B1171\
    2.111;41184 B11712.112;41349 B11712.113;41354 B11712.114;41459 B11712.115"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09732 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-382059) 8388608, degreeTerms% "09732 1;0973\
    7 -1;18650 -1;20198 -1;20422 -1;21165 -1;28303 -1;28644 -1;31372 -1;31512 -1;27318 -1;2916\
    7 -1;29224 -1;31802 -1;37240 -1;37379 -1;38938 -1;39102 -1;28312 -1;31691 -1;29248 -1;3184\
    1 -1;38347 -1;38444 -1;38948 -1;39122 -1;37271 -1;38977 -1;37557 -1;39837 -1;41258 -1;4134\
    9 -1;41402 -1;41459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09737 B11712.83;18650 B11712.116;20198 B11712.85;20422 B11712.117;21165 B11712.87;28303 B11712\
    .151;28644 B11712.89;31372 B11712.119;31512 B11712.91;27318 B11712.120;29167 B11712.93;29224 B\
    11712.121;31802 B11712.95;37240 B11712.152;37379 B11712.97;38938 B11712.153;39102 B11712.99;28\
    312 B11712.124;31691 B11712.101;29248 B11712.125;31841 B11712.103;38347 B11712.126;38444 B1171\
    2.105;38948 B11712.164;39122 B11712.107;37271 B11712.128;38977 B11712.109;37557 B11712.129;398\
    37 B11712.111;41258 B11712.130;41349 B11712.113;41402 B11712.131;41459 B11712.115"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09732 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-256871) 8388608, degreeTerms% "09732 1;0973\
    6 -1;18675 -1;20204 -1;20422 -1;21165 -1;28310 -1;28651 -1;31372 -1;31512 -1;28352 -1;3166\
    7 -1;29224 -1;31802 -1;38332 -1;38433 -1;38938 -1;39102 -1;27332 -1;29197 -1;29248 -1;3184\
    1 -1;37245 -1;37393 -1;38948 -1;39122 -1;37295 -1;39004 -1;37557 -1;39837 -1;41263 -1;4135\
    4 -1;41402 -1;41459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09736 B11712.83;18675 B11712.132;20204 B11712.86;20422 B11712.117;21165 B11712.87;28310 B11712\
    .133;28651 B11712.90;31372 B11712.119;31512 B11712.91;28352 B11712.134;31667 B11712.94;29224 B\
    11712.121;31802 B11712.95;38332 B11712.135;38433 B11712.98;38938 B11712.153;39102 B11712.99;27\
    332 B11712.136;29197 B11712.102;29248 B11712.125;31841 B11712.103;37245 B11712.167;37393 B1171\
    2.106;38948 B11712.164;39122 B11712.107;37295 B11712.138;39004 B11712.110;37557 B11712.129;398\
    37 B11712.111;41263 B11712.139;41354 B11712.114;41402 B11712.131;41459 B11712.115"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09732 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-781237) 16777216, degreeTerms% "09732 1;09735 -\
    1;24235 -1;25015 -1;28303 -1;28644 -1;28310 -1;28651 -1;31372 -1;31512 -1;32641 -1;35086 -1;37\
    240 -1;37379 -1;38332 -1;38433 -1;38938 -1;39102 -1;32621 -1;35083 -1;38347 -1;38444 -1;37245 \
    -1;37393 -1;38948 -1;39122 -1;41141 -1;41184 -1;41258 -1;41349 -1;41263 -1;41354 -1;41402 -1;4\
    1459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09735 B11712.83;24235 B11712.140;25015 B11712.88;28303 B11712.151;28644 B11712.89;28310 B11712\
    .133;28651 B11712.90;31372 B11712.119;31512 B11712.91;32641 B11712.141;35086 B11712.96;37240 B\
    11712.152;37379 B11712.97;38332 B11712.135;38433 B11712.98;38938 B11712.153;39102 B11712.99;32\
    621 B11712.142;35083 B11712.104;38347 B11712.126;38444 B11712.105;37245 B11712.167;37393 B1171\
    2.106;38948 B11712.164;39122 B11712.107;41141 B11712.143;41184 B11712.112;41258 B11712.130;413\
    49 B11712.113;41263 B11712.139;41354 B11712.114;41402 B11712.131;41459 B11712.115"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09732 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2203941) 67108864, degreeTerms% "09732 1;09\
    734 -1;25773 -1;27600 -1;27318 -1;29167 -1;28352 -1;31667 -1;29224 -1;31802 -1;32641 -1;35\
    086 -1;37240 -1;37379 -1;38332 -1;38433 -1;38938 -1;39102 -1;37037 -1;38807 -1;37271 -1;38\
    977 -1;37295 -1;39004 -1;37557 -1;39837 -1;41141 -1;41184 -1;41258 -1;41349 -1;41263 -1;41\
    354 -1;41402 -1;41459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09734 B11712.83;25773 B11712.144;27600 B11712.92;27318 B11712.120;29167 B11712.93;28352 B11712\
    .134;31667 B11712.94;29224 B11712.121;31802 B11712.95;32641 B11712.141;35086 B11712.96;37240 B\
    11712.152;37379 B11712.97;38332 B11712.135;38433 B11712.98;38938 B11712.153;39102 B11712.99;37\
    037 B11712.145;38807 B11712.108;37271 B11712.128;38977 B11712.109;37295 B11712.138;39004 B1171\
    2.110;37557 B11712.129;39837 B11712.111;41141 B11712.143;41184 B11712.112;41258 B11712.130;413\
    49 B11712.113;41263 B11712.139;41354 B11712.114;41402 B11712.131;41459 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09732 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-707005) 67108864, degreeTerms% "09732 1;09\
    733 -1;25747 -1;27604 -1;28312 -1;31691 -1;27332 -1;29197 -1;29248 -1;31841 -1;32621 -1;35\
    083 -1;38347 -1;38444 -1;37245 -1;37393 -1;38948 -1;39122 -1;37037 -1;38807 -1;37271 -1;38\
    977 -1;37295 -1;39004 -1;37557 -1;39837 -1;41141 -1;41184 -1;41258 -1;41349 -1;41263 -1;41\
    354 -1;41402 -1;41459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09733 B11712.83;25747 B11712.146;27604 B11712.100;28312 B11712.124;31691 B11712.101;27332 B117\
    12.136;29197 B11712.102;29248 B11712.125;31841 B11712.103;32621 B11712.142;35083 B11712.104;38\
    347 B11712.126;38444 B11712.105;37245 B11712.167;37393 B11712.106;38948 B11712.164;39122 B1171\
    2.107;37037 B11712.145;38807 B11712.108;37271 B11712.128;38977 B11712.109;37295 B11712.138;390\
    04 B11712.110;37557 B11712.129;39837 B11712.111;41141 B11712.143;41184 B11712.112;41258 B11712\
    .130;41349 B11712.113;41263 B11712.139;41354 B11712.114;41402 B11712.131;41459 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09739 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2443863) 67108864, degreeTerms% "09739 1;0\
    9743 -1;18276 -1;20201 -2;21166 -1;25016 -1;28646 -2;31513 -1;27601 -2;29172 -2;31671 -2;3\
    1808 -2;35085 -2;37383 -2;38436 -2;39107 -2;38809 -1;38980 -2;39839 -1;41185 -1;41351 -2;4\
    1460 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09743 B11712.147;18276 B11712.84;20201 B11712.85;20201 B11712.86;21166 B11712.87;25016 B11712.\
    88;28646 B11712.89;28646 B11712.90;31513 B11712.91;27601 B11712.92;29172 B11712.93;31671 B1171\
    2.94;31808 B11712.95;35085 B11712.96;37383 B11712.97;38436 B11712.98;39107 B11712.99;27601 B11\
    712.100;31671 B11712.101;29172 B11712.102;31808 B11712.103;35085 B11712.104;38436 B11712.105;3\
    7383 B11712.106;39107 B11712.107;38809 B11712.108;38980 B11712.109;38980 B11712.110;39839 B117\
    12.111;41185 B11712.112;41351 B11712.113;41351 B11712.114;41460 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09739 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-5044157) 67108864, degreeTerms% "09739 1;0\
    9742 -1;18655 -1;20201 -1;20424 -1;21166 -1;28307 -1;28646 -1;31373 -1;31513 -1;27321 -1;2\
    9172 -1;29227 -2;31808 -2;37242 -1;37383 -1;38941 -2;39107 -2;28317 -1;31671 -1;38335 -1;3\
    8436 -1;37274 -1;38980 -1;37559 -1;39839 -1;41260 -1;41351 -1;41403 -1;41460 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09742 B11712.147;18655 B11712.116;20201 B11712.85;20424 B11712.117;21166 B11712.87;28307 B1171\
    2.151;28646 B11712.89;31373 B11712.119;31513 B11712.91;27321 B11712.120;29172 B11712.93;29227 \
    B11712.121;31808 B11712.95;37242 B11712.152;37383 B11712.97;38941 B11712.153;39107 B11712.99;2\
    8317 B11712.124;31671 B11712.101;29227 B11712.125;31808 B11712.103;38335 B11712.126;38436 B117\
    12.105;38941 B11712.164;39107 B11712.107;37274 B11712.128;38980 B11712.109;37559 B11712.129;39\
    839 B11712.111;41260 B11712.130;41351 B11712.113;41403 B11712.131;41460 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09739 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5044157) 67108864, degreeTerms% "09739 1;0\
    9742 -1;18655 -1;20201 -1;20424 -1;21166 -1;28307 -1;28646 -1;31373 -1;31513 -1;28317 -1;3\
    1671 -1;29227 -2;31808 -2;38335 -1;38436 -1;38941 -2;39107 -2;27321 -1;29172 -1;37242 -1;3\
    7383 -1;37274 -1;38980 -1;37559 -1;39839 -1;41260 -1;41351 -1;41403 -1;41460 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09742 B11712.147;18655 B11712.116;20201 B11712.85;20424 B11712.117;21166 B11712.87;28307 B1171\
    2.151;28646 B11712.89;31373 B11712.119;31513 B11712.91;27321 B11712.120;29172 B11712.93;29227 \
    B11712.121;31808 B11712.95;37242 B11712.152;37383 B11712.97;38941 B11712.153;39107 B11712.99;2\
    8317 B11712.124;31671 B11712.101;29227 B11712.125;31808 B11712.103;38335 B11712.126;38436 B117\
    12.105;38941 B11712.164;39107 B11712.107;37274 B11712.128;38980 B11712.109;37559 B11712.129;39\
    839 B11712.111;41260 B11712.130;41351 B11712.113;41403 B11712.131;41460 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09739 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3871001) 33554432, degreeTerms% "09739 1;0\
    9741 -1;24236 -1;25016 -1;28307 -2;28646 -2;31373 -1;31513 -1;32626 -2;35085 -2;37242 -2;3\
    7383 -2;38335 -2;38436 -2;38941 -2;39107 -2;41142 -1;41185 -1;41260 -2;41351 -2;41403 -1;4\
    1460 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09741 B11712.147;24236 B11712.140;25016 B11712.88;28307 B11712.151;28646 B11712.89;28307 B1171\
    2.166;28646 B11712.90;31373 B11712.119;31513 B11712.91;32626 B11712.141;35085 B11712.96;37242 \
    B11712.152;37383 B11712.97;38335 B11712.135;38436 B11712.98;38941 B11712.153;39107 B11712.99;3\
    2626 B11712.142;35085 B11712.104;38335 B11712.126;38436 B11712.105;37242 B11712.167;37383 B117\
    12.106;38941 B11712.164;39107 B11712.107;41142 B11712.143;41185 B11712.112;41260 B11712.130;41\
    351 B11712.113;41260 B11712.139;41351 B11712.114;41403 B11712.131;41460 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09739 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2729051) 67108864, degreeTerms% "09739 1;0\
    9740 -1;25751 -1;27601 -1;27321 -1;29172 -1;28317 -1;31671 -1;29227 -1;31808 -1;32626 -1;3\
    5085 -1;37242 -1;37383 -1;38335 -1;38436 -1;38941 -1;39107 -1;37040 -1;38809 -1;37274 -2;3\
    8980 -2;37559 -1;39839 -1;41142 -1;41185 -1;41260 -2;41351 -2;41403 -1;41460 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09740 B11712.147;25751 B11712.144;27601 B11712.92;27321 B11712.120;29172 B11712.93;28317 B1171\
    2.134;31671 B11712.94;29227 B11712.121;31808 B11712.95;32626 B11712.141;35085 B11712.96;37242 \
    B11712.152;37383 B11712.97;38335 B11712.135;38436 B11712.98;38941 B11712.153;39107 B11712.99;3\
    7040 B11712.145;38809 B11712.108;37274 B11712.128;38980 B11712.109;37274 B11712.138;38980 B117\
    12.110;37559 B11712.129;39839 B11712.111;41142 B11712.143;41185 B11712.112;41260 B11712.130;41\
    351 B11712.113;41260 B11712.139;41351 B11712.114;41403 B11712.131;41460 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11872


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09739 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2729051) 67108864, degreeTerms% "09739 1;09740 \
    -1;25751 -1;27601 -1;28317 -1;31671 -1;27321 -1;29172 -1;29227 -1;31808 -1;32626 -1;35085 -1;3\
    8335 -1;38436 -1;37242 -1;37383 -1;38941 -1;39107 -1;37040 -1;38809 -1;37274 -2;38980 -2;3755\
    9 -1;39839 -1;41142 -1;41185 -1;41260 -2;41351 -2;41403 -1;41460 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09740 B11712.147;25751 B11712.144;27601 B11712.92;27321 B11712.120;29172 B11712.93;28317 B1171\
    2.134;31671 B11712.94;29227 B11712.121;31808 B11712.95;32626 B11712.141;35085 B11712.96;37242 \
    B11712.152;37383 B11712.97;38335 B11712.135;38436 B11712.98;38941 B11712.153;39107 B11712.99;3\
    7040 B11712.145;38809 B11712.108;37274 B11712.128;38980 B11712.109;37274 B11712.138;38980 B117\
    12.110;37559 B11712.129;39839 B11712.111;41142 B11712.143;41185 B11712.112;41260 B11712.130;41\
    351 B11712.113;41260 B11712.139;41351 B11712.114;41403 B11712.131;41460 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09744 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-729959) 8388608, degreeTerms% "09744 1;0974\
    6 -1;18277 -1;20205 -2;21167 -1;24869 -1;28654 -4;31516 -2;27474 -2;29709 -2;32341 -2;3353\
    9 -2;37091 -2;38505 -2;39279 -4;31376 -1;39123 -2;41150 -1;41480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09746 B11712.169;18277 B11712.170;20205 B11712.171;20205 B11712.172;21167 B11712.173;24869 B11\
    712.174;28654 B11712.175;28654 B11712.176;31516 B11712.177;27474 B11712.178;29709 B11712.179;3\
    2341 B11712.180;33539 B11712.181;28654 B11712.182;37091 B11712.183;38505 B11712.184;39279 B117\
    12.185;27474 B11712.186;32341 B11712.187;29709 B11712.188;33539 B11712.189;28654 B11712.190;38\
    505 B11712.191;37091 B11712.192;39279 B11712.193;31376 B11712.194;39123 B11712.195;39123 B1171\
    2.196;41150 B11712.197;31516 B11712.198;39279 B11712.199;39279 B11712.200;41480 B11712.201"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09744 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-270797) 67108864, degreeTerms% "09744 1;09745 -\
    1;19038 -1;20205 -1;21090 -1;21167 -1;27474 -1;28654 -1;31376 -1;31516 -1;27778 -1;29709 -2;33\
    315 -3;33539 -3;37091 -1;39123 -3;39279 -3;32137 -1;32341 -2;38505 -1;41121 -1;41150 -2;41480 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09745 B11712.202;19038 B11712.203;20205 B11712.171;21090 B11712.204;21167 B11712.173;27474 B11\
    712.205;28654 B11712.175;31376 B11712.206;31516 B11712.177;27778 B11712.207;29709 B11712.179;3\
    3315 B11712.208;33539 B11712.181;29709 B11712.209;37091 B11712.183;39123 B11712.210;39279 B117\
    12.185;32137 B11712.211;32341 B11712.187;33315 B11712.212;33539 B11712.189;32341 B11712.213;38\
    505 B11712.191;39123 B11712.214;39279 B11712.193;33315 B11712.215;39123 B11712.195;41121 B1171\
    2.216;41150 B11712.197;33539 B11712.217;39279 B11712.199;41150 B11712.218;41480 B11712.201"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09744 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-270797) 67108864, degreeTerms% "09744 1;09745 -\
    1;19038 -1;20205 -1;21090 -1;21167 -1;27474 -1;28654 -1;31376 -1;31516 -1;32137 -1;32341 -2;33\
    315 -3;33539 -3;38505 -1;39123 -3;39279 -3;27778 -1;29709 -2;37091 -1;41121 -1;41150 -2;41480 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09745 B11712.202;19038 B11712.203;20205 B11712.171;21090 B11712.204;21167 B11712.173;27474 B11\
    712.205;28654 B11712.175;31376 B11712.206;31516 B11712.177;27778 B11712.207;29709 B11712.179;3\
    3315 B11712.208;33539 B11712.181;29709 B11712.209;37091 B11712.183;39123 B11712.210;39279 B117\
    12.185;32137 B11712.211;32341 B11712.187;33315 B11712.212;33539 B11712.189;32341 B11712.213;38\
    505 B11712.191;39123 B11712.214;39279 B11712.193;33315 B11712.215;39123 B11712.195;41121 B1171\
    2.216;41150 B11712.197;33539 B11712.217;39279 B11712.199;41150 B11712.218;41480 B11712.201"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09744 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-729959) 8388608, degreeTerms% "09744 1;0974\
    6 -1;18277 -1;24869 -1;27474 -2;28654 -4;31376 -1;31516 -2;20205 -2;29709 -2;37091 -2;3234\
    1 -2;38505 -2;39123 -2;39279 -4;21167 -1;33539 -2;41150 -1;41480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09746 B11712.169;18277 B11712.170;20205 B11712.171;20205 B11712.172;21167 B11712.173;24869 B11\
    712.174;28654 B11712.175;28654 B11712.176;31516 B11712.177;27474 B11712.178;29709 B11712.179;3\
    2341 B11712.180;33539 B11712.181;28654 B11712.182;37091 B11712.183;38505 B11712.184;39279 B117\
    12.185;27474 B11712.186;32341 B11712.187;29709 B11712.188;33539 B11712.189;28654 B11712.190;38\
    505 B11712.191;37091 B11712.192;39279 B11712.193;31376 B11712.194;39123 B11712.195;39123 B1171\
    2.196;41150 B11712.197;31516 B11712.198;39279 B11712.199;39279 B11712.200;41480 B11712.201"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09744 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-270797) 67108864, degreeTerms% "09744 1;09745 -\
    1;19038 -1;27474 -1;27778 -1;29709 -2;32137 -1;32341 -2;33315 -3;33539 -3;20205 -1;28654 -1;37\
    091 -1;38505 -1;39123 -3;39279 -3;21090 -1;31376 -1;41121 -1;41150 -2;21167 -1;31516 -1;41480 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09745 B11712.202;19038 B11712.203;20205 B11712.171;21090 B11712.204;21167 B11712.173;27474 B11\
    712.205;28654 B11712.175;31376 B11712.206;31516 B11712.177;27778 B11712.207;29709 B11712.179;3\
    3315 B11712.208;33539 B11712.181;29709 B11712.209;37091 B11712.183;39123 B11712.210;39279 B117\
    12.185;32137 B11712.211;32341 B11712.187;33315 B11712.212;33539 B11712.189;32341 B11712.213;38\
    505 B11712.191;39123 B11712.214;39279 B11712.193;33315 B11712.215;39123 B11712.195;41121 B1171\
    2.216;41150 B11712.197;33539 B11712.217;39279 B11712.199;41150 B11712.218;41480 B11712.201"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09744 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-270797) 67108864, degreeTerms% "09744 1;09745 -\
    1;19038 -1;27474 -1;32137 -1;32341 -2;27778 -1;29709 -2;33315 -3;33539 -3;20205 -1;28654 -1;38\
    505 -1;37091 -1;39123 -3;39279 -3;21090 -1;31376 -1;41121 -1;41150 -2;21167 -1;31516 -1;41480 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09745 B11712.202;19038 B11712.203;20205 B11712.171;21090 B11712.204;21167 B11712.173;27474 B11\
    712.205;28654 B11712.175;31376 B11712.206;31516 B11712.177;27778 B11712.207;29709 B11712.179;3\
    3315 B11712.208;33539 B11712.181;29709 B11712.209;37091 B11712.183;39123 B11712.210;39279 B117\
    12.185;32137 B11712.211;32341 B11712.187;33315 B11712.212;33539 B11712.189;32341 B11712.213;38\
    505 B11712.191;39123 B11712.214;39279 B11712.193;33315 B11712.215;39123 B11712.195;41121 B1171\
    2.216;41150 B11712.197;33539 B11712.217;39279 B11712.199;41150 B11712.218;41480 B11712.201"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09747 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5743673) 33554432, degreeTerms% "09747 1;09\
    753 -1;18278 -1;20206 -1;20207 -1;21169 -1;24870 -1;28656 -1;28657 -1;31518 -1;27466 -1;29\
    700 -1;32333 -1;33530 -1;28658 -1;37092 -1;38506 -1;39280 -1;27475 -1;32342 -1;29711 -1;33\
    540 -1;28661 -1;38507 -1;37094 -1;39281 -1;31378 -1;39127 -1;39132 -1;41151 -1;31519 -1;39\
    283 -1;39288 -1;41481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09753 B11712.219;18278 B11712.170;20206 B11712.171;20207 B11712.172;21169 B11712.173;24870 B11\
    712.174;28656 B11712.175;28657 B11712.176;31518 B11712.177;27466 B11712.178;29700 B11712.179;3\
    2333 B11712.180;33530 B11712.181;28658 B11712.182;37092 B11712.183;38506 B11712.184;39280 B117\
    12.185;27475 B11712.186;32342 B11712.187;29711 B11712.188;33540 B11712.189;28661 B11712.190;38\
    507 B11712.191;37094 B11712.192;39281 B11712.193;31378 B11712.194;39127 B11712.195;39132 B1171\
    2.196;41151 B11712.197;31519 B11712.198;39283 B11712.199;39288 B11712.200;41481 B11712.201"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09747 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (903291) 67108864, degreeTerms% "09747 1;0975\
    2 -1;19039 -1;20206 -1;21091 -1;21169 -1;27479 -1;28656 -1;31377 -1;31518 -1;27763 -1;2970\
    0 -1;33306 -1;33530 -1;29712 -1;37092 -1;39124 -1;39280 -1;32138 -1;32342 -1;33316 -1;3354\
    0 -1;32343 -1;38507 -1;39125 -1;39281 -1;33317 -1;39127 -1;41122 -1;41151 -1;33542 -1;3928\
    3 -1;41154 -1;41481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09752 B11712.219;19039 B11712.203;20206 B11712.171;21091 B11712.204;21169 B11712.173;27479 B11\
    712.205;28656 B11712.175;31377 B11712.206;31518 B11712.177;27763 B11712.220;29700 B11712.179;3\
    3306 B11712.208;33530 B11712.181;29712 B11712.209;37092 B11712.183;39124 B11712.210;39280 B117\
    12.185;32138 B11712.211;32342 B11712.187;33316 B11712.212;33540 B11712.189;32343 B11712.213;38\
    507 B11712.191;39125 B11712.214;39281 B11712.193;33317 B11712.215;39127 B11712.195;41122 B1171\
    2.216;41151 B11712.197;33542 B11712.217;39283 B11712.199;41154 B11712.218;41481 B11712.201"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09747 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3416569) 33554432, degreeTerms% "09747 1;09\
    751 -1;19040 -1;20207 -1;21091 -1;21169 -1;27481 -1;28657 -1;31377 -1;31518 -1;32129 -1;32\
    333 -1;33306 -1;33530 -1;32346 -1;38506 -1;39124 -1;39280 -1;27779 -1;29711 -1;33316 -1;33\
    540 -1;29717 -1;37094 -1;39125 -1;39281 -1;33321 -1;39132 -1;41122 -1;41151 -1;33546 -1;39\
    288 -1;41154 -1;41481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09751 B11712.219;19040 B11712.221;20207 B11712.172;21091 B11712.204;21169 B11712.173;27481 B11\
    712.222;28657 B11712.176;31377 B11712.206;31518 B11712.177;32129 B11712.223;32333 B11712.180;3\
    3306 B11712.208;33530 B11712.181;32346 B11712.224;38506 B11712.184;39124 B11712.210;39280 B117\
    12.185;27779 B11712.225;29711 B11712.188;33316 B11712.212;33540 B11712.189;29717 B11712.226;37\
    094 B11712.192;39125 B11712.214;39281 B11712.193;33321 B11712.227;39132 B11712.196;41122 B1171\
    2.216;41151 B11712.197;33546 B11712.228;39288 B11712.200;41154 B11712.218;41481 B11712.201"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09747 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-523871) 4194304, degreeTerms% "09747 1;09750 -\
    1;18280 -1;24870 -1;27479 -1;28656 -1;27481 -1;28657 -1;31377 -1;31518 -1;20208 -1;28658 -1;29\
    712 -1;37092 -1;32346 -1;38506 -1;39124 -1;39280 -1;20210 -1;28661 -1;32343 -1;38507 -1;29717 \
    -1;37094 -1;39125 -1;39281 -1;21170 -1;31519 -1;33542 -1;39283 -1;33546 -1;39288 -1;41154 -1;4\
    1481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09750 B11712.219;18280 B11712.229;24870 B11712.174;27479 B11712.205;28656 B11712.175;27481 B11\
    712.222;28657 B11712.176;31377 B11712.206;31518 B11712.177;20208 B11712.230;28658 B11712.182;2\
    9712 B11712.209;37092 B11712.183;32346 B11712.224;38506 B11712.184;39124 B11712.210;39280 B117\
    12.185;20210 B11712.231;28661 B11712.190;32343 B11712.213;38507 B11712.191;29717 B11712.226;37\
    094 B11712.192;39125 B11712.214;39281 B11712.193;21170 B11712.232;31519 B11712.198;33542 B1171\
    2.217;39283 B11712.199;33546 B11712.228;39288 B11712.200;41154 B11712.218;41481 B11712.201"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09747 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-608313) 67108864, degreeTerms% "09747 1;09\
    749 -1;19020 -1;27466 -1;27763 -1;29700 -1;32129 -1;32333 -1;33306 -1;33530 -1;20208 -1;28\
    658 -1;29712 -1;37092 -1;32346 -1;38506 -1;39124 -1;39280 -1;21092 -1;31378 -1;33317 -1;39\
    127 -1;33321 -1;39132 -1;41122 -1;41151 -1;21170 -1;31519 -1;33542 -1;39283 -1;33546 -1;39\
    288 -1;41154 -1;41481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09749 B11712.219;19020 B11712.233;27466 B11712.178;27763 B11712.220;29700 B11712.179;32129 B11\
    712.223;32333 B11712.180;33306 B11712.208;33530 B11712.181;20208 B11712.230;28658 B11712.182;2\
    9712 B11712.209;37092 B11712.183;32346 B11712.224;38506 B11712.184;39124 B11712.210;39280 B117\
    12.185;21092 B11712.234;31378 B11712.194;33317 B11712.215;39127 B11712.195;33321 B11712.227;39\
    132 B11712.196;41122 B11712.216;41151 B11712.197;21170 B11712.232;31519 B11712.198;33542 B1171\
    2.217;39283 B11712.199;33546 B11712.228;39288 B11712.200;41154 B11712.218;41481 B11712.201"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09747 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-107849) 67108864, degreeTerms% "09747 1;09\
    748 -1;19041 -1;27475 -1;32138 -1;32342 -1;27779 -1;29711 -1;33316 -1;33540 -1;20210 -1;28\
    661 -1;32343 -1;38507 -1;29717 -1;37094 -1;39125 -1;39281 -1;21092 -1;31378 -1;33317 -1;39\
    127 -1;33321 -1;39132 -1;41122 -1;41151 -1;21170 -1;31519 -1;33542 -1;39283 -1;33546 -1;39\
    288 -1;41154 -1;41481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09748 B11712.219;19041 B11712.235;27475 B11712.186;32138 B11712.211;32342 B11712.187;27779 B11\
    712.225;29711 B11712.188;33316 B11712.212;33540 B11712.189;20210 B11712.231;28661 B11712.190;3\
    2343 B11712.213;38507 B11712.191;29717 B11712.226;37094 B11712.192;39125 B11712.214;39281 B117\
    12.193;21092 B11712.234;31378 B11712.194;33317 B11712.215;39127 B11712.195;33321 B11712.227;39\
    132 B11712.196;41122 B11712.216;41151 B11712.197;21170 B11712.232;31519 B11712.198;33542 B1171\
    2.217;39283 B11712.199;33546 B11712.228;39288 B11712.200;41154 B11712.218;41481 B11712.201"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09754 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-14082225) 67108864, degreeTerms% "09754 1;\
    09757 -1;18281 -1;20209 -1;20211 -1;21172 -1;24872 -1;28660 -2;28662 -2;31521 -2;27480 -1;\
    29714 -1;32344 -1;33543 -1;37096 -2;38508 -1;39284 -2;27477 -1;32345 -1;29715 -1;33545 -1;\
    38510 -1;39289 -2;31380 -1;39133 -1;39128 -1;41155 -1;41482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09757 B11712.202;18281 B11712.170;20209 B11712.171;20211 B11712.172;21172 B11712.173;24872 B11\
    712.174;28660 B11712.175;28662 B11712.176;31521 B11712.177;27480 B11712.178;29714 B11712.179;3\
    2344 B11712.180;33543 B11712.181;28662 B11712.182;37096 B11712.183;38508 B11712.184;39284 B117\
    12.185;27477 B11712.186;32345 B11712.187;29715 B11712.188;33545 B11712.189;28660 B11712.190;38\
    510 B11712.191;37096 B11712.236;39289 B11712.193;31380 B11712.237;39133 B11712.195;39128 B1171\
    2.196;41155 B11712.197;31521 B11712.238;39289 B11712.199;39284 B11712.200;41482 B11712.201"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09754 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-5940887) 67108864, degreeTerms% "09754 1;0\
    9755 -1;19027 -1;20209 -1;21094 -1;21172 -1;27477 -1;28660 -1;31380 -1;31521 -1;27770 -1;2\
    9714 -1;33318 -1;33543 -1;29715 -1;37096 -1;39128 -1;39284 -1;32140 -1;32345 -2;33320 -2;3\
    3545 -2;38510 -1;39133 -2;39289 -2;41124 -1;41155 -2;41482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09755 B11712.202;19027 B11712.203;20209 B11712.171;21094 B11712.204;21172 B11712.173;27477 B11\
    712.205;28660 B11712.175;31380 B11712.206;31521 B11712.177;27770 B11712.207;29714 B11712.179;3\
    3318 B11712.208;33543 B11712.181;29715 B11712.209;37096 B11712.183;39128 B11712.210;39284 B117\
    12.185;32140 B11712.211;32345 B11712.187;33320 B11712.212;33545 B11712.189;32345 B11712.213;38\
    510 B11712.191;39133 B11712.214;39289 B11712.193;33320 B11712.215;39133 B11712.195;41124 B1171\
    2.216;41155 B11712.197;33545 B11712.217;39289 B11712.199;41155 B11712.239;41482 B11712.201"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09754 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (978493) 67108864, degreeTerms% "09754 1;09756 -\
    1;19042 -1;20211 -1;21094 -1;21172 -1;27480 -1;28662 -1;31380 -1;31521 -1;32139 -1;32344 -2;33\
    318 -2;33543 -2;38508 -1;39128 -2;39284 -2;27770 -1;29715 -1;33320 -1;33545 -1;29714 -1;37096 \
    -1;39133 -1;39289 -1;41124 -1;41155 -2;41482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09756 B11712.202;19042 B11712.221;20211 B11712.172;21094 B11712.204;21172 B11712.173;27480 B11\
    712.222;28662 B11712.176;31380 B11712.206;31521 B11712.177;32139 B11712.223;32344 B11712.180;3\
    3318 B11712.208;33543 B11712.181;32344 B11712.224;38508 B11712.184;39128 B11712.210;39284 B117\
    12.185;27770 B11712.240;29715 B11712.188;33320 B11712.212;33545 B11712.189;29714 B11712.226;37\
    096 B11712.236;39133 B11712.214;39289 B11712.193;33318 B11712.227;39128 B11712.196;41124 B1171\
    2.216;41155 B11712.197;33543 B11712.228;39284 B11712.200;41155 B11712.239;41482 B11712.201"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11888


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09754 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-14082225) 67108864, degreeTerms% "09754 1;0\
    9757 -1;18281 -1;24872 -1;27477 -1;28660 -2;27480 -1;28662 -2;31380 -1;31521 -2;20211 -1;2\
    9715 -1;37096 -2;32344 -1;38508 -1;39128 -1;39284 -2;20209 -1;32345 -1;38510 -1;29714 -1;3\
    9133 -1;39289 -2;21172 -1;33545 -1;33543 -1;41155 -1;41482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09757 B11712.202;18281 B11712.170;20209 B11712.171;20211 B11712.172;21172 B11712.173;24872 B11\
    712.174;28660 B11712.175;28662 B11712.176;31521 B11712.177;27480 B11712.178;29714 B11712.179;3\
    2344 B11712.180;33543 B11712.181;28662 B11712.182;37096 B11712.183;38508 B11712.184;39284 B117\
    12.185;27477 B11712.186;32345 B11712.187;29715 B11712.188;33545 B11712.189;28660 B11712.190;38\
    510 B11712.191;37096 B11712.236;39289 B11712.193;31380 B11712.237;39133 B11712.195;39128 B1171\
    2.196;41155 B11712.197;31521 B11712.238;39289 B11712.199;39284 B11712.200;41482 B11712.201"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09754 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (978493) 67108864, degreeTerms% "09754 1;0975\
    6 -1;19042 -1;27480 -1;27770 -1;29714 -1;32139 -1;32344 -2;33318 -2;33543 -2;20211 -1;2866\
    2 -1;29715 -1;37096 -1;38508 -1;39128 -2;39284 -2;21094 -1;31380 -1;33320 -1;39133 -1;4112\
    4 -1;41155 -2;21172 -1;31521 -1;33545 -1;39289 -1;41482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09756 B11712.202;19042 B11712.221;20211 B11712.172;21094 B11712.204;21172 B11712.173;27480 B11\
    712.222;28662 B11712.176;31380 B11712.206;31521 B11712.177;32139 B11712.223;32344 B11712.180;3\
    3318 B11712.208;33543 B11712.181;32344 B11712.224;38508 B11712.184;39128 B11712.210;39284 B117\
    12.185;27770 B11712.240;29715 B11712.188;33320 B11712.212;33545 B11712.189;29714 B11712.226;37\
    096 B11712.236;39133 B11712.214;39289 B11712.193;33318 B11712.227;39128 B11712.196;41124 B1171\
    2.216;41155 B11712.197;33543 B11712.228;39284 B11712.200;41155 B11712.239;41482 B11712.201"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09754 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5940887) 67108864, degreeTerms% "09754 1;09755 \
    -1;19027 -1;27477 -1;32140 -1;32345 -2;27770 -1;29715 -1;33320 -2;33545 -2;20209 -1;28660 -1;3\
    8510 -1;29714 -1;37096 -1;39133 -2;39289 -2;21094 -1;31380 -1;33318 -1;39128 -1;41124 -1;4115\
    5 -2;21172 -1;31521 -1;33543 -1;39284 -1;41482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09755 B11712.202;19027 B11712.203;20209 B11712.171;21094 B11712.204;21172 B11712.173;27477 B11\
    712.205;28660 B11712.175;31380 B11712.206;31521 B11712.177;27770 B11712.207;29714 B11712.179;3\
    3318 B11712.208;33543 B11712.181;29715 B11712.209;37096 B11712.183;39128 B11712.210;39284 B117\
    12.185;32140 B11712.211;32345 B11712.187;33320 B11712.212;33545 B11712.189;32345 B11712.213;38\
    510 B11712.191;39133 B11712.214;39289 B11712.193;33320 B11712.215;39133 B11712.195;41124 B1171\
    2.216;41155 B11712.197;33545 B11712.217;39289 B11712.199;41155 B11712.239;41482 B11712.201"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09758 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2795059) 67108864, degreeTerms% "09758 1;09\
    764 -1;18282 -1;20212 -1;20218 -1;21173 -1;24873 -1;28673 -1;28681 -1;31523 -1;27465 -1;29\
    699 -1;32331 -1;33529 -1;28688 -1;37097 -1;38511 -1;39290 -1;27482 -1;32348 -1;29726 -1;33\
    548 -1;28703 -1;38519 -1;37115 -1;39300 -1;31391 -1;39161 -1;39186 -1;41156 -1;31530 -1;39\
    317 -1;39342 -1;41483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09764 B11712.219;18282 B11712.170;20212 B11712.171;20218 B11712.172;21173 B11712.173;24873 B11\
    712.174;28673 B11712.175;28681 B11712.176;31523 B11712.177;27465 B11712.178;29699 B11712.179;3\
    2331 B11712.180;33529 B11712.181;28688 B11712.182;37097 B11712.183;38511 B11712.184;39290 B117\
    12.185;27482 B11712.186;32348 B11712.187;29726 B11712.188;33548 B11712.189;28703 B11712.190;38\
    519 B11712.191;37115 B11712.192;39300 B11712.193;31391 B11712.194;39161 B11712.195;39186 B1171\
    2.196;41156 B11712.197;31530 B11712.198;39317 B11712.199;39342 B11712.200;41483 B11712.201"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09758 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (2107895) 67108864, degreeTerms% "09758 1;09763 -\
    1;19043 -1;20212 -1;21095 -1;21173 -1;27504 -1;28673 -1;31382 -1;31523 -1;27757 -1;29699 -1;33\
    305 -1;33529 -1;29733 -1;37097 -1;39134 -1;39290 -1;32142 -1;32348 -1;33323 -1;33548 -1;32354 \
    -1;38519 -1;39144 -1;39300 -1;33315 -1;39161 -1;41125 -1;41156 -1;33563 -1;39317 -1;41180 -1;4\
    1483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09763 B11712.219;19043 B11712.203;20212 B11712.171;21095 B11712.204;21173 B11712.173;27504 B11\
    712.205;28673 B11712.175;31382 B11712.206;31523 B11712.177;27757 B11712.220;29699 B11712.179;3\
    3305 B11712.208;33529 B11712.181;29733 B11712.209;37097 B11712.183;39134 B11712.210;39290 B117\
    12.185;32142 B11712.211;32348 B11712.187;33323 B11712.212;33548 B11712.189;32354 B11712.213;38\
    519 B11712.191;39144 B11712.214;39300 B11712.193;33315 B11712.241;39161 B11712.195;41125 B1171\
    2.216;41156 B11712.197;33563 B11712.217;39317 B11712.199;41180 B11712.218;41483 B11712.201"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09758 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3088473) 33554432, degreeTerms% "09758 1;09\
    762 -1;19047 -1;20218 -1;21095 -1;21173 -1;27509 -1;28681 -1;31382 -1;31523 -1;32128 -1;32\
    331 -1;33305 -1;33529 -1;32367 -1;38511 -1;39134 -1;39290 -1;27780 -1;29726 -1;33323 -1;33\
    548 -1;29753 -1;37115 -1;39144 -1;39300 -1;33333 -1;39186 -1;41125 -1;41156 -1;33581 -1;39\
    342 -1;41180 -1;41483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09762 B11712.219;19047 B11712.221;20218 B11712.172;21095 B11712.204;21173 B11712.173;27509 B11\
    712.222;28681 B11712.176;31382 B11712.206;31523 B11712.177;32128 B11712.223;32331 B11712.180;3\
    3305 B11712.208;33529 B11712.181;32367 B11712.224;38511 B11712.184;39134 B11712.210;39290 B117\
    12.185;27780 B11712.225;29726 B11712.188;33323 B11712.212;33548 B11712.189;29753 B11712.226;37\
    115 B11712.192;39144 B11712.214;39300 B11712.193;33333 B11712.227;39186 B11712.196;41125 B1171\
    2.216;41156 B11712.197;33581 B11712.228;39342 B11712.200;41180 B11712.218;41483 B11712.201"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09758 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-983897) 33554432, degreeTerms% "09758 1;09761 -\
    1;18292 -1;24873 -1;27504 -1;28673 -1;27509 -1;28681 -1;31382 -1;31523 -1;20225 -1;28688 -1;29\
    733 -1;37097 -1;32367 -1;38511 -1;39134 -1;39290 -1;20233 -1;28703 -1;32354 -1;38519 -1;29753 \
    -1;37115 -1;39144 -1;39300 -1;21179 -1;31530 -1;33563 -1;39317 -1;33581 -1;39342 -1;41180 -1;4\
    1483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09761 B11712.219;18292 B11712.229;24873 B11712.174;27504 B11712.205;28673 B11712.175;27509 B11\
    712.222;28681 B11712.176;31382 B11712.206;31523 B11712.177;20225 B11712.230;28688 B11712.182;2\
    9733 B11712.209;37097 B11712.183;32367 B11712.224;38511 B11712.184;39134 B11712.210;39290 B117\
    12.185;20233 B11712.231;28703 B11712.190;32354 B11712.213;38519 B11712.191;29753 B11712.226;37\
    115 B11712.192;39144 B11712.214;39300 B11712.193;21179 B11712.232;31530 B11712.198;33563 B1171\
    2.217;39317 B11712.199;33581 B11712.228;39342 B11712.200;41180 B11712.218;41483 B11712.201"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09758 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1739511) 67108864, degreeTerms% "09758 1;09\
    760 -1;19017 -1;27465 -1;27757 -1;29699 -1;32128 -1;32331 -1;33305 -1;33529 -1;20225 -1;28\
    688 -1;29733 -1;37097 -1;32367 -1;38511 -1;39134 -1;39290 -1;21090 -1;31391 -1;33315 -1;39\
    161 -1;33333 -1;39186 -1;41125 -1;41156 -1;21179 -1;31530 -1;33563 -1;39317 -1;33581 -1;39\
    342 -1;41180 -1;41483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09760 B11712.219;19017 B11712.233;27465 B11712.178;27757 B11712.220;29699 B11712.179;32128 B11\
    712.223;32331 B11712.180;33305 B11712.208;33529 B11712.181;20225 B11712.230;28688 B11712.182;2\
    9733 B11712.209;37097 B11712.183;32367 B11712.224;38511 B11712.184;39134 B11712.210;39290 B117\
    12.185;21090 B11712.242;31391 B11712.194;33315 B11712.241;39161 B11712.195;33333 B11712.227;39\
    186 B11712.196;41125 B11712.216;41156 B11712.197;21179 B11712.232;31530 B11712.198;33563 B1171\
    2.217;39317 B11712.199;33581 B11712.228;39342 B11712.200;41180 B11712.218;41483 B11712.201"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09758 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-358495) 16777216, degreeTerms% "09758 1;09759 -\
    1;19050 -1;27482 -1;32142 -1;32348 -1;27780 -1;29726 -1;33323 -1;33548 -1;20233 -1;28703 -1;32\
    354 -1;38519 -1;29753 -1;37115 -1;39144 -1;39300 -1;21090 -1;31391 -1;33315 -1;39161 -1;33333 \
    -1;39186 -1;41125 -1;41156 -1;21179 -1;31530 -1;33563 -1;39317 -1;33581 -1;39342 -1;41180 -1;4\
    1483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09759 B11712.219;19050 B11712.235;27482 B11712.186;32142 B11712.211;32348 B11712.187;27780 B11\
    712.225;29726 B11712.188;33323 B11712.212;33548 B11712.189;20233 B11712.231;28703 B11712.190;3\
    2354 B11712.213;38519 B11712.191;29753 B11712.226;37115 B11712.192;39144 B11712.214;39300 B117\
    12.193;21090 B11712.242;31391 B11712.194;33315 B11712.241;39161 B11712.195;33333 B11712.227;39\
    186 B11712.196;41125 B11712.216;41156 B11712.197;21179 B11712.232;31530 B11712.198;33563 B1171\
    2.217;39317 B11712.199;33581 B11712.228;39342 B11712.200;41180 B11712.218;41483 B11712.201"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09765 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4714101) 67108864, degreeTerms% "09765 1;09769 \
    -1;18283 -1;20213 -2;21174 -1;24874 -1;28674 -2;31524 -1;27467 -2;29702 -2;32334 -2;33531 -2;2\
    8691 -2;37099 -2;38512 -2;39291 -2;31394 -1;39166 -2;41157 -1;31533 -1;39322 -2;41484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09769 B11712.219;18283 B11712.170;20213 B11712.171;20213 B11712.172;21174 B11712.173;24874 B11\
    712.174;28674 B11712.175;28674 B11712.176;31524 B11712.177;27467 B11712.178;29702 B11712.179;3\
    2334 B11712.180;33531 B11712.181;28691 B11712.182;37099 B11712.183;38512 B11712.184;39291 B117\
    12.185;27467 B11712.186;32334 B11712.187;29702 B11712.188;33531 B11712.189;28691 B11712.190;38\
    512 B11712.191;37099 B11712.192;39291 B11712.193;31394 B11712.194;39166 B11712.195;39166 B1171\
    2.196;41157 B11712.197;31533 B11712.198;39322 B11712.199;39322 B11712.200;41484 B11712.201"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09765 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (6249) 67108864, degreeTerms% "09765 1;0976\
    8 -1;19044 -1;20213 -1;21096 -1;21174 -1;27506 -1;28674 -1;31383 -1;31524 -1;27765 -1;2970\
    2 -1;33307 -2;33531 -2;29738 -1;37099 -1;39135 -2;39291 -2;32130 -1;32334 -1;32357 -1;3851\
    2 -1;33321 -1;39166 -1;41126 -1;41157 -1;33567 -1;39322 -1;41182 -1;41484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09768 B11712.243;19044 B11712.203;20213 B11712.171;21096 B11712.204;21174 B11712.173;27506 B11\
    712.205;28674 B11712.175;31383 B11712.206;31524 B11712.177;27765 B11712.220;29702 B11712.179;3\
    3307 B11712.208;33531 B11712.181;29738 B11712.209;37099 B11712.183;39135 B11712.210;39291 B117\
    12.185;32130 B11712.211;32334 B11712.187;33307 B11712.212;33531 B11712.189;32357 B11712.213;38\
    512 B11712.191;39135 B11712.214;39291 B11712.193;33321 B11712.241;39166 B11712.195;41126 B1171\
    2.216;41157 B11712.197;33567 B11712.217;39322 B11712.199;41182 B11712.218;41484 B11712.201"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09765 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (6249) 67108864, degreeTerms% "09765 1;0976\
    8 -1;19044 -1;20213 -1;21096 -1;21174 -1;27506 -1;28674 -1;31383 -1;31524 -1;32130 -1;3233\
    4 -1;33307 -2;33531 -2;32357 -1;38512 -1;39135 -2;39291 -2;27765 -1;29702 -1;29738 -1;3709\
    9 -1;33321 -1;39166 -1;41126 -1;41157 -1;33567 -1;39322 -1;41182 -1;41484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09768 B11712.243;19044 B11712.203;20213 B11712.171;21096 B11712.204;21174 B11712.173;27506 B11\
    712.205;28674 B11712.175;31383 B11712.206;31524 B11712.177;27765 B11712.220;29702 B11712.179;3\
    3307 B11712.208;33531 B11712.181;29738 B11712.209;37099 B11712.183;39135 B11712.210;39291 B117\
    12.185;32130 B11712.211;32334 B11712.187;33307 B11712.212;33531 B11712.189;32357 B11712.213;38\
    512 B11712.191;39135 B11712.214;39291 B11712.193;33321 B11712.241;39166 B11712.195;41126 B1171\
    2.216;41157 B11712.197;33567 B11712.217;39322 B11712.199;41182 B11712.218;41484 B11712.201"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09765 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-246301) 67108864, degreeTerms% "09765 1;09767 \
    -1;18294 -1;24874 -1;27506 -2;28674 -2;31383 -1;31524 -1;20227 -2;28691 -2;29738 -2;37099 -2;3\
    2357 -2;38512 -2;39135 -2;39291 -2;21182 -1;31533 -1;33567 -2;39322 -2;41182 -1;41484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09767 B11712.219;18294 B11712.229;24874 B11712.174;27506 B11712.205;28674 B11712.175;27506 B11\
    712.222;28674 B11712.176;31383 B11712.206;31524 B11712.177;20227 B11712.230;28691 B11712.182;2\
    9738 B11712.209;37099 B11712.183;32357 B11712.224;38512 B11712.184;39135 B11712.210;39291 B117\
    12.185;20227 B11712.231;28691 B11712.190;32357 B11712.213;38512 B11712.191;29738 B11712.226;37\
    099 B11712.192;39135 B11712.214;39291 B11712.193;21182 B11712.232;31533 B11712.198;33567 B1171\
    2.217;39322 B11712.199;33567 B11712.228;39322 B11712.200;41182 B11712.218;41484 B11712.201"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09765 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (102697) 8388608, degreeTerms% "09765 1;0976\
    6 -1;19023 -1;27467 -1;27765 -1;29702 -1;32130 -1;32334 -1;33307 -1;33531 -1;20227 -1;2869\
    1 -1;29738 -1;37099 -1;32357 -1;38512 -1;39135 -1;39291 -1;21092 -1;31394 -1;33321 -2;3916\
    6 -2;41126 -1;41157 -1;21182 -1;31533 -1;33567 -2;39322 -2;41182 -1;41484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09766 B11712.243;19023 B11712.233;27467 B11712.178;27765 B11712.220;29702 B11712.179;32130 B11\
    712.223;32334 B11712.180;33307 B11712.208;33531 B11712.181;20227 B11712.230;28691 B11712.182;2\
    9738 B11712.209;37099 B11712.183;32357 B11712.224;38512 B11712.184;39135 B11712.210;39291 B117\
    12.185;21092 B11712.244;31394 B11712.194;33321 B11712.241;39166 B11712.195;33321 B11712.245;39\
    166 B11712.196;41126 B11712.216;41157 B11712.197;21182 B11712.232;31533 B11712.198;33567 B1171\
    2.217;39322 B11712.199;33567 B11712.228;39322 B11712.200;41182 B11712.218;41484 B11712.201"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09765 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (102697) 8388608, degreeTerms% "09765 1;0976\
    6 -1;19023 -1;27467 -1;32130 -1;32334 -1;27765 -1;29702 -1;33307 -1;33531 -1;20227 -1;2869\
    1 -1;32357 -1;38512 -1;29738 -1;37099 -1;39135 -1;39291 -1;21092 -1;31394 -1;33321 -2;3916\
    6 -2;41126 -1;41157 -1;21182 -1;31533 -1;33567 -2;39322 -2;41182 -1;41484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09766 B11712.243;19023 B11712.233;27467 B11712.178;27765 B11712.220;29702 B11712.179;32130 B11\
    712.223;32334 B11712.180;33307 B11712.208;33531 B11712.181;20227 B11712.230;28691 B11712.182;2\
    9738 B11712.209;37099 B11712.183;32357 B11712.224;38512 B11712.184;39135 B11712.210;39291 B117\
    12.185;21092 B11712.244;31394 B11712.194;33321 B11712.241;39166 B11712.195;33321 B11712.245;39\
    166 B11712.196;41126 B11712.216;41157 B11712.197;21182 B11712.232;31533 B11712.198;33567 B1171\
    2.217;39322 B11712.199;33567 B11712.228;39322 B11712.200;41182 B11712.218;41484 B11712.201"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09770 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2469247) 33554432, degreeTerms% "09770 1;0\
    9773 -1;18285 -1;20214 -1;20223 -1;21175 -1;24876 -1;28675 -2;28685 -2;31525 -2;27471 -1;2\
    9703 -1;32335 -1;33533 -1;37100 -1;38513 -2;39293 -2;27488 -1;32352 -1;29732 -1;33554 -1;3\
    7118 -1;39307 -2;31384 -1;39137 -1;39151 -1;41162 -1;41485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09773 B11712.169;18285 B11712.170;20214 B11712.171;20223 B11712.172;21175 B11712.173;24876 B11\
    712.174;28675 B11712.175;28685 B11712.176;31525 B11712.177;27471 B11712.178;29703 B11712.179;3\
    2335 B11712.180;33533 B11712.181;28675 B11712.182;37100 B11712.183;38513 B11712.184;39293 B117\
    12.185;27488 B11712.186;32352 B11712.187;29732 B11712.188;33554 B11712.189;28685 B11712.190;38\
    513 B11712.246;37118 B11712.192;39307 B11712.193;31384 B11712.194;39137 B11712.195;39151 B1171\
    2.196;41162 B11712.197;31525 B11712.198;39293 B11712.199;39307 B11712.200;41485 B11712.201"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11888
end
end
end

/- ENReplay.Batches.Degree.B0186 -/
section
/- ENReplay.Batches.Degree.B0186 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11904


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09770 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2448545) 67108864, degreeTerms% "09770 1;09772 \
    -1;19021 -1;20214 -1;21093 -1;21175 -1;27471 -1;28675 -1;31384 -1;31525 -1;27760 -1;29703 -2;3\
    3309 -2;33533 -2;37100 -1;39137 -2;39293 -2;32131 -1;32352 -1;33327 -1;33554 -1;32335 -1;3851\
    3 -1;39151 -1;39307 -1;41131 -1;41162 -2;41485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09772 B11904.0;19021 B11904.1;20214 B11904.2;21093 B11904.3;21175 B11904.4;27471 B11904.5;2867\
    5 B11904.6;31384 B11904.7;31525 B11904.8;27760 B11904.9;29703 B11904.10;33309 B11904.11;33533 \
    B11904.12;29703 B11904.13;37100 B11904.14;39137 B11904.15;39293 B11904.16;32131 B11904.17;3235\
    2 B11904.18;33327 B11904.19;33554 B11904.20;32335 B11904.21;38513 B11904.22;39151 B11904.23;39\
    307 B11904.24;33309 B11904.25;39137 B11904.26;41131 B11904.27;41162 B11904.28;33533 B11904.29;\
    39293 B11904.30;41162 B11904.31;41485 B11904.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09770 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4127825) 67108864, degreeTerms% "09770 1;09771 \
    -1;19048 -1;20223 -1;21093 -1;21175 -1;27488 -1;28685 -1;31384 -1;31525 -1;32131 -1;32335 -1;3\
    3309 -1;33533 -1;32352 -1;38513 -1;39137 -1;39293 -1;27781 -1;29732 -2;33327 -2;33554 -2;3711\
    8 -1;39151 -2;39307 -2;41131 -1;41162 -2;41485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09771 B11904.0;19048 B11904.33;20223 B11904.34;21093 B11904.3;21175 B11904.4;27488 B11904\
      .35;28685 B11904.36;31384 B11904.7;31525 B11904.8;32131 B11904.37;32335 B11904.38;33309 \
      B11904.11;33533 B11904.12;32352 B11904.39;38513 B11904.40;39137 B11904.15;39293 B11904.1\
      6;27781 B11904.41;29732 B11904.42;33327 B11904.19;33554 B11904.20;29732 B11904.43;37118 \
      B11904.44;39151 B11904.23;39307 B11904.24;33327 B11904.45;39151 B11904.46;41131 B11904.2\
      7;41162 B11904.28;33554 B11904.47;39307 B11904.48;41162 B11904.31;41485 B11904.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09770 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2469247) 33554432, degreeTerms% "09770 1;09773 \
    -1;18285 -1;24876 -1;27471 -1;28675 -2;27488 -1;28685 -2;31384 -1;31525 -2;20214 -1;29703 -1;3\
    7100 -1;32352 -1;38513 -2;39137 -1;39293 -2;20223 -1;32335 -1;29732 -1;37118 -1;39151 -1;3930\
    7 -2;21175 -1;33533 -1;33554 -1;41162 -1;41485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09773 B11904.0;18285 B11904.49;20214 B11904.2;20223 B11904.34;21175 B11904.4;24876 B11904\
      .50;28675 B11904.6;28685 B11904.36;31525 B11904.8;27471 B11904.51;29703 B11904.10;32335 \
      B11904.38;33533 B11904.12;28675 B11904.52;37100 B11904.14;38513 B11904.40;39293 B11904.1\
      6;27488 B11904.53;32352 B11904.18;29732 B11904.42;33554 B11904.20;28685 B11904.54;38513 \
      B11904.22;37118 B11904.44;39307 B11904.24;31384 B11904.55;39137 B11904.26;39151 B11904.4\
      6;41162 B11904.28;31525 B11904.56;39293 B11904.30;39307 B11904.48;41485 B11904.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09770 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2448545) 67108864, degreeTerms% "09770 1;09772 \
    -1;19021 -1;27471 -1;27760 -1;29703 -2;32131 -1;32335 -1;33309 -2;33533 -2;20214 -1;28675 -1;3\
    7100 -1;32352 -1;38513 -1;39137 -2;39293 -2;21093 -1;31384 -1;33327 -1;39151 -1;41131 -1;4116\
    2 -2;21175 -1;31525 -1;33554 -1;39307 -1;41485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09772 B11904.0;19021 B11904.1;20214 B11904.2;21093 B11904.3;21175 B11904.4;27471 B11904.5;2867\
    5 B11904.6;31384 B11904.7;31525 B11904.8;27760 B11904.9;29703 B11904.10;33309 B11904.11;33533 \
    B11904.12;29703 B11904.13;37100 B11904.14;39137 B11904.15;39293 B11904.16;32131 B11904.17;3235\
    2 B11904.18;33327 B11904.19;33554 B11904.20;32335 B11904.21;38513 B11904.22;39151 B11904.23;39\
    307 B11904.24;33309 B11904.25;39137 B11904.26;41131 B11904.27;41162 B11904.28;33533 B11904.29;\
    39293 B11904.30;41162 B11904.31;41485 B11904.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09770 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4127825) 67108864, degreeTerms% "09770 1;09771 \
    -1;19048 -1;27488 -1;32131 -1;32352 -1;27781 -1;29732 -2;33327 -2;33554 -2;20223 -1;28685 -1;3\
    2335 -1;38513 -1;37118 -1;39151 -2;39307 -2;21093 -1;31384 -1;33309 -1;39137 -1;41131 -1;4116\
    2 -2;21175 -1;31525 -1;33533 -1;39293 -1;41485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09771 B11904.0;19048 B11904.33;20223 B11904.34;21093 B11904.3;21175 B11904.4;27488 B11904\
      .35;28685 B11904.36;31384 B11904.7;31525 B11904.8;32131 B11904.37;32335 B11904.38;33309 \
      B11904.11;33533 B11904.12;32352 B11904.39;38513 B11904.40;39137 B11904.15;39293 B11904.1\
      6;27781 B11904.41;29732 B11904.42;33327 B11904.19;33554 B11904.20;29732 B11904.43;37118 \
      B11904.44;39151 B11904.23;39307 B11904.24;33327 B11904.45;39151 B11904.46;41131 B11904.2\
      7;41162 B11904.28;33554 B11904.47;39307 B11904.48;41162 B11904.31;41485 B11904.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09774 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1802151) 8388608, degreeTerms% "09774 1;09780 -\
    1;18286 -1;20215 -1;20224 -1;21176 -1;24879 -1;28677 -1;28686 -1;31526 -1;27472 -1;29705 -1;32\
    336 -1;33534 -1;28692 -1;37102 -1;38514 -1;39294 -1;27484 -1;32351 -1;29730 -1;33553 -1;28700 \
    -1;38524 -1;37120 -1;39308 -1;31396 -1;39167 -1;39172 -1;41163 -1;31535 -1;39323 -1;39328 -1;4\
    1486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09780 B11904.57;18286 B11904.49;20215 B11904.2;20224 B11904.34;21176 B11904.4;24879 B11904.50;\
    28677 B11904.6;28686 B11904.36;31526 B11904.8;27472 B11904.51;29705 B11904.10;32336 B11904.38;\
    33534 B11904.12;28692 B11904.52;37102 B11904.14;38514 B11904.40;39294 B11904.16;27484 B11904.5\
    3;32351 B11904.18;29730 B11904.42;33553 B11904.20;28700 B11904.54;38524 B11904.58;37120 B11904\
    .44;39308 B11904.24;31396 B11904.55;39167 B11904.26;39172 B11904.46;41163 B11904.28;31535 B119\
    04.56;39323 B11904.30;39328 B11904.48;41486 B11904.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09774 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-154089) 1048576, degreeTerms% "09774 1;0977\
    9 -1;19028 -1;20215 -1;21098 -1;21176 -1;27497 -1;28677 -1;31386 -1;31526 -1;27761 -1;2970\
    5 -1;33310 -1;33534 -1;29736 -1;37102 -1;39138 -1;39294 -1;32145 -1;32351 -1;33326 -1;3355\
    3 -1;32356 -1;38524 -1;39152 -1;39308 -1;33319 -1;39167 -1;41132 -1;41163 -1;33566 -1;3932\
    3 -1;41183 -1;41486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09779 B11904.57;19028 B11904.1;20215 B11904.2;21098 B11904.59;21176 B11904.4;27497 B11904\
      .5;28677 B11904.6;31386 B11904.7;31526 B11904.8;27761 B11904.60;29705 B11904.10;33310 B1\
      1904.11;33534 B11904.12;29736 B11904.13;37102 B11904.14;39138 B11904.15;39294 B11904.16;\
      32145 B11904.61;32351 B11904.18;33326 B11904.19;33553 B11904.20;32356 B11904.21;38524 B1\
      1904.58;39152 B11904.23;39308 B11904.24;33319 B11904.62;39167 B11904.26;41132 B11904.27;\
      41163 B11904.28;33566 B11904.29;39323 B11904.30;41183 B11904.31;41486 B11904.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09774 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-405567) 4194304, degreeTerms% "09774 1;0977\
    8 -1;19049 -1;20224 -1;21098 -1;21176 -1;27508 -1;28686 -1;31386 -1;31526 -1;32132 -1;3233\
    6 -1;33310 -1;33534 -1;32361 -1;38514 -1;39138 -1;39294 -1;27772 -1;29730 -1;33326 -1;3355\
    3 -1;29747 -1;37120 -1;39152 -1;39308 -1;33327 -1;39172 -1;41132 -1;41163 -1;33572 -1;3932\
    8 -1;41183 -1;41486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09778 B11904.57;19049 B11904.33;20224 B11904.34;21098 B11904.59;21176 B11904.4;27508 B119\
      04.35;28686 B11904.36;31386 B11904.7;31526 B11904.8;32132 B11904.37;32336 B11904.38;3331\
      0 B11904.11;33534 B11904.12;32361 B11904.39;38514 B11904.40;39138 B11904.15;39294 B11904\
      .16;27772 B11904.63;29730 B11904.42;33326 B11904.19;33553 B11904.20;29747 B11904.43;3712\
      0 B11904.44;39152 B11904.23;39308 B11904.24;33327 B11904.64;39172 B11904.46;41132 B11904\
      .27;41163 B11904.28;33572 B11904.47;39328 B11904.48;41183 B11904.31;41486 B11904.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09774 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-13696715) 67108864, degreeTerms% "09774 1;0\
    9777 -1;18295 -1;24879 -1;27497 -1;28677 -1;27508 -1;28686 -1;31386 -1;31526 -1;20228 -1;2\
    8692 -1;29736 -1;37102 -1;32361 -1;38514 -1;39138 -1;39294 -1;20231 -1;28700 -1;32356 -1;3\
    8524 -1;29747 -1;37120 -1;39152 -1;39308 -1;21184 -1;31535 -1;33566 -1;39323 -1;33572 -1;3\
    9328 -1;41183 -1;41486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09777 B11904.57;18295 B11904.65;24879 B11904.50;27497 B11904.5;28677 B11904.6;27508 B11904.35;\
    28686 B11904.36;31386 B11904.7;31526 B11904.8;20228 B11904.66;28692 B11904.52;29736 B11904.13;\
    37102 B11904.14;32361 B11904.39;38514 B11904.40;39138 B11904.15;39294 B11904.16;20231 B11904.6\
    7;28700 B11904.54;32356 B11904.21;38524 B11904.58;29747 B11904.43;37120 B11904.44;39152 B11904\
    .23;39308 B11904.24;21184 B11904.68;31535 B11904.56;33566 B11904.29;39323 B11904.30;33572 B119\
    04.47;39328 B11904.48;41183 B11904.31;41486 B11904.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09774 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-328043) 67108864, degreeTerms% "09774 1;09776 -\
    1;19024 -1;27472 -1;27761 -1;29705 -1;32132 -1;32336 -1;33310 -1;33534 -1;20228 -1;28692 -1;29\
    736 -1;37102 -1;32361 -1;38514 -1;39138 -1;39294 -1;21093 -1;31396 -1;33319 -1;39167 -1;33327 \
    -1;39172 -1;41132 -1;41163 -1;21184 -1;31535 -1;33566 -1;39323 -1;33572 -1;39328 -1;41183 -1;4\
    1486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09776 B11904.57;19024 B11904.69;27472 B11904.51;27761 B11904.60;29705 B11904.10;32132 B11904.3\
    7;32336 B11904.38;33310 B11904.11;33534 B11904.12;20228 B11904.66;28692 B11904.52;29736 B11904\
    .13;37102 B11904.14;32361 B11904.39;38514 B11904.40;39138 B11904.15;39294 B11904.16;21093 B119\
    04.70;31396 B11904.55;33319 B11904.62;39167 B11904.26;33327 B11904.64;39172 B11904.46;41132 B1\
    1904.27;41163 B11904.28;21184 B11904.68;31535 B11904.56;33566 B11904.29;39323 B11904.30;33572 \
    B11904.47;39328 B11904.48;41183 B11904.31;41486 B11904.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09774 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-7992743) 67108864, degreeTerms% "09774 1;0\
    9775 -1;19030 -1;27484 -1;32145 -1;32351 -1;27772 -1;29730 -1;33326 -1;33553 -1;20231 -1;2\
    8700 -1;32356 -1;38524 -1;29747 -1;37120 -1;39152 -1;39308 -1;21093 -1;31396 -1;33319 -1;3\
    9167 -1;33327 -1;39172 -1;41132 -1;41163 -1;21184 -1;31535 -1;33566 -1;39323 -1;33572 -1;3\
    9328 -1;41183 -1;41486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09775 B11904.57;19030 B11904.71;27484 B11904.53;32145 B11904.61;32351 B11904.18;27772 B11904.6\
    3;29730 B11904.42;33326 B11904.19;33553 B11904.20;20231 B11904.67;28700 B11904.54;32356 B11904\
    .21;38524 B11904.58;29747 B11904.43;37120 B11904.44;39152 B11904.23;39308 B11904.24;21093 B119\
    04.70;31396 B11904.55;33319 B11904.62;39167 B11904.26;33327 B11904.64;39172 B11904.46;41132 B1\
    1904.27;41163 B11904.28;21184 B11904.68;31535 B11904.56;33566 B11904.29;39323 B11904.30;33572 \
    B11904.47;39328 B11904.48;41183 B11904.31;41486 B11904.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09781 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-515345) 33554432, degreeTerms% "09781 1;09784 \
    -1;18287 -1;20216 -1;20220 -1;21177 -1;24877 -1;28678 -2;28682 -2;31527 -2;27473 -1;29708 -1;3\
    2339 -1;33537 -1;37104 -2;38517 -1;39298 -2;27486 -1;32349 -1;29727 -1;33550 -1;38520 -1;3930\
    2 -2;31387 -1;39146 -1;39142 -1;41164 -1;41487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09784 B11904.72;18287 B11904.49;20216 B11904.2;20220 B11904.34;21177 B11904.4;24877 B11904.50;\
    28678 B11904.6;28682 B11904.36;31527 B11904.8;27473 B11904.51;29708 B11904.10;32339 B11904.38;\
    33537 B11904.12;28682 B11904.52;37104 B11904.14;38517 B11904.40;39298 B11904.16;27486 B11904.5\
    3;32349 B11904.18;29727 B11904.42;33550 B11904.20;28678 B11904.54;38520 B11904.58;37104 B11904\
    .73;39302 B11904.24;31387 B11904.74;39146 B11904.26;39142 B11904.46;41164 B11904.28;31527 B119\
    04.75;39302 B11904.30;39298 B11904.48;41487 B11904.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09781 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (517579) 16777216, degreeTerms% "09781 1;09782 -\
    1;19045 -1;20216 -1;21094 -1;21177 -1;27486 -1;28678 -1;31387 -1;31527 -1;27764 -1;29708 -1;33\
    313 -1;33537 -1;29727 -1;37104 -1;39142 -1;39298 -1;32143 -1;32349 -2;33318 -2;33550 -2;38520 \
    -1;39146 -2;39302 -2;41133 -1;41164 -2;41487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09782 B11904.72;19045 B11904.1;20216 B11904.2;21094 B11904.76;21177 B11904.4;27486 B11904\
      .5;28678 B11904.6;31387 B11904.7;31527 B11904.8;27764 B11904.60;29708 B11904.10;33313 B1\
      1904.11;33537 B11904.12;29727 B11904.13;37104 B11904.14;39142 B11904.15;39298 B11904.16;\
      32143 B11904.61;32349 B11904.18;33318 B11904.77;33550 B11904.20;32349 B11904.21;38520 B1\
      1904.58;39146 B11904.23;39302 B11904.24;33318 B11904.62;39146 B11904.26;41133 B11904.27;\
      41164 B11904.28;33550 B11904.29;39302 B11904.30;41164 B11904.78;41487 B11904.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09781 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-6484729) 67108864, degreeTerms% "09781 1;0\
    9783 -1;19022 -1;20220 -1;21094 -1;21177 -1;27473 -1;28682 -1;31387 -1;31527 -1;32135 -1;3\
    2339 -2;33313 -2;33537 -2;38517 -1;39142 -2;39298 -2;27764 -1;29727 -1;33318 -1;33550 -1;2\
    9708 -1;37104 -1;39146 -1;39302 -1;41133 -1;41164 -2;41487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09783 B11904.72;19022 B11904.33;20220 B11904.34;21094 B11904.76;21177 B11904.4;27473 B119\
      04.35;28682 B11904.36;31387 B11904.7;31527 B11904.8;32135 B11904.37;32339 B11904.38;3331\
      3 B11904.11;33537 B11904.12;32339 B11904.39;38517 B11904.40;39142 B11904.15;39298 B11904\
      .16;27764 B11904.41;29727 B11904.42;33318 B11904.77;33550 B11904.20;29708 B11904.43;3710\
      4 B11904.73;39146 B11904.23;39302 B11904.24;33313 B11904.45;39142 B11904.46;41133 B11904\
      .27;41164 B11904.28;33537 B11904.47;39298 B11904.48;41164 B11904.78;41487 B11904.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09781 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-515345) 33554432, degreeTerms% "09781 1;09784 \
    -1;18287 -1;24877 -1;27486 -1;28678 -2;27473 -1;28682 -2;31387 -1;31527 -2;20220 -1;29727 -1;3\
    7104 -2;32339 -1;38517 -1;39142 -1;39298 -2;20216 -1;32349 -1;38520 -1;29708 -1;39146 -1;3930\
    2 -2;21177 -1;33550 -1;33537 -1;41164 -1;41487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09784 B11904.72;18287 B11904.49;20216 B11904.2;20220 B11904.34;21177 B11904.4;24877 B11904.50;\
    28678 B11904.6;28682 B11904.36;31527 B11904.8;27473 B11904.51;29708 B11904.10;32339 B11904.38;\
    33537 B11904.12;28682 B11904.52;37104 B11904.14;38517 B11904.40;39298 B11904.16;27486 B11904.5\
    3;32349 B11904.18;29727 B11904.42;33550 B11904.20;28678 B11904.54;38520 B11904.58;37104 B11904\
    .73;39302 B11904.24;31387 B11904.74;39146 B11904.26;39142 B11904.46;41164 B11904.28;31527 B119\
    04.75;39302 B11904.30;39298 B11904.48;41487 B11904.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09781 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-6484729) 67108864, degreeTerms% "09781 1;0\
    9783 -1;19022 -1;27473 -1;27764 -1;29708 -1;32135 -1;32339 -2;33313 -2;33537 -2;20220 -1;2\
    8682 -1;29727 -1;37104 -1;38517 -1;39142 -2;39298 -2;21094 -1;31387 -1;33318 -1;39146 -1;4\
    1133 -1;41164 -2;21177 -1;31527 -1;33550 -1;39302 -1;41487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09783 B11904.72;19022 B11904.33;20220 B11904.34;21094 B11904.76;21177 B11904.4;27473 B119\
      04.35;28682 B11904.36;31387 B11904.7;31527 B11904.8;32135 B11904.37;32339 B11904.38;3331\
      3 B11904.11;33537 B11904.12;32339 B11904.39;38517 B11904.40;39142 B11904.15;39298 B11904\
      .16;27764 B11904.41;29727 B11904.42;33318 B11904.77;33550 B11904.20;29708 B11904.43;3710\
      4 B11904.73;39146 B11904.23;39302 B11904.24;33313 B11904.45;39142 B11904.46;41133 B11904\
      .27;41164 B11904.28;33537 B11904.47;39298 B11904.48;41164 B11904.78;41487 B11904.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11920


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09781 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (517579) 16777216, degreeTerms% "09781 1;0978\
    2 -1;19045 -1;27486 -1;32143 -1;32349 -2;27764 -1;29727 -1;33318 -2;33550 -2;20216 -1;2867\
    8 -1;38520 -1;29708 -1;37104 -1;39146 -2;39302 -2;21094 -1;31387 -1;33313 -1;39142 -1;4113\
    3 -1;41164 -2;21177 -1;31527 -1;33537 -1;39298 -1;41487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09782 B11904.72;19045 B11904.1;20216 B11904.2;21094 B11904.76;21177 B11904.4;27486 B11904\
      .5;28678 B11904.6;31387 B11904.7;31527 B11904.8;27764 B11904.60;29708 B11904.10;33313 B1\
      1904.11;33537 B11904.12;29727 B11904.13;37104 B11904.14;39142 B11904.15;39298 B11904.16;\
      32143 B11904.61;32349 B11904.18;33318 B11904.77;33550 B11904.20;32349 B11904.21;38520 B1\
      1904.58;39146 B11904.23;39302 B11904.24;33318 B11904.62;39146 B11904.26;41133 B11904.27;\
      41164 B11904.28;33550 B11904.29;39302 B11904.30;41164 B11904.78;41487 B11904.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09785 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2387525) 33554432, degreeTerms% "09785 1;09\
    791 -1;18288 -1;20217 -1;20221 -1;21178 -1;24880 -1;28679 -1;28684 -1;31528 -1;27469 -1;29\
    706 -1;32337 -1;33536 -1;28690 -1;37106 -1;38518 -1;39299 -1;27487 -1;32350 -1;29729 -1;33\
    551 -1;28704 -1;38521 -1;37117 -1;39303 -1;31393 -1;39162 -1;39187 -1;41165 -1;31532 -1;39\
    318 -1;39343 -1;41488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09791 B11904.57;18288 B11904.49;20217 B11904.2;20221 B11904.34;21178 B11904.4;24880 B11904.50;\
    28679 B11904.6;28684 B11904.36;31528 B11904.8;27469 B11904.51;29706 B11904.10;32337 B11904.38;\
    33536 B11904.12;28690 B11904.52;37106 B11904.14;38518 B11904.40;39299 B11904.16;27487 B11904.5\
    3;32350 B11904.18;29729 B11904.42;33551 B11904.20;28704 B11904.54;38521 B11904.58;37117 B11904\
    .44;39303 B11904.24;31393 B11904.55;39162 B11904.26;39187 B11904.46;41165 B11904.28;31532 B119\
    04.56;39318 B11904.30;39343 B11904.48;41488 B11904.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09785 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-252917) 8388608, degreeTerms% "09785 1;0979\
    0 -1;19046 -1;20217 -1;21099 -1;21178 -1;27505 -1;28679 -1;31389 -1;31528 -1;27758 -1;2970\
    6 -1;33312 -1;33536 -1;29735 -1;37106 -1;39143 -1;39299 -1;32144 -1;32350 -1;33324 -1;3355\
    1 -1;32355 -1;38521 -1;39147 -1;39303 -1;33316 -1;39162 -1;41134 -1;41165 -1;33564 -1;3931\
    8 -1;41181 -1;41488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09790 B11904.57;19046 B11904.1;20217 B11904.2;21099 B11904.59;21178 B11904.4;27505 B11904\
      .5;28679 B11904.6;31389 B11904.7;31528 B11904.8;27758 B11904.60;29706 B11904.10;33312 B1\
      1904.11;33536 B11904.12;29735 B11904.13;37106 B11904.14;39143 B11904.15;39299 B11904.16;\
      32144 B11904.61;32350 B11904.18;33324 B11904.19;33551 B11904.20;32355 B11904.21;38521 B1\
      1904.58;39147 B11904.23;39303 B11904.24;33316 B11904.62;39162 B11904.26;41134 B11904.27;\
      41165 B11904.28;33564 B11904.29;39318 B11904.30;41181 B11904.31;41488 B11904.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09785 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3818183) 33554432, degreeTerms% "09785 1;09\
    789 -1;19029 -1;20221 -1;21099 -1;21178 -1;27499 -1;28684 -1;31389 -1;31528 -1;32133 -1;32\
    337 -1;33312 -1;33536 -1;32365 -1;38518 -1;39143 -1;39299 -1;27771 -1;29729 -1;33324 -1;33\
    551 -1;29750 -1;37117 -1;39147 -1;39303 -1;33331 -1;39187 -1;41134 -1;41165 -1;33579 -1;39\
    343 -1;41181 -1;41488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09789 B11904.57;19029 B11904.33;20221 B11904.34;21099 B11904.59;21178 B11904.4;27499 B119\
      04.35;28684 B11904.36;31389 B11904.7;31528 B11904.8;32133 B11904.37;32337 B11904.38;3331\
      2 B11904.11;33536 B11904.12;32365 B11904.39;38518 B11904.40;39143 B11904.15;39299 B11904\
      .16;27771 B11904.41;29729 B11904.42;33324 B11904.19;33551 B11904.20;29750 B11904.43;3711\
      7 B11904.44;39147 B11904.23;39303 B11904.24;33331 B11904.64;39187 B11904.46;41134 B11904\
      .27;41165 B11904.28;33579 B11904.47;39343 B11904.48;41181 B11904.31;41488 B11904.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09785 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-888653) 4194304, degreeTerms% "09785 1;0978\
    8 -1;18293 -1;24880 -1;27505 -1;28679 -1;27499 -1;28684 -1;31389 -1;31528 -1;20226 -1;2869\
    0 -1;29735 -1;37106 -1;32365 -1;38518 -1;39143 -1;39299 -1;20234 -1;28704 -1;32355 -1;3852\
    1 -1;29750 -1;37117 -1;39147 -1;39303 -1;21181 -1;31532 -1;33564 -1;39318 -1;33579 -1;3934\
    3 -1;41181 -1;41488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09788 B11904.57;18293 B11904.65;24880 B11904.50;27505 B11904.5;28679 B11904.6;27499 B11904.35;\
    28684 B11904.36;31389 B11904.7;31528 B11904.8;20226 B11904.66;28690 B11904.52;29735 B11904.13;\
    37106 B11904.14;32365 B11904.39;38518 B11904.40;39143 B11904.15;39299 B11904.16;20234 B11904.6\
    7;28704 B11904.54;32355 B11904.21;38521 B11904.58;29750 B11904.43;37117 B11904.44;39147 B11904\
    .23;39303 B11904.24;21181 B11904.68;31532 B11904.56;33564 B11904.29;39318 B11904.30;33579 B119\
    04.47;39343 B11904.48;41181 B11904.31;41488 B11904.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09785 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1637689) 16777216, degreeTerms% "09785 1;09\
    787 -1;19018 -1;27469 -1;27758 -1;29706 -1;32133 -1;32337 -1;33312 -1;33536 -1;20226 -1;28\
    690 -1;29735 -1;37106 -1;32365 -1;38518 -1;39143 -1;39299 -1;21091 -1;31393 -1;33316 -1;39\
    162 -1;33331 -1;39187 -1;41134 -1;41165 -1;21181 -1;31532 -1;33564 -1;39318 -1;33579 -1;39\
    343 -1;41181 -1;41488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09787 B11904.57;19018 B11904.69;27469 B11904.51;27758 B11904.60;29706 B11904.10;32133 B11904.3\
    7;32337 B11904.38;33312 B11904.11;33536 B11904.12;20226 B11904.66;28690 B11904.52;29735 B11904\
    .13;37106 B11904.14;32365 B11904.39;38518 B11904.40;39143 B11904.15;39299 B11904.16;21091 B119\
    04.70;31393 B11904.55;33316 B11904.62;39162 B11904.26;33331 B11904.64;39187 B11904.46;41134 B1\
    1904.27;41165 B11904.28;21181 B11904.68;31532 B11904.56;33564 B11904.29;39318 B11904.30;33579 \
    B11904.47;39343 B11904.48;41181 B11904.31;41488 B11904.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09785 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (2530675) 33554432, degreeTerms% "09785 1;09786 -\
    1;19051 -1;27487 -1;32144 -1;32350 -1;27771 -1;29729 -1;33324 -1;33551 -1;20234 -1;28704 -1;32\
    355 -1;38521 -1;29750 -1;37117 -1;39147 -1;39303 -1;21091 -1;31393 -1;33316 -1;39162 -1;33331 \
    -1;39187 -1;41134 -1;41165 -1;21181 -1;31532 -1;33564 -1;39318 -1;33579 -1;39343 -1;41181 -1;4\
    1488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09786 B11904.57;19051 B11904.71;27487 B11904.53;32144 B11904.61;32350 B11904.18;27771 B11904.4\
    1;29729 B11904.42;33324 B11904.19;33551 B11904.20;20234 B11904.67;28704 B11904.54;32355 B11904\
    .21;38521 B11904.58;29750 B11904.43;37117 B11904.44;39147 B11904.23;39303 B11904.24;21091 B119\
    04.70;31393 B11904.55;33316 B11904.62;39162 B11904.26;33331 B11904.64;39187 B11904.46;41134 B1\
    1904.27;41165 B11904.28;21181 B11904.68;31532 B11904.56;33564 B11904.29;39318 B11904.30;33579 \
    B11904.47;39343 B11904.48;41181 B11904.31;41488 B11904.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09792 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1892659) 67108864, degreeTerms% "09792 1;09795 -\
    1;18296 -1;20229 -1;20235 -1;21185 -1;24884 -1;28699 -2;28706 -2;31537 -2;27507 -1;29744 -1;32\
    359 -1;33569 -1;37125 -2;38525 -1;39324 -2;27495 -1;32363 -1;29748 -1;33578 -1;38531 -1;39344 \
    -2;31403 -1;39188 -1;39168 -1;41184 -1;41489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09795 B11904.72;18296 B11904.49;20229 B11904.2;20235 B11904.34;21185 B11904.4;24884 B11904.50;\
    28699 B11904.6;28706 B11904.36;31537 B11904.8;27507 B11904.51;29744 B11904.10;32359 B11904.38;\
    33569 B11904.12;28706 B11904.52;37125 B11904.14;38525 B11904.40;39324 B11904.16;27495 B11904.5\
    3;32363 B11904.18;29748 B11904.42;33578 B11904.20;28699 B11904.54;38531 B11904.58;37125 B11904\
    .73;39344 B11904.24;31403 B11904.74;39188 B11904.26;39168 B11904.46;41184 B11904.28;31537 B119\
    04.75;39344 B11904.30;39324 B11904.48;41489 B11904.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09792 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-8899273) 67108864, degreeTerms% "09792 1;09793 \
    -1;19025 -1;20229 -1;21095 -1;21185 -1;27495 -1;28699 -1;31403 -1;31537 -1;27766 -1;29744 -1;3\
    3323 -1;33569 -1;29748 -1;37125 -1;39168 -1;39324 -1;32151 -1;32363 -2;33329 -2;33578 -2;3853\
    1 -1;39188 -2;39344 -2;41141 -1;41184 -2;41489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09793 B11904.72;19025 B11904.1;20229 B11904.2;21095 B11904.79;21185 B11904.4;27495 B11904.5;28\
    699 B11904.6;31403 B11904.7;31537 B11904.8;27766 B11904.9;29744 B11904.10;33323 B11904.80;3356\
    9 B11904.12;29748 B11904.13;37125 B11904.14;39168 B11904.15;39324 B11904.16;32151 B11904.61;32\
    363 B11904.18;33329 B11904.77;33578 B11904.20;32363 B11904.21;38531 B11904.58;39188 B11904.23;\
    39344 B11904.24;33329 B11904.62;39188 B11904.26;41141 B11904.27;41184 B11904.28;33578 B11904.2\
    9;39344 B11904.30;41184 B11904.78;41489 B11904.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09792 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (376875) 67108864, degreeTerms% "09792 1;0979\
    4 -1;19052 -1;20235 -1;21095 -1;21185 -1;27507 -1;28706 -1;31403 -1;31537 -1;32148 -1;3235\
    9 -2;33323 -2;33569 -2;38525 -1;39168 -2;39324 -2;27766 -1;29748 -1;33329 -1;33578 -1;2974\
    4 -1;37125 -1;39188 -1;39344 -1;41141 -1;41184 -2;41489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09794 B11904.72;19052 B11904.33;20235 B11904.34;21095 B11904.79;21185 B11904.4;27507 B119\
      04.35;28706 B11904.36;31403 B11904.7;31537 B11904.8;32148 B11904.37;32359 B11904.38;3332\
      3 B11904.80;33569 B11904.12;32359 B11904.39;38525 B11904.40;39168 B11904.15;39324 B11904\
      .16;27766 B11904.63;29748 B11904.42;33329 B11904.77;33578 B11904.20;29744 B11904.43;3712\
      5 B11904.73;39188 B11904.23;39344 B11904.24;33323 B11904.64;39168 B11904.46;41141 B11904\
      .27;41184 B11904.28;33569 B11904.47;39324 B11904.48;41184 B11904.78;41489 B11904.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09792 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1892659) 67108864, degreeTerms% "09792 1;09795 \
    -1;18296 -1;24884 -1;27495 -1;28699 -2;27507 -1;28706 -2;31403 -1;31537 -2;20235 -1;29748 -1;3\
    7125 -2;32359 -1;38525 -1;39168 -1;39324 -2;20229 -1;32363 -1;38531 -1;29744 -1;39188 -1;3934\
    4 -2;21185 -1;33578 -1;33569 -1;41184 -1;41489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09795 B11904.72;18296 B11904.49;20229 B11904.2;20235 B11904.34;21185 B11904.4;24884 B11904.50;\
    28699 B11904.6;28706 B11904.36;31537 B11904.8;27507 B11904.51;29744 B11904.10;32359 B11904.38;\
    33569 B11904.12;28706 B11904.52;37125 B11904.14;38525 B11904.40;39324 B11904.16;27495 B11904.5\
    3;32363 B11904.18;29748 B11904.42;33578 B11904.20;28699 B11904.54;38531 B11904.58;37125 B11904\
    .73;39344 B11904.24;31403 B11904.74;39188 B11904.26;39168 B11904.46;41184 B11904.28;31537 B119\
    04.75;39344 B11904.30;39324 B11904.48;41489 B11904.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09792 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (376875) 67108864, degreeTerms% "09792 1;09794 -\
    1;19052 -1;27507 -1;27766 -1;29744 -1;32148 -1;32359 -2;33323 -2;33569 -2;20235 -1;28706 -1;29\
    748 -1;37125 -1;38525 -1;39168 -2;39324 -2;21095 -1;31403 -1;33329 -1;39188 -1;41141 -1;41184 \
    -2;21185 -1;31537 -1;33578 -1;39344 -1;41489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09794 B11904.72;19052 B11904.33;20235 B11904.34;21095 B11904.79;21185 B11904.4;27507 B119\
      04.35;28706 B11904.36;31403 B11904.7;31537 B11904.8;32148 B11904.37;32359 B11904.38;3332\
      3 B11904.80;33569 B11904.12;32359 B11904.39;38525 B11904.40;39168 B11904.15;39324 B11904\
      .16;27766 B11904.63;29748 B11904.42;33329 B11904.77;33578 B11904.20;29744 B11904.43;3712\
      5 B11904.73;39188 B11904.23;39344 B11904.24;33323 B11904.64;39168 B11904.46;41141 B11904\
      .27;41184 B11904.28;33569 B11904.47;39324 B11904.48;41184 B11904.78;41489 B11904.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09792 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-8899273) 67108864, degreeTerms% "09792 1;0\
    9793 -1;19025 -1;27495 -1;32151 -1;32363 -2;27766 -1;29748 -1;33329 -2;33578 -2;20229 -1;2\
    8699 -1;38531 -1;29744 -1;37125 -1;39188 -2;39344 -2;21095 -1;31403 -1;33323 -1;39168 -1;4\
    1141 -1;41184 -2;21185 -1;31537 -1;33569 -1;39324 -1;41489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09793 B11904.72;19025 B11904.1;20229 B11904.2;21095 B11904.79;21185 B11904.4;27495 B11904.5;28\
    699 B11904.6;31403 B11904.7;31537 B11904.8;27766 B11904.9;29744 B11904.10;33323 B11904.80;3356\
    9 B11904.12;29748 B11904.13;37125 B11904.14;39168 B11904.15;39324 B11904.16;32151 B11904.61;32\
    363 B11904.18;33329 B11904.77;33578 B11904.20;32363 B11904.21;38531 B11904.58;39188 B11904.23;\
    39344 B11904.24;33329 B11904.62;39188 B11904.26;41141 B11904.27;41184 B11904.28;33578 B11904.2\
    9;39344 B11904.30;41184 B11904.78;41489 B11904.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09796 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-17219311) 67108864, degreeTerms% "09796 1;\
    09798 -1;18297 -1;20232 -2;21186 -1;24885 -1;28701 -4;31538 -2;27498 -2;29745 -2;32360 -2;\
    33571 -2;37126 -2;38527 -2;39329 -4;31404 -1;39173 -2;41185 -1;41490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09798 B11904.0;18297 B11904.49;20232 B11904.2;20232 B11904.34;21186 B11904.4;24885 B11904\
      .50;28701 B11904.6;28701 B11904.36;31538 B11904.8;27498 B11904.51;29745 B11904.10;32360 \
      B11904.38;33571 B11904.12;28701 B11904.52;37126 B11904.14;38527 B11904.40;39329 B11904.1\
      6;27498 B11904.53;32360 B11904.18;29745 B11904.42;33571 B11904.20;28701 B11904.54;38527 \
      B11904.58;37126 B11904.44;39329 B11904.24;31404 B11904.55;39173 B11904.26;39173 B11904.4\
      6;41185 B11904.28;31538 B11904.56;39329 B11904.30;39329 B11904.48;41490 B11904.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09796 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1493179) 67108864, degreeTerms% "09796 1;0\
    9797 -1;19031 -1;20232 -1;21097 -1;21186 -1;27498 -1;28701 -1;31404 -1;31538 -1;27768 -1;2\
    9745 -2;33325 -3;33571 -3;37126 -1;39173 -3;39329 -3;32149 -1;32360 -2;38527 -1;41142 -1;4\
    1185 -2;41490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09797 B11904.72;19031 B11904.1;20232 B11904.2;21097 B11904.81;21186 B11904.4;27498 B11904.5;28\
    701 B11904.6;31404 B11904.7;31538 B11904.8;27768 B11904.9;29745 B11904.10;33325 B11904.80;3357\
    1 B11904.12;29745 B11904.13;37126 B11904.14;39173 B11904.15;39329 B11904.16;32149 B11904.61;32\
    360 B11904.18;33325 B11904.77;33571 B11904.20;32360 B11904.21;38527 B11904.58;39173 B11904.23;\
    39329 B11904.24;33325 B11904.62;39173 B11904.26;41142 B11904.27;41185 B11904.28;33571 B11904.2\
    9;39329 B11904.30;41185 B11904.31;41490 B11904.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09796 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1493179) 67108864, degreeTerms% "09796 1;0\
    9797 -1;19031 -1;20232 -1;21097 -1;21186 -1;27498 -1;28701 -1;31404 -1;31538 -1;32149 -1;3\
    2360 -2;33325 -3;33571 -3;38527 -1;39173 -3;39329 -3;27768 -1;29745 -2;37126 -1;41142 -1;4\
    1185 -2;41490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09797 B11904.72;19031 B11904.1;20232 B11904.2;21097 B11904.81;21186 B11904.4;27498 B11904.5;28\
    701 B11904.6;31404 B11904.7;31538 B11904.8;27768 B11904.9;29745 B11904.10;33325 B11904.80;3357\
    1 B11904.12;29745 B11904.13;37126 B11904.14;39173 B11904.15;39329 B11904.16;32149 B11904.61;32\
    360 B11904.18;33325 B11904.77;33571 B11904.20;32360 B11904.21;38527 B11904.58;39173 B11904.23;\
    39329 B11904.24;33325 B11904.62;39173 B11904.26;41142 B11904.27;41185 B11904.28;33571 B11904.2\
    9;39329 B11904.30;41185 B11904.31;41490 B11904.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11936


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09796 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-17219311) 67108864, degreeTerms% "09796 1;0\
    9798 -1;18297 -1;24885 -1;27498 -2;28701 -4;31404 -1;31538 -2;20232 -2;29745 -2;37126 -2;3\
    2360 -2;38527 -2;39173 -2;39329 -4;21186 -1;33571 -2;41185 -1;41490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09798 B11904.0;18297 B11904.49;20232 B11904.2;20232 B11904.34;21186 B11904.4;24885 B11904\
      .50;28701 B11904.6;28701 B11904.36;31538 B11904.8;27498 B11904.51;29745 B11904.10;32360 \
      B11904.38;33571 B11904.12;28701 B11904.52;37126 B11904.14;38527 B11904.40;39329 B11904.1\
      6;27498 B11904.53;32360 B11904.18;29745 B11904.42;33571 B11904.20;28701 B11904.54;38527 \
      B11904.58;37126 B11904.44;39329 B11904.24;31404 B11904.55;39173 B11904.26;39173 B11904.4\
      6;41185 B11904.28;31538 B11904.56;39329 B11904.30;39329 B11904.48;41490 B11904.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09796 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1493179) 67108864, degreeTerms% "09796 1;09797 \
    -1;19031 -1;27498 -1;27768 -1;29745 -2;32149 -1;32360 -2;33325 -3;33571 -3;20232 -1;28701 -1;3\
    7126 -1;38527 -1;39173 -3;39329 -3;21097 -1;31404 -1;41142 -1;41185 -2;21186 -1;31538 -1;4149\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09797 B11904.72;19031 B11904.1;20232 B11904.2;21097 B11904.81;21186 B11904.4;27498 B11904.5;28\
    701 B11904.6;31404 B11904.7;31538 B11904.8;27768 B11904.9;29745 B11904.10;33325 B11904.80;3357\
    1 B11904.12;29745 B11904.13;37126 B11904.14;39173 B11904.15;39329 B11904.16;32149 B11904.61;32\
    360 B11904.18;33325 B11904.77;33571 B11904.20;32360 B11904.21;38527 B11904.58;39173 B11904.23;\
    39329 B11904.24;33325 B11904.62;39173 B11904.26;41142 B11904.27;41185 B11904.28;33571 B11904.2\
    9;39329 B11904.30;41185 B11904.31;41490 B11904.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09796 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1493179) 67108864, degreeTerms% "09796 1;09797 \
    -1;19031 -1;27498 -1;32149 -1;32360 -2;27768 -1;29745 -2;33325 -3;33571 -3;20232 -1;28701 -1;3\
    8527 -1;37126 -1;39173 -3;39329 -3;21097 -1;31404 -1;41142 -1;41185 -2;21186 -1;31538 -1;4149\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09797 B11904.72;19031 B11904.1;20232 B11904.2;21097 B11904.81;21186 B11904.4;27498 B11904.5;28\
    701 B11904.6;31404 B11904.7;31538 B11904.8;27768 B11904.9;29745 B11904.10;33325 B11904.80;3357\
    1 B11904.12;29745 B11904.13;37126 B11904.14;39173 B11904.15;39329 B11904.16;32149 B11904.61;32\
    360 B11904.18;33325 B11904.77;33571 B11904.20;32360 B11904.21;38527 B11904.58;39173 B11904.23;\
    39329 B11904.24;33325 B11904.62;39173 B11904.26;41142 B11904.27;41185 B11904.28;33571 B11904.2\
    9;39329 B11904.30;41185 B11904.31;41490 B11904.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09799 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1021569) 67108864, degreeTerms% "09799 1;09\
    805 -1;18298 -1;20236 -1;20275 -1;21187 -1;24941 -1;28709 -1;28775 -1;31541 -1;27565 -1;29\
    754 -1;32370 -1;33584 -1;32764 -1;37127 -1;38532 -1;39345 -1;27654 -1;32418 -1;29820 -1;33\
    662 -1;34982 -1;38610 -1;37406 -1;39618 -1;38826 -1;40911 -1;41004 -1;41277 -1;39339 -1;41\
    500 -1;41595 -1;41797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09805 B11904.82;18298 B11904.83;20236 B11904.84;20275 B11904.85;21187 B11904.86;24941 B11904.8\
    7;28709 B11904.88;28775 B11904.89;31541 B11904.90;27565 B11904.91;29754 B11904.92;32370 B11904\
    .93;33584 B11904.94;32764 B11904.95;37127 B11904.96;38532 B11904.97;39345 B11904.98;27654 B119\
    04.99;32418 B11904.100;29820 B11904.101;33662 B11904.102;34982 B11904.103;38610 B11904.104;374\
    06 B11904.105;39618 B11904.106;38826 B11904.107;40911 B11904.108;41004 B11904.109;41277 B11904\
    .110;39339 B11904.111;41500 B11904.112;41595 B11904.113;41797 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09799 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-492129) 33554432, degreeTerms% "09799 1;09804 -\
    1;19053 -1;20236 -1;21100 -1;21187 -1;27726 -1;28709 -1;31407 -1;31541 -1;27813 -1;29754 -1;33\
    336 -1;33584 -1;33217 -1;37127 -1;39189 -1;39345 -1;32210 -1;32418 -1;33374 -1;33662 -1;38494 \
    -1;38610 -1;39436 -1;39618 -1;39179 -1;40911 -1;41186 -1;41277 -1;40405 -1;41500 -1;41692 -1;4\
    1797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09804 B11904.82;19053 B11904.115;20236 B11904.84;21100 B11904.116;21187 B11904.86;27726 B11904\
    .117;28709 B11904.88;31407 B11904.118;31541 B11904.90;27813 B11904.119;29754 B11904.92;33336 B\
    11904.120;33584 B11904.94;33217 B11904.121;37127 B11904.96;39189 B11904.122;39345 B11904.98;32\
    210 B11904.123;32418 B11904.100;33374 B11904.124;33662 B11904.102;38494 B11904.125;38610 B1190\
    4.104;39436 B11904.126;39618 B11904.106;39179 B11904.127;40911 B11904.108;41186 B11904.128;412\
    77 B11904.110;40405 B11904.129;41500 B11904.112;41692 B11904.130;41797 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09799 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-527199) 33554432, degreeTerms% "09799 1;09803 -\
    1;19529 -1;20275 -1;21100 -1;21187 -1;28312 -1;28775 -1;31407 -1;31541 -1;32155 -1;32370 -1;33\
    336 -1;33584 -1;38446 -1;38532 -1;39189 -1;39345 -1;29116 -1;29820 -1;33374 -1;33662 -1;37271 \
    -1;37406 -1;39436 -1;39618 -1;40954 -1;41004 -1;41186 -1;41277 -1;41546 -1;41595 -1;41692 -1;4\
    1797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09803 B11904.82;19529 B11904.131;20275 B11904.85;21100 B11904.116;21187 B11904.86;28312 B11904\
    .132;28775 B11904.89;31407 B11904.118;31541 B11904.90;32155 B11904.133;32370 B11904.93;33336 B\
    11904.120;33584 B11904.94;38446 B11904.134;38532 B11904.97;39189 B11904.122;39345 B11904.98;29\
    116 B11904.135;29820 B11904.101;33374 B11904.124;33662 B11904.102;37271 B11904.136;37406 B1190\
    4.105;39436 B11904.126;39618 B11904.106;40954 B11904.137;41004 B11904.109;41186 B11904.128;412\
    77 B11904.110;41546 B11904.138;41595 B11904.113;41692 B11904.130;41797 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09799 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-903915) 33554432, degreeTerms% "09799 1;09802 -\
    1;22265 -1;24941 -1;27726 -1;28709 -1;28312 -1;28775 -1;31407 -1;31541 -1;23722 -1;32764 -1;33\
    217 -1;37127 -1;38446 -1;38532 -1;39189 -1;39345 -1;28708 -1;34982 -1;38494 -1;38610 -1;37271 \
    -1;37406 -1;39436 -1;39618 -1;33583 -1;39339 -1;40405 -1;41500 -1;41546 -1;41595 -1;41692 -1;4\
    1797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09802 B11904.82;22265 B11904.139;24941 B11904.87;27726 B11904.117;28709 B11904.88;28312 B11904\
    .132;28775 B11904.89;31407 B11904.118;31541 B11904.90;23722 B11904.140;32764 B11904.95;33217 B\
    11904.121;37127 B11904.96;38446 B11904.134;38532 B11904.97;39189 B11904.122;39345 B11904.98;28\
    708 B11904.141;34982 B11904.103;38494 B11904.125;38610 B11904.104;37271 B11904.136;37406 B1190\
    4.105;39436 B11904.126;39618 B11904.106;33583 B11904.142;39339 B11904.111;40405 B11904.129;415\
    00 B11904.112;41546 B11904.138;41595 B11904.113;41692 B11904.130;41797 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09799 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-600671) 67108864, degreeTerms% "09799 1;09801 -\
    1;22748 -1;27565 -1;27813 -1;29754 -1;32155 -1;32370 -1;33336 -1;33584 -1;23722 -1;32764 -1;33\
    217 -1;37127 -1;38446 -1;38532 -1;39189 -1;39345 -1;31406 -1;38826 -1;39179 -1;40911 -1;40954 \
    -1;41004 -1;41186 -1;41277 -1;33583 -1;39339 -1;40405 -1;41500 -1;41546 -1;41595 -1;41692 -1;4\
    1797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09801 B11904.82;22748 B11904.143;27565 B11904.91;27813 B11904.119;29754 B11904.92;32155 B11904\
    .133;32370 B11904.93;33336 B11904.120;33584 B11904.94;23722 B11904.140;32764 B11904.95;33217 B\
    11904.121;37127 B11904.96;38446 B11904.134;38532 B11904.97;39189 B11904.122;39345 B11904.98;31\
    406 B11904.144;38826 B11904.107;39179 B11904.127;40911 B11904.108;40954 B11904.137;41004 B1190\
    4.109;41186 B11904.128;41277 B11904.110;33583 B11904.142;39339 B11904.111;40405 B11904.129;415\
    00 B11904.112;41546 B11904.138;41595 B11904.113;41692 B11904.130;41797 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09799 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-319645) 16777216, degreeTerms% "09799 1;09800 -\
    1;26017 -1;27654 -1;32210 -1;32418 -1;29116 -1;29820 -1;33374 -1;33662 -1;28708 -1;34982 -1;38\
    494 -1;38610 -1;37271 -1;37406 -1;39436 -1;39618 -1;31406 -1;38826 -1;39179 -1;40911 -1;40954 \
    -1;41004 -1;41186 -1;41277 -1;33583 -1;39339 -1;40405 -1;41500 -1;41546 -1;41595 -1;41692 -1;4\
    1797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09800 B11904.82;26017 B11904.145;27654 B11904.99;32210 B11904.123;32418 B11904.100;29116 B1190\
    4.135;29820 B11904.101;33374 B11904.124;33662 B11904.102;28708 B11904.141;34982 B11904.103;384\
    94 B11904.125;38610 B11904.104;37271 B11904.136;37406 B11904.105;39436 B11904.126;39618 B11904\
    .106;31406 B11904.144;38826 B11904.107;39179 B11904.127;40911 B11904.108;40954 B11904.137;4100\
    4 B11904.109;41186 B11904.128;41277 B11904.110;33583 B11904.142;39339 B11904.111;40405 B11904.\
    129;41500 B11904.112;41546 B11904.138;41595 B11904.113;41692 B11904.130;41797 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09806 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-67493) 33554432, degreeTerms% "09806 1;0981\
    2 -1;18299 -1;20237 -1;20276 -1;21188 -1;24932 -1;28710 -1;28776 -1;31542 -1;27566 -1;2975\
    6 -1;32372 -1;33587 -1;32715 -1;37128 -1;38534 -1;39347 -1;27646 -1;32420 -1;29823 -1;3366\
    5 -1;34964 -1;38612 -1;37397 -1;39619 -1;38804 -1;40914 -1;41005 -1;41278 -1;39276 -1;4150\
    1 -1;41596 -1;41798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09812 B11904.82;18299 B11904.83;20237 B11904.84;20276 B11904.85;21188 B11904.86;24932 B11904.8\
    7;28710 B11904.88;28776 B11904.89;31542 B11904.90;27566 B11904.91;29756 B11904.92;32372 B11904\
    .93;33587 B11904.94;32715 B11904.95;37128 B11904.96;38534 B11904.97;39347 B11904.98;27646 B119\
    04.99;32420 B11904.100;29823 B11904.101;33665 B11904.102;34964 B11904.103;38612 B11904.104;373\
    97 B11904.146;39619 B11904.106;38804 B11904.147;40914 B11904.108;41005 B11904.109;41278 B11904\
    .110;39276 B11904.111;41501 B11904.112;41596 B11904.113;41798 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09806 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (3199) 16777216, degreeTerms% "09806 1;0981\
    1 -1;19057 -1;20237 -1;21101 -1;21188 -1;27730 -1;28710 -1;31408 -1;31542 -1;27820 -1;2975\
    6 -1;33338 -1;33587 -1;33178 -1;37128 -1;39190 -1;39347 -1;32212 -1;32420 -1;33376 -1;3366\
    5 -1;38495 -1;38612 -1;39437 -1;39619 -1;39164 -1;40914 -1;41187 -1;41278 -1;40380 -1;4150\
    1 -1;41693 -1;41798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09811 B11904.82;19057 B11904.115;20237 B11904.84;21101 B11904.116;21188 B11904.86;27730 B11904\
    .117;28710 B11904.88;31408 B11904.118;31542 B11904.90;27820 B11904.119;29756 B11904.92;33338 B\
    11904.120;33587 B11904.94;33178 B11904.121;37128 B11904.96;39190 B11904.122;39347 B11904.98;32\
    212 B11904.123;32420 B11904.100;33376 B11904.124;33665 B11904.102;38495 B11904.125;38612 B1190\
    4.104;39437 B11904.126;39619 B11904.106;39164 B11904.127;40914 B11904.108;41187 B11904.128;412\
    78 B11904.110;40380 B11904.129;41501 B11904.112;41693 B11904.130;41798 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09806 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-185989) 4194304, degreeTerms% "09806 1;09810 -\
    1;19530 -1;20276 -1;21101 -1;21188 -1;28313 -1;28776 -1;31408 -1;31542 -1;32157 -1;32372 -1;33\
    338 -1;33587 -1;38447 -1;38534 -1;39190 -1;39347 -1;29117 -1;29823 -1;33376 -1;33665 -1;37252 \
    -1;37397 -1;39437 -1;39619 -1;40955 -1;41005 -1;41187 -1;41278 -1;41547 -1;41596 -1;41693 -1;4\
    1798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09810 B11904.82;19530 B11904.131;20276 B11904.85;21101 B11904.116;21188 B11904.86;28313 B11904\
    .132;28776 B11904.89;31408 B11904.118;31542 B11904.90;32157 B11904.133;32372 B11904.93;33338 B\
    11904.120;33587 B11904.94;38447 B11904.134;38534 B11904.97;39190 B11904.122;39347 B11904.98;29\
    117 B11904.135;29823 B11904.101;33376 B11904.124;33665 B11904.102;37252 B11904.136;37397 B1190\
    4.146;39437 B11904.126;39619 B11904.106;40955 B11904.148;41005 B11904.109;41187 B11904.128;412\
    78 B11904.110;41547 B11904.138;41596 B11904.113;41693 B11904.130;41798 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09806 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-522291) 16777216, degreeTerms% "09806 1;09\
    809 -1;22232 -1;24932 -1;27730 -1;28710 -1;28313 -1;28776 -1;31408 -1;31542 -1;23694 -1;32\
    715 -1;33178 -1;37128 -1;38447 -1;38534 -1;39190 -1;39347 -1;28663 -1;34964 -1;38495 -1;38\
    612 -1;37252 -1;37397 -1;39437 -1;39619 -1;33528 -1;39276 -1;40380 -1;41501 -1;41547 -1;41\
    596 -1;41693 -1;41798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09809 B11904.82;22232 B11904.139;24932 B11904.87;27730 B11904.117;28710 B11904.88;28313 B11904\
    .132;28776 B11904.89;31408 B11904.118;31542 B11904.90;23694 B11904.140;32715 B11904.95;33178 B\
    11904.121;37128 B11904.96;38447 B11904.134;38534 B11904.97;39190 B11904.122;39347 B11904.98;28\
    663 B11904.141;34964 B11904.103;38495 B11904.125;38612 B11904.104;37252 B11904.136;37397 B1190\
    4.146;39437 B11904.126;39619 B11904.106;33528 B11904.142;39276 B11904.111;40380 B11904.129;415\
    01 B11904.112;41547 B11904.138;41596 B11904.113;41693 B11904.130;41798 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09806 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2403549) 33554432, degreeTerms% "09806 1;0\
    9808 -1;22736 -1;27566 -1;27820 -1;29756 -1;32157 -1;32372 -1;33338 -1;33587 -1;23694 -1;3\
    2715 -1;33178 -1;37128 -1;38447 -1;38534 -1;39190 -1;39347 -1;31397 -1;38804 -1;39164 -1;4\
    0914 -1;40955 -1;41005 -1;41187 -1;41278 -1;33528 -1;39276 -1;40380 -1;41501 -1;41547 -1;4\
    1596 -1;41693 -1;41798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09808 B11904.82;22736 B11904.143;27566 B11904.91;27820 B11904.119;29756 B11904.92;32157 B11904\
    .133;32372 B11904.93;33338 B11904.120;33587 B11904.94;23694 B11904.140;32715 B11904.95;33178 B\
    11904.121;37128 B11904.96;38447 B11904.134;38534 B11904.97;39190 B11904.122;39347 B11904.98;31\
    397 B11904.144;38804 B11904.147;39164 B11904.127;40914 B11904.108;40955 B11904.148;41005 B1190\
    4.109;41187 B11904.128;41278 B11904.110;33528 B11904.142;39276 B11904.111;40380 B11904.129;415\
    01 B11904.112;41547 B11904.138;41596 B11904.113;41693 B11904.130;41798 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09806 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-101293) 33554432, degreeTerms% "09806 1;09\
    807 -1;26008 -1;27646 -1;32212 -1;32420 -1;29117 -1;29823 -1;33376 -1;33665 -1;28663 -1;34\
    964 -1;38495 -1;38612 -1;37252 -1;37397 -1;39437 -1;39619 -1;31397 -1;38804 -1;39164 -1;40\
    914 -1;40955 -1;41005 -1;41187 -1;41278 -1;33528 -1;39276 -1;40380 -1;41501 -1;41547 -1;41\
    596 -1;41693 -1;41798 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09807 B11904.82;26008 B11904.145;27646 B11904.99;32212 B11904.123;32420 B11904.100;29117 B1190\
    4.135;29823 B11904.101;33376 B11904.124;33665 B11904.102;28663 B11904.141;34964 B11904.103;384\
    95 B11904.125;38612 B11904.104;37252 B11904.136;37397 B11904.146;39437 B11904.126;39619 B11904\
    .106;31397 B11904.144;38804 B11904.147;39164 B11904.127;40914 B11904.108;40955 B11904.148;4100\
    5 B11904.109;41187 B11904.128;41278 B11904.110;33528 B11904.142;39276 B11904.111;40380 B11904.\
    129;41501 B11904.112;41547 B11904.138;41596 B11904.113;41693 B11904.130;41798 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09813 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-495) 262144, degreeTerms% "09813 1;09819 -1;18\
    300 -1;20238 -1;20278 -1;21189 -1;24942 -1;28712 -1;28779 -1;31543 -1;27556 -1;29755 -1;32371 \
    -1;33586 -1;32749 -1;37129 -1;38535 -1;39348 -1;27655 -1;32421 -1;29824 -1;33666 -1;34977 -1;3\
    8614 -1;37408 -1;39621 -1;38803 -1;40913 -1;41007 -1;41279 -1;39314 -1;41502 -1;41598 -1;4179\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09819 B11904.82;18300 B11904.83;20238 B11904.84;20278 B11904.85;21189 B11904.86;24942 B11904.8\
    7;28712 B11904.88;28779 B11904.89;31543 B11904.90;27556 B11904.91;29755 B11904.92;32371 B11904\
    .93;33586 B11904.94;32749 B11904.95;37129 B11904.96;38535 B11904.97;39348 B11904.98;27655 B119\
    04.99;32421 B11904.100;29824 B11904.101;33666 B11904.102;34977 B11904.103;38614 B11904.104;374\
    08 B11904.105;39621 B11904.106;38803 B11904.107;40913 B11904.108;41007 B11904.109;41279 B11904\
    .110;39314 B11904.111;41502 B11904.112;41598 B11904.113;41799 B11904.114"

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

end EN.Certificate.ReplayDegreeRows.Rows11936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11952


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09813 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-182593) 67108864, degreeTerms% "09813 1;09818 -\
    1;19058 -1;20238 -1;21102 -1;21189 -1;27731 -1;28712 -1;31409 -1;31543 -1;27817 -1;29755 -1;33\
    337 -1;33586 -1;33202 -1;37129 -1;39191 -1;39348 -1;32213 -1;32421 -1;33377 -1;33666 -1;38497 \
    -1;38614 -1;39439 -1;39621 -1;39130 -1;40913 -1;41188 -1;41279 -1;40394 -1;41502 -1;41694 -1;4\
    1799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09818 B11904.82;19058 B11904.115;20238 B11904.84;21102 B11904.116;21189 B11904.86;27731 B11904\
    .117;28712 B11904.88;31409 B11904.118;31543 B11904.90;27817 B11904.119;29755 B11904.92;33337 B\
    11904.120;33586 B11904.94;33202 B11904.121;37129 B11904.96;39191 B11904.122;39348 B11904.98;32\
    213 B11904.123;32421 B11904.100;33377 B11904.124;33666 B11904.102;38497 B11904.125;38614 B1190\
    4.104;39439 B11904.126;39621 B11904.106;39130 B11904.127;40913 B11904.108;41188 B11904.128;412\
    79 B11904.110;40394 B11904.129;41502 B11904.112;41694 B11904.130;41799 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09813 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-100045) 4194304, degreeTerms% "09813 1;0981\
    7 -1;19532 -1;20278 -1;21102 -1;21189 -1;28315 -1;28779 -1;31409 -1;31543 -1;32156 -1;3237\
    1 -1;33337 -1;33586 -1;38448 -1;38535 -1;39191 -1;39348 -1;29118 -1;29824 -1;33377 -1;3366\
    6 -1;37272 -1;37408 -1;39439 -1;39621 -1;40956 -1;41007 -1;41188 -1;41279 -1;41549 -1;4159\
    8 -1;41694 -1;41799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09817 B11904.82;19532 B11904.131;20278 B11904.85;21102 B11904.116;21189 B11904.86;28315 B11904\
    .132;28779 B11904.89;31409 B11904.118;31543 B11904.90;32156 B11904.133;32371 B11904.93;33337 B\
    11904.120;33586 B11904.94;38448 B11904.134;38535 B11904.97;39191 B11904.122;39348 B11904.98;29\
    118 B11904.135;29824 B11904.101;33377 B11904.124;33666 B11904.102;37272 B11904.136;37408 B1190\
    4.105;39439 B11904.126;39621 B11904.106;40956 B11904.137;41007 B11904.109;41188 B11904.128;412\
    79 B11904.110;41549 B11904.138;41598 B11904.113;41694 B11904.130;41799 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09813 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1973849) 67108864, degreeTerms% "09813 1;09\
    816 -1;22258 -1;24942 -1;27731 -1;28712 -1;28315 -1;28779 -1;31409 -1;31543 -1;23714 -1;32\
    749 -1;33202 -1;37129 -1;38448 -1;38535 -1;39191 -1;39348 -1;28705 -1;34977 -1;38497 -1;38\
    614 -1;37272 -1;37408 -1;39439 -1;39621 -1;33562 -1;39314 -1;40394 -1;41502 -1;41549 -1;41\
    598 -1;41694 -1;41799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09816 B11904.82;22258 B11904.139;24942 B11904.87;27731 B11904.117;28712 B11904.88;28315 B11904\
    .132;28779 B11904.89;31409 B11904.118;31543 B11904.90;23714 B11904.140;32749 B11904.95;33202 B\
    11904.121;37129 B11904.96;38448 B11904.134;38535 B11904.97;39191 B11904.122;39348 B11904.98;28\
    705 B11904.141;34977 B11904.103;38497 B11904.125;38614 B11904.104;37272 B11904.136;37408 B1190\
    4.105;39439 B11904.126;39621 B11904.106;33562 B11904.142;39314 B11904.111;40394 B11904.129;415\
    02 B11904.112;41549 B11904.138;41598 B11904.113;41694 B11904.130;41799 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09813 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (190797) 33554432, degreeTerms% "09813 1;0981\
    5 -1;22715 -1;27556 -1;27817 -1;29755 -1;32156 -1;32371 -1;33337 -1;33586 -1;23714 -1;3274\
    9 -1;33202 -1;37129 -1;38448 -1;38535 -1;39191 -1;39348 -1;31381 -1;38803 -1;39130 -1;4091\
    3 -1;40956 -1;41007 -1;41188 -1;41279 -1;33562 -1;39314 -1;40394 -1;41502 -1;41549 -1;4159\
    8 -1;41694 -1;41799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09815 B11904.82;22715 B11904.143;27556 B11904.91;27817 B11904.119;29755 B11904.92;32156 B11904\
    .133;32371 B11904.93;33337 B11904.120;33586 B11904.94;23714 B11904.140;32749 B11904.95;33202 B\
    11904.121;37129 B11904.96;38448 B11904.134;38535 B11904.97;39191 B11904.122;39348 B11904.98;31\
    381 B11904.144;38803 B11904.107;39130 B11904.127;40913 B11904.108;40956 B11904.137;41007 B1190\
    4.109;41188 B11904.128;41279 B11904.110;33562 B11904.142;39314 B11904.111;40394 B11904.129;415\
    02 B11904.112;41549 B11904.138;41598 B11904.113;41694 B11904.130;41799 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09813 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-65317) 4194304, degreeTerms% "09813 1;0981\
    4 -1;26013 -1;27655 -1;32213 -1;32421 -1;29118 -1;29824 -1;33377 -1;33666 -1;28705 -1;3497\
    7 -1;38497 -1;38614 -1;37272 -1;37408 -1;39439 -1;39621 -1;31381 -1;38803 -1;39130 -1;4091\
    3 -1;40956 -1;41007 -1;41188 -1;41279 -1;33562 -1;39314 -1;40394 -1;41502 -1;41549 -1;4159\
    8 -1;41694 -1;41799 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09814 B11904.82;26013 B11904.145;27655 B11904.99;32213 B11904.123;32421 B11904.100;29118 B1190\
    4.135;29824 B11904.101;33377 B11904.124;33666 B11904.102;28705 B11904.141;34977 B11904.103;384\
    97 B11904.125;38614 B11904.104;37272 B11904.136;37408 B11904.105;39439 B11904.126;39621 B11904\
    .106;31381 B11904.144;38803 B11904.107;39130 B11904.127;40913 B11904.108;40956 B11904.137;4100\
    7 B11904.109;41188 B11904.128;41279 B11904.110;33562 B11904.142;39314 B11904.111;40394 B11904.\
    129;41502 B11904.112;41549 B11904.138;41598 B11904.113;41694 B11904.130;41799 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09820 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2151109) 67108864, degreeTerms% "09820 1;09\
    826 -1;18301 -1;20239 -1;20277 -1;21190 -1;24943 -1;28713 -1;28778 -1;31544 -1;27567 -1;29\
    758 -1;32373 -1;33588 -1;32765 -1;37131 -1;38536 -1;39349 -1;27637 -1;32419 -1;29821 -1;33\
    664 -1;34971 -1;38613 -1;37407 -1;39620 -1;38824 -1;40915 -1;41006 -1;41280 -1;39332 -1;41\
    503 -1;41597 -1;41800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09826 B11904.82;18301 B11904.83;20239 B11904.84;20277 B11904.85;21190 B11904.86;24943 B11904.8\
    7;28713 B11904.88;28778 B11904.89;31544 B11904.90;27567 B11904.91;29758 B11904.92;32373 B11904\
    .93;33588 B11904.94;32765 B11904.95;37131 B11904.96;38536 B11904.97;39349 B11904.98;27637 B119\
    04.99;32419 B11904.100;29821 B11904.101;33664 B11904.102;34971 B11904.103;38613 B11904.104;374\
    07 B11904.146;39620 B11904.106;38824 B11904.107;40915 B11904.108;41006 B11904.109;41280 B11904\
    .110;39332 B11904.111;41503 B11904.112;41597 B11904.113;41800 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09820 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1792313) 67108864, degreeTerms% "09820 1;09\
    825 -1;19059 -1;20239 -1;21103 -1;21190 -1;27732 -1;28713 -1;31410 -1;31544 -1;27821 -1;29\
    758 -1;33339 -1;33588 -1;33220 -1;37131 -1;39192 -1;39349 -1;32211 -1;32419 -1;33375 -1;33\
    664 -1;38496 -1;38613 -1;39438 -1;39620 -1;39181 -1;40915 -1;41189 -1;41280 -1;40407 -1;41\
    503 -1;41695 -1;41800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09825 B11904.82;19059 B11904.115;20239 B11904.84;21103 B11904.116;21190 B11904.86;27732 B11904\
    .117;28713 B11904.88;31410 B11904.118;31544 B11904.90;27821 B11904.119;29758 B11904.92;33339 B\
    11904.120;33588 B11904.94;33220 B11904.121;37131 B11904.96;39192 B11904.122;39349 B11904.98;32\
    211 B11904.123;32419 B11904.100;33375 B11904.124;33664 B11904.102;38496 B11904.125;38613 B1190\
    4.104;39438 B11904.126;39620 B11904.106;39181 B11904.127;40915 B11904.108;41189 B11904.128;412\
    80 B11904.110;40407 B11904.129;41503 B11904.112;41695 B11904.130;41800 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09820 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2780405) 67108864, degreeTerms% "09820 1;09\
    824 -1;19531 -1;20277 -1;21103 -1;21190 -1;28314 -1;28778 -1;31410 -1;31544 -1;32158 -1;32\
    373 -1;33339 -1;33588 -1;38449 -1;38536 -1;39192 -1;39349 -1;29110 -1;29821 -1;33375 -1;33\
    664 -1;37262 -1;37407 -1;39438 -1;39620 -1;40955 -1;41006 -1;41189 -1;41280 -1;41548 -1;41\
    597 -1;41695 -1;41800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09824 B11904.82;19531 B11904.131;20277 B11904.85;21103 B11904.116;21190 B11904.86;28314 B11904\
    .132;28778 B11904.89;31410 B11904.118;31544 B11904.90;32158 B11904.133;32373 B11904.93;33339 B\
    11904.120;33588 B11904.94;38449 B11904.134;38536 B11904.97;39192 B11904.122;39349 B11904.98;29\
    110 B11904.135;29821 B11904.101;33375 B11904.124;33664 B11904.102;37262 B11904.136;37407 B1190\
    4.146;39438 B11904.126;39620 B11904.106;40955 B11904.137;41006 B11904.109;41189 B11904.128;412\
    80 B11904.110;41548 B11904.138;41597 B11904.113;41695 B11904.130;41800 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09820 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3024615) 67108864, degreeTerms% "09820 1;09\
    823 -1;22266 -1;24943 -1;27732 -1;28713 -1;28314 -1;28778 -1;31410 -1;31544 -1;23723 -1;32\
    765 -1;33220 -1;37131 -1;38449 -1;38536 -1;39192 -1;39349 -1;28693 -1;34971 -1;38496 -1;38\
    613 -1;37262 -1;37407 -1;39438 -1;39620 -1;33577 -1;39332 -1;40407 -1;41503 -1;41548 -1;41\
    597 -1;41695 -1;41800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09823 B11904.82;22266 B11904.139;24943 B11904.87;27732 B11904.117;28713 B11904.88;28314 B11904\
    .132;28778 B11904.89;31410 B11904.118;31544 B11904.90;23723 B11904.140;32765 B11904.95;33220 B\
    11904.121;37131 B11904.96;38449 B11904.134;38536 B11904.97;39192 B11904.122;39349 B11904.98;28\
    693 B11904.141;34971 B11904.103;38496 B11904.125;38613 B11904.104;37262 B11904.136;37407 B1190\
    4.146;39438 B11904.126;39620 B11904.106;33577 B11904.142;39332 B11904.111;40407 B11904.129;415\
    03 B11904.112;41548 B11904.138;41597 B11904.113;41695 B11904.130;41800 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09820 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-171713) 8388608, degreeTerms% "09820 1;0982\
    2 -1;22749 -1;27567 -1;27821 -1;29758 -1;32158 -1;32373 -1;33339 -1;33588 -1;23723 -1;3276\
    5 -1;33220 -1;37131 -1;38449 -1;38536 -1;39192 -1;39349 -1;31397 -1;38824 -1;39181 -1;4091\
    5 -1;40955 -1;41006 -1;41189 -1;41280 -1;33577 -1;39332 -1;40407 -1;41503 -1;41548 -1;4159\
    7 -1;41695 -1;41800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09822 B11904.82;22749 B11904.143;27567 B11904.91;27821 B11904.119;29758 B11904.92;32158 B11904\
    .133;32373 B11904.93;33339 B11904.120;33588 B11904.94;23723 B11904.140;32765 B11904.95;33220 B\
    11904.121;37131 B11904.96;38449 B11904.134;38536 B11904.97;39192 B11904.122;39349 B11904.98;31\
    397 B11904.149;38824 B11904.107;39181 B11904.127;40915 B11904.108;40955 B11904.137;41006 B1190\
    4.109;41189 B11904.128;41280 B11904.110;33577 B11904.142;39332 B11904.111;40407 B11904.129;415\
    03 B11904.112;41548 B11904.138;41597 B11904.113;41695 B11904.130;41800 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09820 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1921329) 67108864, degreeTerms% "09820 1;0\
    9821 -1;25987 -1;27637 -1;32211 -1;32419 -1;29110 -1;29821 -1;33375 -1;33664 -1;28693 -1;3\
    4971 -1;38496 -1;38613 -1;37262 -1;37407 -1;39438 -1;39620 -1;31397 -1;38824 -1;39181 -1;4\
    0915 -1;40955 -1;41006 -1;41189 -1;41280 -1;33577 -1;39332 -1;40407 -1;41503 -1;41548 -1;4\
    1597 -1;41695 -1;41800 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09821 B11904.82;25987 B11904.145;27637 B11904.99;32211 B11904.123;32419 B11904.100;29110 B1190\
    4.135;29821 B11904.101;33375 B11904.124;33664 B11904.102;28693 B11904.141;34971 B11904.103;384\
    96 B11904.125;38613 B11904.104;37262 B11904.136;37407 B11904.146;39438 B11904.126;39620 B11904\
    .106;31397 B11904.149;38824 B11904.107;39181 B11904.127;40915 B11904.108;40955 B11904.137;4100\
    6 B11904.109;41189 B11904.128;41280 B11904.110;33577 B11904.142;39332 B11904.111;40407 B11904.\
    129;41503 B11904.112;41548 B11904.138;41597 B11904.113;41695 B11904.130;41800 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-8333) 33554432, degreeTerms% "09827 1;0983\
    3 -1;18303 -1;20240 -1;20281 -1;21191 -1;24945 -1;28714 -1;28783 -1;31545 -1;27571 -1;2975\
    9 -1;32374 -1;33590 -1;32725 -1;37132 -1;38537 -1;39351 -1;27661 -1;32425 -1;29829 -1;3367\
    2 -1;34985 -1;38618 -1;37414 -1;39628 -1;38813 -1;40917 -1;41013 -1;41285 -1;39297 -1;4150\
    8 -1;41605 -1;41801 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09833 B11904.82;18303 B11904.83;20240 B11904.84;20281 B11904.85;21191 B11904.86;24945 B11904.8\
    7;28714 B11904.88;28783 B11904.89;31545 B11904.90;27571 B11904.91;29759 B11904.92;32374 B11904\
    .93;33590 B11904.94;32725 B11904.95;37132 B11904.96;38537 B11904.97;39351 B11904.98;27661 B119\
    04.99;32425 B11904.100;29829 B11904.101;33672 B11904.102;34985 B11904.103;38618 B11904.104;374\
    14 B11904.105;39628 B11904.106;38813 B11904.147;40917 B11904.108;41013 B11904.109;41285 B11904\
    .110;39297 B11904.111;41508 B11904.112;41605 B11904.113;41801 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-92715) 33554432, degreeTerms% "09827 1;09832 -\
    1;19054 -1;20240 -1;21101 -1;21191 -1;27727 -1;28714 -1;31411 -1;31545 -1;27814 -1;29759 -1;33\
    338 -1;33590 -1;33168 -1;37132 -1;39194 -1;39351 -1;32218 -1;32425 -1;33383 -1;33672 -1;38501 \
    -1;38618 -1;39446 -1;39628 -1;39157 -1;40917 -1;41194 -1;41285 -1;40371 -1;41508 -1;41696 -1;4\
    1801 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09832 B11904.82;19054 B11904.115;20240 B11904.84;21101 B11904.150;21191 B11904.86;27727 B11904\
    .117;28714 B11904.88;31411 B11904.118;31545 B11904.90;27814 B11904.119;29759 B11904.92;33338 B\
    11904.151;33590 B11904.94;33168 B11904.121;37132 B11904.96;39194 B11904.122;39351 B11904.98;32\
    218 B11904.123;32425 B11904.100;33383 B11904.124;33672 B11904.102;38501 B11904.125;38618 B1190\
    4.104;39446 B11904.126;39628 B11904.106;39157 B11904.127;40917 B11904.108;41194 B11904.128;412\
    85 B11904.110;40371 B11904.129;41508 B11904.112;41696 B11904.130;41801 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (243987) 67108864, degreeTerms% "09827 1;09831 -\
    1;19533 -1;20281 -1;21101 -1;21191 -1;28319 -1;28783 -1;31411 -1;31545 -1;32159 -1;32374 -1;33\
    338 -1;33590 -1;38450 -1;38537 -1;39194 -1;39351 -1;29121 -1;29829 -1;33383 -1;33672 -1;37277 \
    -1;37414 -1;39446 -1;39628 -1;40960 -1;41013 -1;41194 -1;41285 -1;41556 -1;41605 -1;41696 -1;4\
    1801 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09831 B11904.82;19533 B11904.131;20281 B11904.85;21101 B11904.150;21191 B11904.86;28319 B11904\
    .132;28783 B11904.89;31411 B11904.118;31545 B11904.90;32159 B11904.133;32374 B11904.93;33338 B\
    11904.151;33590 B11904.94;38450 B11904.134;38537 B11904.97;39194 B11904.122;39351 B11904.98;29\
    121 B11904.135;29829 B11904.101;33383 B11904.124;33672 B11904.102;37277 B11904.136;37414 B1190\
    4.105;39446 B11904.126;39628 B11904.106;40960 B11904.148;41013 B11904.109;41194 B11904.128;412\
    85 B11904.110;41556 B11904.138;41605 B11904.113;41696 B11904.130;41801 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-135759) 16777216, degreeTerms% "09827 1;09\
    830 -1;22240 -1;24945 -1;27727 -1;28714 -1;28319 -1;28783 -1;31411 -1;31545 -1;23701 -1;32\
    725 -1;33168 -1;37132 -1;38450 -1;38537 -1;39194 -1;39351 -1;28672 -1;34985 -1;38501 -1;38\
    618 -1;37277 -1;37414 -1;39446 -1;39628 -1;33538 -1;39297 -1;40371 -1;41508 -1;41556 -1;41\
    605 -1;41696 -1;41801 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09830 B11904.82;22240 B11904.139;24945 B11904.87;27727 B11904.117;28714 B11904.88;28319 B11904\
    .132;28783 B11904.89;31411 B11904.118;31545 B11904.90;23701 B11904.140;32725 B11904.95;33168 B\
    11904.121;37132 B11904.96;38450 B11904.134;38537 B11904.97;39194 B11904.122;39351 B11904.98;28\
    672 B11904.141;34985 B11904.103;38501 B11904.125;38618 B11904.104;37277 B11904.136;37414 B1190\
    4.105;39446 B11904.126;39628 B11904.106;33538 B11904.142;39297 B11904.111;40371 B11904.129;415\
    08 B11904.112;41556 B11904.138;41605 B11904.113;41696 B11904.130;41801 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-88397) 2097152, degreeTerms% "09827 1;0982\
    9 -1;22741 -1;27571 -1;27814 -1;29759 -1;32159 -1;32374 -1;33338 -1;33590 -1;23701 -1;3272\
    5 -1;33168 -1;37132 -1;38450 -1;38537 -1;39194 -1;39351 -1;31402 -1;38813 -1;39157 -1;4091\
    7 -1;40960 -1;41013 -1;41194 -1;41285 -1;33538 -1;39297 -1;40371 -1;41508 -1;41556 -1;4160\
    5 -1;41696 -1;41801 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09829 B11904.82;22741 B11904.143;27571 B11904.91;27814 B11904.119;29759 B11904.92;32159 B11904\
    .133;32374 B11904.93;33338 B11904.151;33590 B11904.94;23701 B11904.140;32725 B11904.95;33168 B\
    11904.121;37132 B11904.96;38450 B11904.134;38537 B11904.97;39194 B11904.122;39351 B11904.98;31\
    402 B11904.144;38813 B11904.147;39157 B11904.127;40917 B11904.108;40960 B11904.148;41013 B1190\
    4.109;41194 B11904.128;41285 B11904.110;33538 B11904.142;39297 B11904.111;40371 B11904.129;415\
    08 B11904.112;41556 B11904.138;41605 B11904.113;41696 B11904.130;41801 B11904.114"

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

end EN.Certificate.ReplayDegreeRows.Rows11952
end
end

/- ENReplay.Batches.Degree.B0187 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11968


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (174661) 67108864, degreeTerms% "09827 1;0982\
    8 -1;26019 -1;27661 -1;32218 -1;32425 -1;29121 -1;29829 -1;33383 -1;33672 -1;28672 -1;3498\
    5 -1;38501 -1;38618 -1;37277 -1;37414 -1;39446 -1;39628 -1;31402 -1;38813 -1;39157 -1;4091\
    7 -1;40960 -1;41013 -1;41194 -1;41285 -1;33538 -1;39297 -1;40371 -1;41508 -1;41556 -1;4160\
    5 -1;41696 -1;41801 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09828 B11904.82;26019 B11904.145;27661 B11904.99;32218 B11904.123;32425 B11904.100;29121 B1190\
    4.135;29829 B11904.101;33383 B11904.124;33672 B11904.102;28672 B11904.141;34985 B11904.103;385\
    01 B11904.125;38618 B11904.104;37277 B11904.136;37414 B11904.105;39446 B11904.126;39628 B11904\
    .106;31402 B11904.144;38813 B11904.147;39157 B11904.127;40917 B11904.108;40960 B11904.148;4101\
    3 B11904.109;41194 B11904.128;41285 B11904.110;33538 B11904.142;39297 B11904.111;40371 B11904.\
    129;41508 B11904.112;41556 B11904.138;41605 B11904.113;41696 B11904.130;41801 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-915259) 67108864, degreeTerms% "09834 1;09840 -\
    1;18304 -1;20241 -1;20282 -1;21192 -1;24948 -1;28716 -1;28784 -1;31546 -1;27572 -1;29761 -1;32\
    375 -1;33591 -1;32767 -1;37134 -1;38538 -1;39352 -1;27657 -1;32424 -1;29828 -1;33671 -1;34987 \
    -1;38619 -1;37415 -1;39629 -1;38828 -1;40918 -1;41014 -1;41286 -1;39341 -1;41509 -1;41606 -1;4\
    1802 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09840 B11904.82;18304 B11904.83;20241 B11904.84;20282 B11904.85;21192 B11904.86;24948 B11904.8\
    7;28716 B11904.88;28784 B11904.89;31546 B11904.90;27572 B11904.91;29761 B11904.92;32375 B11904\
    .93;33591 B11904.94;32767 B11904.95;37134 B11904.96;38538 B11904.97;39352 B11904.98;27657 B119\
    04.99;32424 B11904.100;29828 B11904.101;33671 B11904.102;34987 B11904.103;38619 B11904.104;374\
    15 B11904.105;39629 B11904.106;38828 B11904.107;40918 B11904.108;41014 B11904.109;41286 B11904\
    .110;39341 B11904.111;41509 B11904.112;41606 B11904.113;41802 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-76631) 4194304, degreeTerms% "09834 1;0983\
    9 -1;19055 -1;20241 -1;21103 -1;21192 -1;27729 -1;28716 -1;31413 -1;31546 -1;27815 -1;2976\
    1 -1;33339 -1;33591 -1;33218 -1;37134 -1;39195 -1;39352 -1;32216 -1;32424 -1;33382 -1;3367\
    1 -1;38502 -1;38619 -1;39447 -1;39629 -1;39175 -1;40918 -1;41195 -1;41286 -1;40403 -1;4150\
    9 -1;41697 -1;41802 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09839 B11904.82;19055 B11904.115;20241 B11904.84;21103 B11904.150;21192 B11904.86;27729 B11904\
    .117;28716 B11904.88;31413 B11904.118;31546 B11904.90;27815 B11904.119;29761 B11904.92;33339 B\
    11904.151;33591 B11904.94;33218 B11904.121;37134 B11904.96;39195 B11904.122;39352 B11904.98;32\
    216 B11904.123;32424 B11904.100;33382 B11904.124;33671 B11904.102;38502 B11904.125;38619 B1190\
    4.104;39447 B11904.126;39629 B11904.106;39175 B11904.127;40918 B11904.108;41195 B11904.128;412\
    86 B11904.110;40403 B11904.129;41509 B11904.112;41697 B11904.130;41802 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-403425) 67108864, degreeTerms% "09834 1;09838 -\
    1;19534 -1;20282 -1;21103 -1;21192 -1;28320 -1;28784 -1;31413 -1;31546 -1;32160 -1;32375 -1;33\
    339 -1;33591 -1;38451 -1;38538 -1;39195 -1;39352 -1;29119 -1;29828 -1;33382 -1;33671 -1;37279 \
    -1;37415 -1;39447 -1;39629 -1;40960 -1;41014 -1;41195 -1;41286 -1;41557 -1;41606 -1;41697 -1;4\
    1802 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09838 B11904.82;19534 B11904.131;20282 B11904.85;21103 B11904.150;21192 B11904.86;28320 B11904\
    .132;28784 B11904.89;31413 B11904.118;31546 B11904.90;32160 B11904.133;32375 B11904.93;33339 B\
    11904.151;33591 B11904.94;38451 B11904.134;38538 B11904.97;39195 B11904.122;39352 B11904.98;29\
    119 B11904.135;29828 B11904.101;33382 B11904.124;33671 B11904.102;37279 B11904.136;37415 B1190\
    4.105;39447 B11904.126;39629 B11904.106;40960 B11904.137;41014 B11904.109;41195 B11904.128;412\
    86 B11904.110;41557 B11904.138;41606 B11904.113;41697 B11904.130;41802 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-489445) 33554432, degreeTerms% "09834 1;09837 -\
    1;22267 -1;24948 -1;27729 -1;28716 -1;28320 -1;28784 -1;31413 -1;31546 -1;23724 -1;32767 -1;33\
    218 -1;37134 -1;38451 -1;38538 -1;39195 -1;39352 -1;28698 -1;34987 -1;38502 -1;38619 -1;37279 \
    -1;37415 -1;39447 -1;39629 -1;33580 -1;39341 -1;40403 -1;41509 -1;41557 -1;41606 -1;41697 -1;4\
    1802 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09837 B11904.82;22267 B11904.139;24948 B11904.87;27729 B11904.117;28716 B11904.88;28320 B11904\
    .132;28784 B11904.89;31413 B11904.118;31546 B11904.90;23724 B11904.140;32767 B11904.95;33218 B\
    11904.121;37134 B11904.96;38451 B11904.134;38538 B11904.97;39195 B11904.122;39352 B11904.98;28\
    698 B11904.141;34987 B11904.103;38502 B11904.125;38619 B11904.104;37279 B11904.136;37415 B1190\
    4.105;39447 B11904.126;39629 B11904.106;33580 B11904.142;39341 B11904.111;40403 B11904.129;415\
    09 B11904.112;41557 B11904.138;41606 B11904.113;41697 B11904.130;41802 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1060099) 67108864, degreeTerms% "09834 1;09\
    836 -1;22750 -1;27572 -1;27815 -1;29761 -1;32160 -1;32375 -1;33339 -1;33591 -1;23724 -1;32\
    767 -1;33218 -1;37134 -1;38451 -1;38538 -1;39195 -1;39352 -1;31402 -1;38828 -1;39175 -1;40\
    918 -1;40960 -1;41014 -1;41195 -1;41286 -1;33580 -1;39341 -1;40403 -1;41509 -1;41557 -1;41\
    606 -1;41697 -1;41802 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09836 B11904.82;22750 B11904.143;27572 B11904.91;27815 B11904.119;29761 B11904.92;32160 B11904\
    .133;32375 B11904.93;33339 B11904.151;33591 B11904.94;23724 B11904.140;32767 B11904.95;33218 B\
    11904.121;37134 B11904.96;38451 B11904.134;38538 B11904.97;39195 B11904.122;39352 B11904.98;31\
    402 B11904.149;38828 B11904.107;39175 B11904.127;40918 B11904.108;40960 B11904.137;41014 B1190\
    4.109;41195 B11904.128;41286 B11904.110;33580 B11904.142;39341 B11904.111;40403 B11904.129;415\
    09 B11904.112;41557 B11904.138;41606 B11904.113;41697 B11904.130;41802 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-706559) 33554432, degreeTerms% "09834 1;09835 -\
    1;25995 -1;27657 -1;32216 -1;32424 -1;29119 -1;29828 -1;33382 -1;33671 -1;28698 -1;34987 -1;38\
    502 -1;38619 -1;37279 -1;37415 -1;39447 -1;39629 -1;31402 -1;38828 -1;39175 -1;40918 -1;40960 \
    -1;41014 -1;41195 -1;41286 -1;33580 -1;39341 -1;40403 -1;41509 -1;41557 -1;41606 -1;41697 -1;4\
    1802 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09835 B11904.82;25995 B11904.145;27657 B11904.99;32216 B11904.123;32424 B11904.100;29119 B1190\
    4.135;29828 B11904.101;33382 B11904.124;33671 B11904.102;28698 B11904.141;34987 B11904.103;385\
    02 B11904.125;38619 B11904.104;37279 B11904.136;37415 B11904.105;39447 B11904.126;39629 B11904\
    .106;31402 B11904.149;38828 B11904.107;39175 B11904.127;40918 B11904.108;40960 B11904.137;4101\
    4 B11904.109;41195 B11904.128;41286 B11904.110;33580 B11904.142;39341 B11904.111;40403 B11904.\
    129;41509 B11904.112;41557 B11904.138;41606 B11904.113;41697 B11904.130;41802 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-142857) 16777216, degreeTerms% "09841 1;09847 -\
    1;18305 -1;20242 -1;20279 -1;21193 -1;24946 -1;28717 -1;28780 -1;31547 -1;27573 -1;29764 -1;32\
    377 -1;33594 -1;32742 -1;37136 -1;38542 -1;39356 -1;27659 -1;32422 -1;29826 -1;33668 -1;34984 \
    -1;38615 -1;37410 -1;39623 -1;38820 -1;40922 -1;41011 -1;41287 -1;39306 -1;41510 -1;41603 -1;4\
    1803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09847 B11904.82;18305 B11904.83;20242 B11904.84;20279 B11904.85;21193 B11904.86;24946 B11904.8\
    7;28717 B11904.88;28780 B11904.89;31547 B11904.90;27573 B11904.91;29764 B11904.92;32377 B11904\
    .93;33594 B11904.94;32742 B11904.95;37136 B11904.96;38542 B11904.97;39356 B11904.98;27659 B119\
    04.99;32422 B11904.100;29826 B11904.101;33668 B11904.102;34984 B11904.103;38615 B11904.104;374\
    10 B11904.105;39623 B11904.106;38820 B11904.147;40922 B11904.108;41011 B11904.109;41287 B11904\
    .110;39306 B11904.111;41510 B11904.112;41603 B11904.113;41803 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1050559) 67108864, degreeTerms% "09841 1;09\
    846 -1;19060 -1;20242 -1;21104 -1;21193 -1;27733 -1;28717 -1;31414 -1;31547 -1;27822 -1;29\
    764 -1;33341 -1;33594 -1;33195 -1;37136 -1;39199 -1;39356 -1;32214 -1;32422 -1;33379 -1;33\
    668 -1;38498 -1;38615 -1;39441 -1;39623 -1;39170 -1;40922 -1;41196 -1;41287 -1;40388 -1;41\
    510 -1;41698 -1;41803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09846 B11904.82;19060 B11904.115;20242 B11904.84;21104 B11904.116;21193 B11904.86;27733 B11904\
    .117;28717 B11904.88;31414 B11904.118;31547 B11904.90;27822 B11904.119;29764 B11904.92;33341 B\
    11904.120;33594 B11904.94;33195 B11904.121;37136 B11904.96;39199 B11904.122;39356 B11904.98;32\
    214 B11904.123;32422 B11904.100;33379 B11904.124;33668 B11904.102;38498 B11904.125;38615 B1190\
    4.104;39441 B11904.126;39623 B11904.106;39170 B11904.127;40922 B11904.108;41196 B11904.128;412\
    87 B11904.110;40388 B11904.129;41510 B11904.112;41698 B11904.130;41803 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1248377) 33554432, degreeTerms% "09841 1;09\
    845 -1;19508 -1;20279 -1;21104 -1;21193 -1;28316 -1;28780 -1;31414 -1;31547 -1;32163 -1;32\
    377 -1;33341 -1;33594 -1;38453 -1;38542 -1;39199 -1;39356 -1;29086 -1;29826 -1;33379 -1;33\
    668 -1;37273 -1;37410 -1;39441 -1;39623 -1;40958 -1;41011 -1;41196 -1;41287 -1;41554 -1;41\
    603 -1;41698 -1;41803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09845 B11904.82;19508 B11904.131;20279 B11904.85;21104 B11904.116;21193 B11904.86;28316 B11904\
    .132;28780 B11904.89;31414 B11904.118;31547 B11904.90;32163 B11904.133;32377 B11904.93;33341 B\
    11904.120;33594 B11904.94;38453 B11904.134;38542 B11904.97;39199 B11904.122;39356 B11904.98;29\
    086 B11904.135;29826 B11904.101;33379 B11904.124;33668 B11904.102;37273 B11904.136;37410 B1190\
    4.105;39441 B11904.126;39623 B11904.106;40958 B11904.137;41011 B11904.109;41196 B11904.128;412\
    87 B11904.110;41554 B11904.138;41603 B11904.113;41698 B11904.130;41803 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-631027) 33554432, degreeTerms% "09841 1;09\
    844 -1;22247 -1;24946 -1;27733 -1;28717 -1;28316 -1;28780 -1;31414 -1;31547 -1;23709 -1;32\
    742 -1;33195 -1;37136 -1;38453 -1;38542 -1;39199 -1;39356 -1;28680 -1;34984 -1;38498 -1;38\
    615 -1;37273 -1;37410 -1;39441 -1;39623 -1;33555 -1;39306 -1;40388 -1;41510 -1;41554 -1;41\
    603 -1;41698 -1;41803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09844 B11904.82;22247 B11904.139;24946 B11904.87;27733 B11904.117;28717 B11904.88;28316 B11904\
    .132;28780 B11904.89;31414 B11904.118;31547 B11904.90;23709 B11904.140;32742 B11904.95;33195 B\
    11904.121;37136 B11904.96;38453 B11904.134;38542 B11904.97;39199 B11904.122;39356 B11904.98;28\
    680 B11904.141;34984 B11904.103;38498 B11904.125;38615 B11904.104;37273 B11904.136;37410 B1190\
    4.105;39441 B11904.126;39623 B11904.106;33555 B11904.142;39306 B11904.111;40388 B11904.129;415\
    10 B11904.112;41554 B11904.138;41603 B11904.113;41698 B11904.130;41803 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-660159) 33554432, degreeTerms% "09841 1;09\
    843 -1;22745 -1;27573 -1;27822 -1;29764 -1;32163 -1;32377 -1;33341 -1;33594 -1;23709 -1;32\
    742 -1;33195 -1;37136 -1;38453 -1;38542 -1;39199 -1;39356 -1;31405 -1;38820 -1;39170 -1;40\
    922 -1;40958 -1;41011 -1;41196 -1;41287 -1;33555 -1;39306 -1;40388 -1;41510 -1;41554 -1;41\
    603 -1;41698 -1;41803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09843 B11904.82;22745 B11904.143;27573 B11904.91;27822 B11904.119;29764 B11904.92;32163 B11904\
    .133;32377 B11904.93;33341 B11904.120;33594 B11904.94;23709 B11904.140;32742 B11904.95;33195 B\
    11904.121;37136 B11904.96;38453 B11904.134;38542 B11904.97;39199 B11904.122;39356 B11904.98;31\
    405 B11904.144;38820 B11904.147;39170 B11904.127;40922 B11904.108;40958 B11904.137;41011 B1190\
    4.109;41196 B11904.128;41287 B11904.110;33555 B11904.142;39306 B11904.111;40388 B11904.129;415\
    10 B11904.112;41554 B11904.138;41603 B11904.113;41698 B11904.130;41803 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1016211) 67108864, degreeTerms% "09841 1;0\
    9842 -1;26018 -1;27659 -1;32214 -1;32422 -1;29086 -1;29826 -1;33379 -1;33668 -1;28680 -1;3\
    4984 -1;38498 -1;38615 -1;37273 -1;37410 -1;39441 -1;39623 -1;31405 -1;38820 -1;39170 -1;4\
    0922 -1;40958 -1;41011 -1;41196 -1;41287 -1;33555 -1;39306 -1;40388 -1;41510 -1;41554 -1;4\
    1603 -1;41698 -1;41803 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09842 B11904.82;26018 B11904.145;27659 B11904.99;32214 B11904.123;32422 B11904.100;29086 B1190\
    4.135;29826 B11904.101;33379 B11904.124;33668 B11904.102;28680 B11904.141;34984 B11904.103;384\
    98 B11904.125;38615 B11904.104;37273 B11904.136;37410 B11904.105;39441 B11904.126;39623 B11904\
    .106;31405 B11904.144;38820 B11904.147;39170 B11904.127;40922 B11904.108;40958 B11904.137;4101\
    1 B11904.109;41196 B11904.128;41287 B11904.110;33555 B11904.142;39306 B11904.111;40388 B11904.\
    129;41510 B11904.112;41554 B11904.138;41603 B11904.113;41698 B11904.130;41803 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-101) 131072, degreeTerms% "09848 1;09854 -1;18\
    306 -1;20243 -1;20280 -1;21194 -1;24949 -1;28718 -1;28782 -1;31548 -1;27569 -1;29762 -1;32376 \
    -1;33593 -1;32760 -1;37138 -1;38543 -1;39357 -1;27660 -1;32423 -1;29827 -1;33669 -1;34989 -1;3\
    8616 -1;37411 -1;39624 -1;38819 -1;40921 -1;41012 -1;41288 -1;39327 -1;41511 -1;41604 -1;4180\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09854 B11904.82;18306 B11904.83;20243 B11904.84;20280 B11904.85;21194 B11904.86;24949 B11904.8\
    7;28718 B11904.88;28782 B11904.89;31548 B11904.90;27569 B11904.91;29762 B11904.92;32376 B11904\
    .93;33593 B11904.94;32760 B11904.95;37138 B11904.96;38543 B11904.97;39357 B11904.98;27660 B119\
    04.99;32423 B11904.100;29827 B11904.101;33669 B11904.102;34989 B11904.103;38616 B11904.104;374\
    11 B11904.105;39624 B11904.106;38819 B11904.107;40921 B11904.108;41012 B11904.109;41288 B11904\
    .110;39327 B11904.111;41511 B11904.112;41604 B11904.113;41804 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (220495) 33554432, degreeTerms% "09848 1;09853 -\
    1;19061 -1;20243 -1;21105 -1;21194 -1;27735 -1;28718 -1;31416 -1;31548 -1;27818 -1;29762 -1;33\
    340 -1;33593 -1;33213 -1;37138 -1;39200 -1;39357 -1;32215 -1;32423 -1;33380 -1;33669 -1;38499 \
    -1;38616 -1;39442 -1;39624 -1;39149 -1;40921 -1;41197 -1;41288 -1;40400 -1;41511 -1;41699 -1;4\
    1804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09853 B11904.82;19061 B11904.115;20243 B11904.84;21105 B11904.150;21194 B11904.86;27735 B11904\
    .117;28718 B11904.88;31416 B11904.118;31548 B11904.90;27818 B11904.119;29762 B11904.92;33340 B\
    11904.151;33593 B11904.94;33213 B11904.121;37138 B11904.96;39200 B11904.122;39357 B11904.98;32\
    215 B11904.123;32423 B11904.100;33380 B11904.124;33669 B11904.102;38499 B11904.125;38616 B1190\
    4.104;39442 B11904.126;39624 B11904.106;39149 B11904.127;40921 B11904.108;41197 B11904.128;412\
    88 B11904.110;40400 B11904.129;41511 B11904.112;41699 B11904.130;41804 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-572151) 33554432, degreeTerms% "09848 1;09\
    852 -1;19516 -1;20280 -1;21105 -1;21194 -1;28318 -1;28782 -1;31416 -1;31548 -1;32161 -1;32\
    376 -1;33340 -1;33593 -1;38454 -1;38543 -1;39200 -1;39357 -1;29103 -1;29827 -1;33380 -1;33\
    669 -1;37275 -1;37411 -1;39442 -1;39624 -1;40959 -1;41012 -1;41197 -1;41288 -1;41555 -1;41\
    604 -1;41699 -1;41804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09852 B11904.82;19516 B11904.131;20280 B11904.85;21105 B11904.150;21194 B11904.86;28318 B11904\
    .132;28782 B11904.89;31416 B11904.118;31548 B11904.90;32161 B11904.133;32376 B11904.93;33340 B\
    11904.151;33593 B11904.94;38454 B11904.134;38543 B11904.97;39200 B11904.122;39357 B11904.98;29\
    103 B11904.135;29827 B11904.101;33380 B11904.124;33669 B11904.102;37275 B11904.136;37411 B1190\
    4.105;39442 B11904.126;39624 B11904.106;40959 B11904.137;41012 B11904.109;41197 B11904.128;412\
    88 B11904.110;41555 B11904.138;41604 B11904.113;41699 B11904.130;41804 B11904.114"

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

end EN.Certificate.ReplayDegreeRows.Rows11968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11984


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (81357) 33554432, degreeTerms% "09848 1;0985\
    1 -1;22262 -1;24949 -1;27735 -1;28718 -1;28318 -1;28782 -1;31416 -1;31548 -1;23719 -1;3276\
    0 -1;33213 -1;37138 -1;38454 -1;38543 -1;39200 -1;39357 -1;28707 -1;34989 -1;38499 -1;3861\
    6 -1;37275 -1;37411 -1;39442 -1;39624 -1;33573 -1;39327 -1;40400 -1;41511 -1;41555 -1;4160\
    4 -1;41699 -1;41804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09851 B11904.82;22262 B11904.139;24949 B11904.87;27735 B11904.117;28718 B11904.88;28318 B11904\
    .132;28782 B11904.89;31416 B11904.118;31548 B11904.90;23719 B11904.140;32760 B11904.95;33213 B\
    11904.121;37138 B11904.96;38454 B11904.134;38543 B11904.97;39200 B11904.122;39357 B11904.98;28\
    707 B11904.141;34989 B11904.103;38499 B11904.125;38616 B11904.104;37275 B11904.136;37411 B1190\
    4.105;39442 B11904.126;39624 B11904.106;33573 B11904.142;39327 B11904.111;40400 B11904.129;415\
    11 B11904.112;41555 B11904.138;41604 B11904.113;41699 B11904.130;41804 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-390201) 33554432, degreeTerms% "09848 1;09850 -\
    1;22723 -1;27569 -1;27818 -1;29762 -1;32161 -1;32376 -1;33340 -1;33593 -1;23719 -1;32760 -1;33\
    213 -1;37138 -1;38454 -1;38543 -1;39200 -1;39357 -1;31390 -1;38819 -1;39149 -1;40921 -1;40959 \
    -1;41012 -1;41197 -1;41288 -1;33573 -1;39327 -1;40400 -1;41511 -1;41555 -1;41604 -1;41699 -1;4\
    1804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09850 B11904.82;22723 B11904.143;27569 B11904.91;27818 B11904.119;29762 B11904.92;32161 B11904\
    .133;32376 B11904.93;33340 B11904.151;33593 B11904.94;23719 B11904.140;32760 B11904.95;33213 B\
    11904.121;37138 B11904.96;38454 B11904.134;38543 B11904.97;39200 B11904.122;39357 B11904.98;31\
    390 B11904.149;38819 B11904.107;39149 B11904.127;40921 B11904.108;40959 B11904.137;41012 B1190\
    4.109;41197 B11904.128;41288 B11904.110;33573 B11904.142;39327 B11904.111;40400 B11904.129;415\
    11 B11904.112;41555 B11904.138;41604 B11904.113;41699 B11904.130;41804 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-545083) 33554432, degreeTerms% "09848 1;09849 -\
    1;26020 -1;27660 -1;32215 -1;32423 -1;29103 -1;29827 -1;33380 -1;33669 -1;28707 -1;34989 -1;38\
    499 -1;38616 -1;37275 -1;37411 -1;39442 -1;39624 -1;31390 -1;38819 -1;39149 -1;40921 -1;40959 \
    -1;41012 -1;41197 -1;41288 -1;33573 -1;39327 -1;40400 -1;41511 -1;41555 -1;41604 -1;41699 -1;4\
    1804 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09849 B11904.82;26020 B11904.145;27660 B11904.99;32215 B11904.123;32423 B11904.100;29103 B1190\
    4.135;29827 B11904.101;33380 B11904.124;33669 B11904.102;28707 B11904.141;34989 B11904.103;384\
    99 B11904.125;38616 B11904.104;37275 B11904.136;37411 B11904.105;39442 B11904.126;39624 B11904\
    .106;31390 B11904.149;38819 B11904.107;39149 B11904.127;40921 B11904.108;40959 B11904.137;4101\
    2 B11904.109;41197 B11904.128;41288 B11904.110;33573 B11904.142;39327 B11904.111;40400 B11904.\
    129;41511 B11904.112;41555 B11904.138;41604 B11904.113;41699 B11904.130;41804 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (442093) 67108864, degreeTerms% "09855 1;0986\
    1 -1;18307 -1;20244 -1;20283 -1;21195 -1;24931 -1;28720 -1;28786 -1;31550 -1;27574 -1;2977\
    5 -1;32389 -1;33617 -1;32708 -1;37139 -1;38555 -1;39370 -1;27645 -1;32437 -1;29831 -1;3369\
    5 -1;34961 -1;38622 -1;37394 -1;39630 -1;38796 -1;40923 -1;41015 -1;41289 -1;39267 -1;4151\
    2 -1;41607 -1;41805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09861 B11904.82;18307 B11904.83;20244 B11904.84;20283 B11904.85;21195 B11904.86;24931 B11904.8\
    7;28720 B11904.88;28786 B11904.89;31550 B11904.90;27574 B11904.91;29775 B11904.92;32389 B11904\
    .93;33617 B11904.94;32708 B11904.95;37139 B11904.96;38555 B11904.97;39370 B11904.98;27645 B119\
    04.99;32437 B11904.100;29831 B11904.152;33695 B11904.102;34961 B11904.103;38622 B11904.104;373\
    94 B11904.146;39630 B11904.106;38796 B11904.147;40923 B11904.153;41015 B11904.109;41289 B11904\
    .110;39267 B11904.111;41512 B11904.112;41607 B11904.113;41805 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (265361) 67108864, degreeTerms% "09855 1;0986\
    0 -1;19083 -1;20244 -1;21106 -1;21195 -1;27744 -1;28720 -1;31418 -1;31550 -1;27862 -1;2977\
    5 -1;33353 -1;33617 -1;33172 -1;37139 -1;39201 -1;39370 -1;32229 -1;32437 -1;33395 -1;3369\
    5 -1;38505 -1;38622 -1;39448 -1;39630 -1;39161 -1;40923 -1;41198 -1;41289 -1;40373 -1;4151\
    2 -1;41700 -1;41805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09860 B11904.82;19083 B11904.115;20244 B11904.84;21106 B11904.116;21195 B11904.86;27744 B11904\
    .117;28720 B11904.88;31418 B11904.118;31550 B11904.90;27862 B11904.119;29775 B11904.92;33353 B\
    11904.120;33617 B11904.94;33172 B11904.121;37139 B11904.96;39201 B11904.122;39370 B11904.98;32\
    229 B11904.123;32437 B11904.100;33395 B11904.124;33695 B11904.102;38505 B11904.125;38622 B1190\
    4.104;39448 B11904.126;39630 B11904.106;39161 B11904.127;40923 B11904.153;41198 B11904.128;412\
    89 B11904.110;40373 B11904.129;41512 B11904.112;41700 B11904.130;41805 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-45499) 8388608, degreeTerms% "09855 1;0985\
    9 -1;19535 -1;20283 -1;21106 -1;21195 -1;28322 -1;28786 -1;31418 -1;31550 -1;32174 -1;3238\
    9 -1;33353 -1;33617 -1;38455 -1;38555 -1;39201 -1;39370 -1;29122 -1;29831 -1;33395 -1;3369\
    5 -1;37250 -1;37394 -1;39448 -1;39630 -1;40961 -1;41015 -1;41198 -1;41289 -1;41558 -1;4160\
    7 -1;41700 -1;41805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09859 B11904.82;19535 B11904.131;20283 B11904.85;21106 B11904.116;21195 B11904.86;28322 B11904\
    .132;28786 B11904.89;31418 B11904.118;31550 B11904.90;32174 B11904.133;32389 B11904.93;33353 B\
    11904.120;33617 B11904.94;38455 B11904.134;38555 B11904.97;39201 B11904.122;39370 B11904.98;29\
    122 B11904.135;29831 B11904.152;33395 B11904.124;33695 B11904.102;37250 B11904.136;37394 B1190\
    4.146;39448 B11904.126;39630 B11904.106;40961 B11904.148;41015 B11904.109;41198 B11904.128;412\
    89 B11904.110;41558 B11904.138;41607 B11904.113;41700 B11904.130;41805 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (208533) 33554432, degreeTerms% "09855 1;0985\
    8 -1;22226 -1;24931 -1;27744 -1;28720 -1;28322 -1;28786 -1;31418 -1;31550 -1;23689 -1;3270\
    8 -1;33172 -1;37139 -1;38455 -1;38555 -1;39201 -1;39370 -1;28654 -1;34961 -1;38505 -1;3862\
    2 -1;37250 -1;37394 -1;39448 -1;39630 -1;33518 -1;39267 -1;40373 -1;41512 -1;41558 -1;4160\
    7 -1;41700 -1;41805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09858 B11904.82;22226 B11904.139;24931 B11904.87;27744 B11904.117;28720 B11904.88;28322 B11904\
    .132;28786 B11904.89;31418 B11904.118;31550 B11904.90;23689 B11904.140;32708 B11904.95;33172 B\
    11904.121;37139 B11904.96;38455 B11904.134;38555 B11904.97;39201 B11904.122;39370 B11904.98;28\
    654 B11904.141;34961 B11904.103;38505 B11904.125;38622 B11904.104;37250 B11904.136;37394 B1190\
    4.146;39448 B11904.126;39630 B11904.106;33518 B11904.142;39267 B11904.111;40373 B11904.129;415\
    12 B11904.112;41558 B11904.138;41607 B11904.113;41700 B11904.130;41805 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-542389) 67108864, degreeTerms% "09855 1;09857 -\
    1;22733 -1;27574 -1;27862 -1;29775 -1;32174 -1;32389 -1;33353 -1;33617 -1;23689 -1;32708 -1;33\
    172 -1;37139 -1;38455 -1;38555 -1;39201 -1;39370 -1;31391 -1;38796 -1;39161 -1;40923 -1;40961 \
    -1;41015 -1;41198 -1;41289 -1;33518 -1;39267 -1;40373 -1;41512 -1;41558 -1;41607 -1;41700 -1;4\
    1805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09857 B11904.82;22733 B11904.143;27574 B11904.91;27862 B11904.119;29775 B11904.92;32174 B11904\
    .133;32389 B11904.93;33353 B11904.120;33617 B11904.94;23689 B11904.140;32708 B11904.95;33172 B\
    11904.121;37139 B11904.96;38455 B11904.134;38555 B11904.97;39201 B11904.122;39370 B11904.98;31\
    391 B11904.144;38796 B11904.147;39161 B11904.127;40923 B11904.153;40961 B11904.148;41015 B1190\
    4.109;41198 B11904.128;41289 B11904.110;33518 B11904.142;39267 B11904.111;40373 B11904.129;415\
    12 B11904.112;41558 B11904.138;41607 B11904.113;41700 B11904.130;41805 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-154473) 33554432, degreeTerms% "09855 1;09856 -\
    1;26006 -1;27645 -1;32229 -1;32437 -1;29122 -1;29831 -1;33395 -1;33695 -1;28654 -1;34961 -1;38\
    505 -1;38622 -1;37250 -1;37394 -1;39448 -1;39630 -1;31391 -1;38796 -1;39161 -1;40923 -1;40961 \
    -1;41015 -1;41198 -1;41289 -1;33518 -1;39267 -1;40373 -1;41512 -1;41558 -1;41607 -1;41700 -1;4\
    1805 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09856 B11904.82;26006 B11904.145;27645 B11904.99;32229 B11904.123;32437 B11904.100;29122 B1190\
    4.135;29831 B11904.152;33395 B11904.124;33695 B11904.102;28654 B11904.141;34961 B11904.103;385\
    05 B11904.125;38622 B11904.104;37250 B11904.136;37394 B11904.146;39448 B11904.126;39630 B11904\
    .106;31391 B11904.144;38796 B11904.147;39161 B11904.127;40923 B11904.153;40961 B11904.148;4101\
    5 B11904.109;41198 B11904.128;41289 B11904.110;33518 B11904.142;39267 B11904.111;40373 B11904.\
    129;41512 B11904.112;41558 B11904.138;41607 B11904.113;41700 B11904.130;41805 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (292271) 67108864, degreeTerms% "09862 1;0986\
    8 -1;18308 -1;20245 -1;20285 -1;21197 -1;24933 -1;28722 -1;28789 -1;31552 -1;27557 -1;2976\
    6 -1;32381 -1;33608 -1;32712 -1;37140 -1;38556 -1;39371 -1;27647 -1;32438 -1;29833 -1;3369\
    6 -1;34963 -1;38624 -1;37398 -1;39632 -1;38799 -1;40924 -1;41017 -1;41290 -1;39271 -1;4151\
    3 -1;41609 -1;41806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09868 B11904.82;18308 B11904.83;20245 B11904.84;20285 B11904.85;21197 B11904.86;24933 B11904.8\
    7;28722 B11904.88;28789 B11904.89;31552 B11904.90;27557 B11904.91;29766 B11904.92;32381 B11904\
    .93;33608 B11904.94;32712 B11904.95;37140 B11904.96;38556 B11904.97;39371 B11904.98;27647 B119\
    04.99;32438 B11904.100;29833 B11904.152;33696 B11904.102;34963 B11904.103;38624 B11904.104;373\
    98 B11904.146;39632 B11904.106;38799 B11904.147;40924 B11904.108;41017 B11904.109;41290 B11904\
    .110;39271 B11904.111;41513 B11904.112;41609 B11904.113;41806 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (671389) 67108864, degreeTerms% "09862 1;09867 -\
    1;19084 -1;20245 -1;21107 -1;21197 -1;27745 -1;28722 -1;31419 -1;31552 -1;27850 -1;29766 -1;33\
    344 -1;33608 -1;33175 -1;37140 -1;39202 -1;39371 -1;32230 -1;32438 -1;33396 -1;33696 -1;38507 \
    -1;38624 -1;39450 -1;39632 -1;39127 -1;40924 -1;41199 -1;41290 -1;40376 -1;41513 -1;41701 -1;4\
    1806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09867 B11904.82;19084 B11904.115;20245 B11904.84;21107 B11904.116;21197 B11904.86;27745 B11904\
    .117;28722 B11904.88;31419 B11904.118;31552 B11904.90;27850 B11904.119;29766 B11904.92;33344 B\
    11904.120;33608 B11904.94;33175 B11904.121;37140 B11904.96;39202 B11904.122;39371 B11904.98;32\
    230 B11904.123;32438 B11904.100;33396 B11904.124;33696 B11904.102;38507 B11904.125;38624 B1190\
    4.104;39450 B11904.126;39632 B11904.106;39127 B11904.127;40924 B11904.108;41199 B11904.128;412\
    90 B11904.110;40376 B11904.129;41513 B11904.112;41701 B11904.130;41806 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-107799) 33554432, degreeTerms% "09862 1;09\
    866 -1;19537 -1;20285 -1;21107 -1;21197 -1;28324 -1;28789 -1;31419 -1;31552 -1;32166 -1;32\
    381 -1;33344 -1;33608 -1;38456 -1;38556 -1;39202 -1;39371 -1;29123 -1;29833 -1;33396 -1;33\
    696 -1;37253 -1;37398 -1;39450 -1;39632 -1;40963 -1;41017 -1;41199 -1;41290 -1;41560 -1;41\
    609 -1;41701 -1;41806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09866 B11904.82;19537 B11904.131;20285 B11904.85;21107 B11904.116;21197 B11904.86;28324 B11904\
    .132;28789 B11904.89;31419 B11904.118;31552 B11904.90;32166 B11904.133;32381 B11904.93;33344 B\
    11904.120;33608 B11904.94;38456 B11904.134;38556 B11904.97;39202 B11904.122;39371 B11904.98;29\
    123 B11904.135;29833 B11904.152;33396 B11904.124;33696 B11904.102;37253 B11904.136;37398 B1190\
    4.146;39450 B11904.126;39632 B11904.106;40963 B11904.148;41017 B11904.109;41199 B11904.128;412\
    90 B11904.110;41560 B11904.138;41609 B11904.113;41701 B11904.130;41806 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-993291) 67108864, degreeTerms% "09862 1;09\
    865 -1;22230 -1;24933 -1;27745 -1;28722 -1;28324 -1;28789 -1;31419 -1;31552 -1;23692 -1;32\
    712 -1;33175 -1;37140 -1;38456 -1;38556 -1;39202 -1;39371 -1;28661 -1;34963 -1;38507 -1;38\
    624 -1;37253 -1;37398 -1;39450 -1;39632 -1;33522 -1;39271 -1;40376 -1;41513 -1;41560 -1;41\
    609 -1;41701 -1;41806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09865 B11904.82;22230 B11904.139;24933 B11904.87;27745 B11904.117;28722 B11904.88;28324 B11904\
    .132;28789 B11904.89;31419 B11904.118;31552 B11904.90;23692 B11904.140;32712 B11904.95;33175 B\
    11904.121;37140 B11904.96;38456 B11904.134;38556 B11904.97;39202 B11904.122;39371 B11904.98;28\
    661 B11904.141;34963 B11904.103;38507 B11904.125;38624 B11904.104;37253 B11904.136;37398 B1190\
    4.146;39450 B11904.126;39632 B11904.106;33522 B11904.142;39271 B11904.111;40376 B11904.129;415\
    13 B11904.112;41560 B11904.138;41609 B11904.113;41701 B11904.130;41806 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2553465) 67108864, degreeTerms% "09862 1;0\
    9864 -1;22712 -1;27557 -1;27850 -1;29766 -1;32166 -1;32381 -1;33344 -1;33608 -1;23692 -1;3\
    2712 -1;33175 -1;37140 -1;38456 -1;38556 -1;39202 -1;39371 -1;31378 -1;38799 -1;39127 -1;4\
    0924 -1;40963 -1;41017 -1;41199 -1;41290 -1;33522 -1;39271 -1;40376 -1;41513 -1;41560 -1;4\
    1609 -1;41701 -1;41806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09864 B11904.82;22712 B11904.143;27557 B11904.91;27850 B11904.119;29766 B11904.92;32166 B11904\
    .133;32381 B11904.93;33344 B11904.120;33608 B11904.94;23692 B11904.140;32712 B11904.95;33175 B\
    11904.121;37140 B11904.96;38456 B11904.134;38556 B11904.97;39202 B11904.122;39371 B11904.98;31\
    378 B11904.144;38799 B11904.147;39127 B11904.127;40924 B11904.108;40963 B11904.148;41017 B1190\
    4.109;41199 B11904.128;41290 B11904.110;33522 B11904.142;39271 B11904.111;40376 B11904.129;415\
    13 B11904.112;41560 B11904.138;41609 B11904.113;41701 B11904.130;41806 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1114403) 33554432, degreeTerms% "09862 1;0\
    9863 -1;26007 -1;27647 -1;32230 -1;32438 -1;29123 -1;29833 -1;33396 -1;33696 -1;28661 -1;3\
    4963 -1;38507 -1;38624 -1;37253 -1;37398 -1;39450 -1;39632 -1;31378 -1;38799 -1;39127 -1;4\
    0924 -1;40963 -1;41017 -1;41199 -1;41290 -1;33522 -1;39271 -1;40376 -1;41513 -1;41560 -1;4\
    1609 -1;41701 -1;41806 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09863 B11904.82;26007 B11904.145;27647 B11904.99;32230 B11904.123;32438 B11904.100;29123 B1190\
    4.135;29833 B11904.152;33396 B11904.124;33696 B11904.102;28661 B11904.141;34963 B11904.103;385\
    07 B11904.125;38624 B11904.104;37253 B11904.136;37398 B11904.146;39450 B11904.126;39632 B11904\
    .106;31378 B11904.144;38799 B11904.147;39127 B11904.127;40924 B11904.108;40963 B11904.148;4101\
    7 B11904.109;41199 B11904.128;41290 B11904.110;33522 B11904.142;39271 B11904.111;40376 B11904.\
    129;41513 B11904.112;41560 B11904.138;41609 B11904.113;41701 B11904.130;41806 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (7079) 67108864, degreeTerms% "09869 1;0987\
    5 -1;18309 -1;20246 -1;20284 -1;21198 -1;24934 -1;28723 -1;28788 -1;31553 -1;27575 -1;2977\
    7 -1;32390 -1;33618 -1;32716 -1;37142 -1;38557 -1;39372 -1;27636 -1;32429 -1;29822 -1;3368\
    6 -1;34962 -1;38623 -1;37395 -1;39631 -1;38802 -1;40925 -1;41016 -1;41291 -1;39274 -1;4151\
    4 -1;41608 -1;41807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09875 B11904.82;18309 B11904.83;20246 B11904.84;20284 B11904.85;21198 B11904.86;24934 B11904.8\
    7;28723 B11904.88;28788 B11904.89;31553 B11904.90;27575 B11904.91;29777 B11904.92;32390 B11904\
    .93;33618 B11904.94;32716 B11904.95;37142 B11904.96;38557 B11904.97;39372 B11904.98;27636 B119\
    04.99;32429 B11904.100;29822 B11904.152;33686 B11904.102;34962 B11904.103;38623 B11904.104;373\
    95 B11904.146;39631 B11904.106;38802 B11904.147;40925 B11904.153;41016 B11904.109;41291 B11904\
    .110;39274 B11904.111;41514 B11904.112;41608 B11904.113;41807 B11904.114"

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

end EN.Certificate.ReplayDegreeRows.Rows11984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12000


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-352531) 33554432, degreeTerms% "09869 1;09874 -\
    1;19085 -1;20246 -1;21108 -1;21198 -1;27746 -1;28723 -1;31420 -1;31553 -1;27863 -1;29777 -1;33\
    354 -1;33618 -1;33181 -1;37142 -1;39203 -1;39372 -1;32221 -1;32429 -1;33386 -1;33686 -1;38506 \
    -1;38623 -1;39449 -1;39631 -1;39166 -1;40925 -1;41200 -1;41291 -1;40382 -1;41514 -1;41702 -1;4\
    1807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09874 B11904.82;19085 B11904.115;20246 B11904.84;21108 B11904.116;21198 B11904.86;27746 B11904\
    .117;28723 B11904.88;31420 B11904.118;31553 B11904.90;27863 B11904.119;29777 B11904.92;33354 B\
    11904.120;33618 B11904.94;33181 B11904.121;37142 B11904.96;39203 B11904.122;39372 B11904.98;32\
    221 B11904.123;32429 B11904.100;33386 B11904.124;33686 B11904.102;38506 B11904.125;38623 B1190\
    4.104;39449 B11904.126;39631 B11904.106;39166 B11904.127;40925 B11904.153;41200 B11904.128;412\
    91 B11904.110;40382 B11904.129;41514 B11904.112;41702 B11904.130;41807 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-350209) 16777216, degreeTerms% "09869 1;09873 -\
    1;19536 -1;20284 -1;21108 -1;21198 -1;28323 -1;28788 -1;31420 -1;31553 -1;32175 -1;32390 -1;33\
    354 -1;33618 -1;38457 -1;38557 -1;39203 -1;39372 -1;29111 -1;29822 -1;33386 -1;33686 -1;37251 \
    -1;37395 -1;39449 -1;39631 -1;40962 -1;41016 -1;41200 -1;41291 -1;41559 -1;41608 -1;41702 -1;4\
    1807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09873 B11904.82;19536 B11904.131;20284 B11904.85;21108 B11904.116;21198 B11904.86;28323 B11904\
    .132;28788 B11904.89;31420 B11904.118;31553 B11904.90;32175 B11904.133;32390 B11904.93;33354 B\
    11904.120;33618 B11904.94;38457 B11904.134;38557 B11904.97;39203 B11904.122;39372 B11904.98;29\
    111 B11904.135;29822 B11904.152;33386 B11904.124;33686 B11904.102;37251 B11904.136;37395 B1190\
    4.146;39449 B11904.126;39631 B11904.106;40962 B11904.137;41016 B11904.109;41200 B11904.128;412\
    91 B11904.110;41559 B11904.138;41608 B11904.113;41702 B11904.130;41807 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1146193) 33554432, degreeTerms% "09869 1;09\
    872 -1;22233 -1;24934 -1;27746 -1;28723 -1;28323 -1;28788 -1;31420 -1;31553 -1;23695 -1;32\
    716 -1;33181 -1;37142 -1;38457 -1;38557 -1;39203 -1;39372 -1;28658 -1;34962 -1;38506 -1;38\
    623 -1;37251 -1;37395 -1;39449 -1;39631 -1;33525 -1;39274 -1;40382 -1;41514 -1;41559 -1;41\
    608 -1;41702 -1;41807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09872 B11904.82;22233 B11904.139;24934 B11904.87;27746 B11904.117;28723 B11904.88;28323 B11904\
    .132;28788 B11904.89;31420 B11904.118;31553 B11904.90;23695 B11904.140;32716 B11904.95;33181 B\
    11904.121;37142 B11904.96;38457 B11904.134;38557 B11904.97;39203 B11904.122;39372 B11904.98;28\
    658 B11904.141;34962 B11904.103;38506 B11904.125;38623 B11904.104;37251 B11904.136;37395 B1190\
    4.146;39449 B11904.126;39631 B11904.106;33525 B11904.142;39274 B11904.111;40382 B11904.129;415\
    14 B11904.112;41559 B11904.138;41608 B11904.113;41702 B11904.130;41807 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2455621) 67108864, degreeTerms% "09869 1;09\
    871 -1;22737 -1;27575 -1;27863 -1;29777 -1;32175 -1;32390 -1;33354 -1;33618 -1;23695 -1;32\
    716 -1;33181 -1;37142 -1;38457 -1;38557 -1;39203 -1;39372 -1;31394 -1;38802 -1;39166 -1;40\
    925 -1;40962 -1;41016 -1;41200 -1;41291 -1;33525 -1;39274 -1;40382 -1;41514 -1;41559 -1;41\
    608 -1;41702 -1;41807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09871 B11904.82;22737 B11904.143;27575 B11904.91;27863 B11904.119;29777 B11904.92;32175 B11904\
    .133;32390 B11904.93;33354 B11904.120;33618 B11904.94;23695 B11904.140;32716 B11904.95;33181 B\
    11904.121;37142 B11904.96;38457 B11904.134;38557 B11904.97;39203 B11904.122;39372 B11904.98;31\
    394 B11904.144;38802 B11904.147;39166 B11904.127;40925 B11904.153;40962 B11904.137;41016 B1190\
    4.109;41200 B11904.128;41291 B11904.110;33525 B11904.142;39274 B11904.111;40382 B11904.129;415\
    14 B11904.112;41559 B11904.138;41608 B11904.113;41702 B11904.130;41807 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3761363) 67108864, degreeTerms% "09869 1;09\
    870 -1;25985 -1;27636 -1;32221 -1;32429 -1;29111 -1;29822 -1;33386 -1;33686 -1;28658 -1;34\
    962 -1;38506 -1;38623 -1;37251 -1;37395 -1;39449 -1;39631 -1;31394 -1;38802 -1;39166 -1;40\
    925 -1;40962 -1;41016 -1;41200 -1;41291 -1;33525 -1;39274 -1;40382 -1;41514 -1;41559 -1;41\
    608 -1;41702 -1;41807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09870 B11904.82;25985 B11904.145;27636 B11904.99;32221 B11904.123;32429 B11904.100;29111 B1190\
    4.135;29822 B11904.152;33386 B11904.124;33686 B11904.102;28658 B11904.141;34962 B11904.103;385\
    06 B11904.125;38623 B11904.104;37251 B11904.136;37395 B11904.146;39449 B11904.126;39631 B11904\
    .106;31394 B11904.144;38802 B11904.147;39166 B11904.127;40925 B11904.153;40962 B11904.137;4101\
    6 B11904.109;41200 B11904.128;41291 B11904.110;33525 B11904.142;39274 B11904.111;40382 B11904.\
    129;41514 B11904.112;41559 B11904.138;41608 B11904.113;41702 B11904.130;41807 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (48369) 33554432, degreeTerms% "09876 1;0988\
    2 -1;18311 -1;20247 -1;20288 -1;21199 -1;24936 -1;28724 -1;28793 -1;31554 -1;27579 -1;2977\
    8 -1;32391 -1;33620 -1;32709 -1;37143 -1;38558 -1;39374 -1;27653 -1;32442 -1;29839 -1;3370\
    2 -1;34966 -1;38628 -1;37403 -1;39639 -1;38797 -1;40929 -1;41023 -1;41296 -1;39269 -1;4151\
    8 -1;41615 -1;41808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09882 B11904.82;18311 B11904.83;20247 B11904.84;20288 B11904.85;21199 B11904.86;24936 B11904.8\
    7;28724 B11904.88;28793 B11904.89;31554 B11904.90;27579 B11904.91;29778 B11904.92;32391 B11904\
    .93;33620 B11904.94;32709 B11904.95;37143 B11904.96;38558 B11904.97;39374 B11904.98;27653 B119\
    04.99;32442 B11904.100;29839 B11904.152;33702 B11904.102;34966 B11904.103;38628 B11904.104;374\
    03 B11904.146;39639 B11904.106;38797 B11904.147;40929 B11904.153;41023 B11904.109;41296 B11904\
    .110;39269 B11904.111;41518 B11904.112;41615 B11904.113;41808 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2536817) 67108864, degreeTerms% "09876 1;09\
    881 -1;19065 -1;20247 -1;21109 -1;21199 -1;27730 -1;28724 -1;31421 -1;31554 -1;27829 -1;29\
    778 -1;33355 -1;33620 -1;33162 -1;37143 -1;39205 -1;39374 -1;32235 -1;32442 -1;33402 -1;33\
    702 -1;38495 -1;38628 -1;39457 -1;39639 -1;39154 -1;40929 -1;41205 -1;41296 -1;40366 -1;41\
    518 -1;41703 -1;41808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09881 B11904.82;19065 B11904.115;20247 B11904.84;21109 B11904.116;21199 B11904.86;27730 B11904\
    .154;28724 B11904.88;31421 B11904.118;31554 B11904.90;27829 B11904.119;29778 B11904.92;33355 B\
    11904.120;33620 B11904.94;33162 B11904.121;37143 B11904.96;39205 B11904.122;39374 B11904.98;32\
    235 B11904.123;32442 B11904.100;33402 B11904.124;33702 B11904.102;38495 B11904.155;38628 B1190\
    4.104;39457 B11904.126;39639 B11904.106;39154 B11904.127;40929 B11904.153;41205 B11904.128;412\
    96 B11904.110;40366 B11904.129;41518 B11904.112;41703 B11904.130;41808 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1428357) 67108864, degreeTerms% "09876 1;09\
    880 -1;19538 -1;20288 -1;21109 -1;21199 -1;28328 -1;28793 -1;31421 -1;31554 -1;32176 -1;32\
    391 -1;33355 -1;33620 -1;38458 -1;38558 -1;39205 -1;39374 -1;29126 -1;29839 -1;33402 -1;33\
    702 -1;37258 -1;37403 -1;39457 -1;39639 -1;40969 -1;41023 -1;41205 -1;41296 -1;41566 -1;41\
    615 -1;41703 -1;41808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09880 B11904.82;19538 B11904.131;20288 B11904.85;21109 B11904.116;21199 B11904.86;28328 B11904\
    .132;28793 B11904.89;31421 B11904.118;31554 B11904.90;32176 B11904.133;32391 B11904.93;33355 B\
    11904.120;33620 B11904.94;38458 B11904.134;38558 B11904.97;39205 B11904.122;39374 B11904.98;29\
    126 B11904.135;29839 B11904.152;33402 B11904.124;33702 B11904.102;37258 B11904.136;37403 B1190\
    4.146;39457 B11904.126;39639 B11904.106;40969 B11904.148;41023 B11904.109;41205 B11904.128;412\
    96 B11904.110;41566 B11904.138;41615 B11904.113;41703 B11904.130;41808 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1208421) 67108864, degreeTerms% "09876 1;09\
    879 -1;22227 -1;24936 -1;27730 -1;28724 -1;28328 -1;28793 -1;31421 -1;31554 -1;23690 -1;32\
    709 -1;33162 -1;37143 -1;38458 -1;38558 -1;39205 -1;39374 -1;28655 -1;34966 -1;38495 -1;38\
    628 -1;37258 -1;37403 -1;39457 -1;39639 -1;33519 -1;39269 -1;40366 -1;41518 -1;41566 -1;41\
    615 -1;41703 -1;41808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09879 B11904.82;22227 B11904.139;24936 B11904.87;27730 B11904.154;28724 B11904.88;28328 B11904\
    .132;28793 B11904.89;31421 B11904.118;31554 B11904.90;23690 B11904.140;32709 B11904.95;33162 B\
    11904.121;37143 B11904.96;38458 B11904.134;38558 B11904.97;39205 B11904.122;39374 B11904.98;28\
    655 B11904.141;34966 B11904.103;38495 B11904.155;38628 B11904.104;37258 B11904.136;37403 B1190\
    4.146;39457 B11904.126;39639 B11904.106;33519 B11904.142;39269 B11904.111;40366 B11904.129;415\
    18 B11904.112;41566 B11904.138;41615 B11904.113;41703 B11904.130;41808 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-889519) 16777216, degreeTerms% "09876 1;09878 -\
    1;22734 -1;27579 -1;27829 -1;29778 -1;32176 -1;32391 -1;33355 -1;33620 -1;23690 -1;32709 -1;33\
    162 -1;37143 -1;38458 -1;38558 -1;39205 -1;39374 -1;31392 -1;38797 -1;39154 -1;40929 -1;40969 \
    -1;41023 -1;41205 -1;41296 -1;33519 -1;39269 -1;40366 -1;41518 -1;41566 -1;41615 -1;41703 -1;4\
    1808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09878 B11904.82;22734 B11904.143;27579 B11904.91;27829 B11904.119;29778 B11904.92;32176 B11904\
    .133;32391 B11904.93;33355 B11904.120;33620 B11904.94;23690 B11904.140;32709 B11904.95;33162 B\
    11904.121;37143 B11904.96;38458 B11904.134;38558 B11904.97;39205 B11904.122;39374 B11904.98;31\
    392 B11904.144;38797 B11904.147;39154 B11904.127;40929 B11904.153;40969 B11904.148;41023 B1190\
    4.109;41205 B11904.128;41296 B11904.110;33519 B11904.142;39269 B11904.111;40366 B11904.129;415\
    18 B11904.112;41566 B11904.138;41615 B11904.113;41703 B11904.130;41808 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3229811) 67108864, degreeTerms% "09876 1;0\
    9877 -1;26010 -1;27653 -1;32235 -1;32442 -1;29126 -1;29839 -1;33402 -1;33702 -1;28655 -1;3\
    4966 -1;38495 -1;38628 -1;37258 -1;37403 -1;39457 -1;39639 -1;31392 -1;38797 -1;39154 -1;4\
    0929 -1;40969 -1;41023 -1;41205 -1;41296 -1;33519 -1;39269 -1;40366 -1;41518 -1;41566 -1;4\
    1615 -1;41703 -1;41808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09877 B11904.82;26010 B11904.145;27653 B11904.99;32235 B11904.123;32442 B11904.100;29126 B1190\
    4.135;29839 B11904.152;33402 B11904.124;33702 B11904.102;28655 B11904.141;34966 B11904.103;384\
    95 B11904.155;38628 B11904.104;37258 B11904.136;37403 B11904.146;39457 B11904.126;39639 B11904\
    .106;31392 B11904.144;38797 B11904.147;39154 B11904.127;40929 B11904.153;40969 B11904.148;4102\
    3 B11904.109;41205 B11904.128;41296 B11904.110;33519 B11904.142;39269 B11904.111;40366 B11904.\
    129;41518 B11904.112;41566 B11904.138;41615 B11904.113;41703 B11904.130;41808 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (59949) 67108864, degreeTerms% "09883 1;0988\
    9 -1;18312 -1;20248 -1;20289 -1;21201 -1;24939 -1;28726 -1;28794 -1;31556 -1;27580 -1;2978\
    0 -1;32392 -1;33621 -1;32718 -1;37145 -1;38559 -1;39375 -1;27649 -1;32441 -1;29837 -1;3370\
    1 -1;34967 -1;38629 -1;37405 -1;39640 -1;38806 -1;40930 -1;41024 -1;41297 -1;39278 -1;4151\
    9 -1;41616 -1;41809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09889 B11904.82;18312 B11904.83;20248 B11904.84;20289 B11904.85;21201 B11904.86;24939 B11904.8\
    7;28726 B11904.88;28794 B11904.89;31556 B11904.90;27580 B11904.91;29780 B11904.92;32392 B11904\
    .93;33621 B11904.94;32718 B11904.95;37145 B11904.96;38559 B11904.97;39375 B11904.98;27649 B119\
    04.99;32441 B11904.100;29837 B11904.152;33701 B11904.102;34967 B11904.103;38629 B11904.104;374\
    05 B11904.146;39640 B11904.106;38806 B11904.147;40930 B11904.153;41024 B11904.109;41297 B11904\
    .110;39278 B11904.111;41519 B11904.112;41616 B11904.113;41809 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1746313) 33554432, degreeTerms% "09883 1;0\
    9888 -1;19072 -1;20248 -1;21111 -1;21201 -1;27738 -1;28726 -1;31423 -1;31556 -1;27837 -1;2\
    9780 -1;33356 -1;33621 -1;33179 -1;37145 -1;39206 -1;39375 -1;32233 -1;32441 -1;33401 -1;3\
    3701 -1;38509 -1;38629 -1;39458 -1;39640 -1;39163 -1;40930 -1;41206 -1;41297 -1;40379 -1;4\
    1519 -1;41704 -1;41809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09888 B11904.82;19072 B11904.115;20248 B11904.84;21111 B11904.116;21201 B11904.86;27738 B11904\
    .154;28726 B11904.88;31423 B11904.118;31556 B11904.90;27837 B11904.119;29780 B11904.92;33356 B\
    11904.120;33621 B11904.94;33179 B11904.121;37145 B11904.96;39206 B11904.122;39375 B11904.98;32\
    233 B11904.123;32441 B11904.100;33401 B11904.124;33701 B11904.102;38509 B11904.155;38629 B1190\
    4.104;39458 B11904.126;39640 B11904.106;39163 B11904.127;40930 B11904.153;41206 B11904.128;412\
    97 B11904.110;40379 B11904.129;41519 B11904.112;41704 B11904.130;41809 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-842477) 33554432, degreeTerms% "09883 1;09\
    887 -1;19539 -1;20289 -1;21111 -1;21201 -1;28329 -1;28794 -1;31423 -1;31556 -1;32177 -1;32\
    392 -1;33356 -1;33621 -1;38459 -1;38559 -1;39206 -1;39375 -1;29124 -1;29837 -1;33401 -1;33\
    701 -1;37260 -1;37405 -1;39458 -1;39640 -1;40970 -1;41024 -1;41206 -1;41297 -1;41567 -1;41\
    616 -1;41704 -1;41809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09887 B11904.82;19539 B11904.131;20289 B11904.85;21111 B11904.116;21201 B11904.86;28329 B11904\
    .132;28794 B11904.89;31423 B11904.118;31556 B11904.90;32177 B11904.133;32392 B11904.93;33356 B\
    11904.120;33621 B11904.94;38459 B11904.134;38559 B11904.97;39206 B11904.122;39375 B11904.98;29\
    124 B11904.135;29837 B11904.152;33401 B11904.124;33701 B11904.102;37260 B11904.136;37405 B1190\
    4.146;39458 B11904.126;39640 B11904.106;40970 B11904.148;41024 B11904.109;41206 B11904.128;412\
    97 B11904.110;41567 B11904.138;41616 B11904.113;41704 B11904.130;41809 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1056073) 16777216, degreeTerms% "09883 1;0\
    9886 -1;22234 -1;24939 -1;27738 -1;28726 -1;28329 -1;28794 -1;31423 -1;31556 -1;23696 -1;3\
    2718 -1;33179 -1;37145 -1;38459 -1;38559 -1;39206 -1;39375 -1;28659 -1;34967 -1;38509 -1;3\
    8629 -1;37260 -1;37405 -1;39458 -1;39640 -1;33526 -1;39278 -1;40379 -1;41519 -1;41567 -1;4\
    1616 -1;41704 -1;41809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09886 B11904.82;22234 B11904.139;24939 B11904.87;27738 B11904.154;28726 B11904.88;28329 B11904\
    .132;28794 B11904.89;31423 B11904.118;31556 B11904.90;23696 B11904.140;32718 B11904.95;33179 B\
    11904.121;37145 B11904.96;38459 B11904.134;38559 B11904.97;39206 B11904.122;39375 B11904.98;28\
    659 B11904.141;34967 B11904.103;38509 B11904.155;38629 B11904.104;37260 B11904.136;37405 B1190\
    4.146;39458 B11904.126;39640 B11904.106;33526 B11904.142;39278 B11904.111;40379 B11904.129;415\
    19 B11904.112;41567 B11904.138;41616 B11904.113;41704 B11904.130;41809 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-634789) 33554432, degreeTerms% "09883 1;09\
    885 -1;22738 -1;27580 -1;27837 -1;29780 -1;32177 -1;32392 -1;33356 -1;33621 -1;23696 -1;32\
    718 -1;33179 -1;37145 -1;38459 -1;38559 -1;39206 -1;39375 -1;31395 -1;38806 -1;39163 -1;40\
    930 -1;40970 -1;41024 -1;41206 -1;41297 -1;33526 -1;39278 -1;40379 -1;41519 -1;41567 -1;41\
    616 -1;41704 -1;41809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09885 B11904.82;22738 B11904.143;27580 B11904.91;27837 B11904.119;29780 B11904.92;32177 B11904\
    .133;32392 B11904.93;33356 B11904.120;33621 B11904.94;23696 B11904.140;32718 B11904.95;33179 B\
    11904.121;37145 B11904.96;38459 B11904.134;38559 B11904.97;39206 B11904.122;39375 B11904.98;31\
    395 B11904.144;38806 B11904.147;39163 B11904.127;40930 B11904.153;40970 B11904.148;41024 B1190\
    4.109;41206 B11904.128;41297 B11904.110;33526 B11904.142;39278 B11904.111;40379 B11904.129;415\
    19 B11904.112;41567 B11904.138;41616 B11904.113;41704 B11904.130;41809 B11904.114"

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

end EN.Certificate.ReplayDegreeRows.Rows12000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12016


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1154183) 67108864, degreeTerms% "09883 1;09\
    884 -1;25993 -1;27649 -1;32233 -1;32441 -1;29124 -1;29837 -1;33401 -1;33701 -1;28659 -1;34\
    967 -1;38509 -1;38629 -1;37260 -1;37405 -1;39458 -1;39640 -1;31395 -1;38806 -1;39163 -1;40\
    930 -1;40970 -1;41024 -1;41206 -1;41297 -1;33526 -1;39278 -1;40379 -1;41519 -1;41567 -1;41\
    616 -1;41704 -1;41809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09884 B11904.82;25993 B11904.145;27649 B11904.99;32233 B11904.123;32441 B11904.100;29124 B1190\
    4.135;29837 B11904.152;33401 B11904.124;33701 B11904.102;28659 B11904.141;34967 B11904.103;385\
    09 B11904.155;38629 B11904.104;37260 B11904.136;37405 B11904.146;39458 B11904.126;39640 B11904\
    .106;31395 B11904.144;38806 B11904.147;39163 B11904.127;40930 B11904.153;40970 B11904.148;4102\
    4 B11904.109;41206 B11904.128;41297 B11904.110;33526 B11904.142;39278 B11904.111;40379 B11904.\
    129;41519 B11904.112;41567 B11904.138;41616 B11904.113;41704 B11904.130;41809 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2089585) 67108864, degreeTerms% "09890 1;09\
    896 -1;18313 -1;20249 -1;20286 -1;21202 -1;24937 -1;28727 -1;28790 -1;31557 -1;27581 -1;29\
    783 -1;32394 -1;33624 -1;32711 -1;37147 -1;38563 -1;39379 -1;27651 -1;32439 -1;29834 -1;33\
    698 -1;34965 -1;38625 -1;37399 -1;39634 -1;38798 -1;40931 -1;41021 -1;41298 -1;39270 -1;41\
    520 -1;41613 -1;41810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09896 B11904.82;18313 B11904.83;20249 B11904.84;20286 B11904.85;21202 B11904.86;24937 B11904.8\
    7;28727 B11904.88;28790 B11904.89;31557 B11904.90;27581 B11904.91;29783 B11904.92;32394 B11904\
    .93;33624 B11904.94;32711 B11904.95;37147 B11904.96;38563 B11904.97;39379 B11904.98;27651 B119\
    04.99;32439 B11904.100;29834 B11904.152;33698 B11904.102;34965 B11904.103;38625 B11904.104;373\
    99 B11904.146;39634 B11904.106;38798 B11904.147;40931 B11904.153;41021 B11904.109;41298 B11904\
    .110;39270 B11904.111;41520 B11904.112;41613 B11904.113;41810 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-231131) 33554432, degreeTerms% "09890 1;09895 -\
    1;19086 -1;20249 -1;21112 -1;21202 -1;27745 -1;28727 -1;31424 -1;31557 -1;27864 -1;29783 -1;33\
    359 -1;33624 -1;33174 -1;37147 -1;39210 -1;39379 -1;32231 -1;32439 -1;33398 -1;33698 -1;38507 \
    -1;38625 -1;39452 -1;39634 -1;39162 -1;40931 -1;41207 -1;41298 -1;40375 -1;41520 -1;41705 -1;4\
    1810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09895 B11904.82;19086 B11904.115;20249 B11904.84;21112 B11904.116;21202 B11904.86;27745 B11904\
    .154;28727 B11904.88;31424 B11904.118;31557 B11904.90;27864 B11904.119;29783 B11904.92;33359 B\
    11904.120;33624 B11904.94;33174 B11904.121;37147 B11904.96;39210 B11904.122;39379 B11904.98;32\
    231 B11904.123;32439 B11904.100;33398 B11904.124;33698 B11904.102;38507 B11904.155;38625 B1190\
    4.104;39452 B11904.126;39634 B11904.106;39162 B11904.127;40931 B11904.153;41207 B11904.128;412\
    98 B11904.110;40375 B11904.129;41520 B11904.112;41705 B11904.130;41810 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1104947) 33554432, degreeTerms% "09890 1;09\
    894 -1;19509 -1;20286 -1;21112 -1;21202 -1;28325 -1;28790 -1;31424 -1;31557 -1;32180 -1;32\
    394 -1;33359 -1;33624 -1;38461 -1;38563 -1;39210 -1;39379 -1;29087 -1;29834 -1;33398 -1;33\
    698 -1;37254 -1;37399 -1;39452 -1;39634 -1;40967 -1;41021 -1;41207 -1;41298 -1;41564 -1;41\
    613 -1;41705 -1;41810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09894 B11904.82;19509 B11904.131;20286 B11904.85;21112 B11904.116;21202 B11904.86;28325 B11904\
    .132;28790 B11904.89;31424 B11904.118;31557 B11904.90;32180 B11904.133;32394 B11904.93;33359 B\
    11904.120;33624 B11904.94;38461 B11904.134;38563 B11904.97;39210 B11904.122;39379 B11904.98;29\
    087 B11904.135;29834 B11904.152;33398 B11904.124;33698 B11904.102;37254 B11904.136;37399 B1190\
    4.146;39452 B11904.126;39634 B11904.106;40967 B11904.148;41021 B11904.109;41207 B11904.128;412\
    98 B11904.110;41564 B11904.138;41613 B11904.113;41705 B11904.130;41810 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-15537) 16777216, degreeTerms% "09890 1;0989\
    3 -1;22228 -1;24937 -1;27745 -1;28727 -1;28325 -1;28790 -1;31424 -1;31557 -1;23691 -1;3271\
    1 -1;33174 -1;37147 -1;38461 -1;38563 -1;39210 -1;39379 -1;28656 -1;34965 -1;38507 -1;3862\
    5 -1;37254 -1;37399 -1;39452 -1;39634 -1;33521 -1;39270 -1;40375 -1;41520 -1;41564 -1;4161\
    3 -1;41705 -1;41810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09893 B11904.82;22228 B11904.139;24937 B11904.87;27745 B11904.154;28727 B11904.88;28325 B11904\
    .132;28790 B11904.89;31424 B11904.118;31557 B11904.90;23691 B11904.140;32711 B11904.95;33174 B\
    11904.121;37147 B11904.96;38461 B11904.134;38563 B11904.97;39210 B11904.122;39379 B11904.98;28\
    656 B11904.141;34965 B11904.103;38507 B11904.155;38625 B11904.104;37254 B11904.136;37399 B1190\
    4.146;39452 B11904.126;39634 B11904.106;33521 B11904.142;39270 B11904.111;40375 B11904.129;415\
    20 B11904.112;41564 B11904.138;41613 B11904.113;41705 B11904.130;41810 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5198525) 67108864, degreeTerms% "09890 1;09\
    892 -1;22735 -1;27581 -1;27864 -1;29783 -1;32180 -1;32394 -1;33359 -1;33624 -1;23691 -1;32\
    711 -1;33174 -1;37147 -1;38461 -1;38563 -1;39210 -1;39379 -1;31393 -1;38798 -1;39162 -1;40\
    931 -1;40967 -1;41021 -1;41207 -1;41298 -1;33521 -1;39270 -1;40375 -1;41520 -1;41564 -1;41\
    613 -1;41705 -1;41810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09892 B11904.82;22735 B11904.143;27581 B11904.91;27864 B11904.119;29783 B11904.92;32180 B11904\
    .133;32394 B11904.93;33359 B11904.120;33624 B11904.94;23691 B11904.140;32711 B11904.95;33174 B\
    11904.121;37147 B11904.96;38461 B11904.134;38563 B11904.97;39210 B11904.122;39379 B11904.98;31\
    393 B11904.144;38798 B11904.147;39162 B11904.127;40931 B11904.153;40967 B11904.148;41021 B1190\
    4.109;41207 B11904.128;41298 B11904.110;33521 B11904.142;39270 B11904.111;40375 B11904.129;415\
    20 B11904.112;41564 B11904.138;41613 B11904.113;41705 B11904.130;41810 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-642987) 33554432, degreeTerms% "09890 1;09891 -\
    1;26009 -1;27651 -1;32231 -1;32439 -1;29087 -1;29834 -1;33398 -1;33698 -1;28656 -1;34965 -1;38\
    507 -1;38625 -1;37254 -1;37399 -1;39452 -1;39634 -1;31393 -1;38798 -1;39162 -1;40931 -1;40967 \
    -1;41021 -1;41207 -1;41298 -1;33521 -1;39270 -1;40375 -1;41520 -1;41564 -1;41613 -1;41705 -1;4\
    1810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09891 B11904.82;26009 B11904.145;27651 B11904.99;32231 B11904.123;32439 B11904.100;29087 B1190\
    4.135;29834 B11904.152;33398 B11904.124;33698 B11904.102;28656 B11904.141;34965 B11904.103;385\
    07 B11904.155;38625 B11904.104;37254 B11904.136;37399 B11904.146;39452 B11904.126;39634 B11904\
    .106;31393 B11904.144;38798 B11904.147;39162 B11904.127;40931 B11904.153;40967 B11904.148;4102\
    1 B11904.109;41207 B11904.128;41298 B11904.110;33521 B11904.142;39270 B11904.111;40375 B11904.\
    129;41520 B11904.112;41564 B11904.138;41613 B11904.113;41705 B11904.130;41810 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1096065) 33554432, degreeTerms% "09897 1;09\
    903 -1;18314 -1;20250 -1;20287 -1;21204 -1;24940 -1;28728 -1;28792 -1;31559 -1;27577 -1;29\
    781 -1;32393 -1;33623 -1;32714 -1;37149 -1;38564 -1;39380 -1;27652 -1;32440 -1;29836 -1;33\
    699 -1;34968 -1;38626 -1;37401 -1;39635 -1;38801 -1;40932 -1;41022 -1;41299 -1;39273 -1;41\
    521 -1;41614 -1;41811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09903 B11904.82;18314 B11904.83;20250 B11904.84;20287 B11904.85;21204 B11904.86;24940 B11904.8\
    7;28728 B11904.88;28792 B11904.89;31559 B11904.90;27577 B11904.91;29781 B11904.92;32393 B11904\
    .93;33623 B11904.94;32714 B11904.95;37149 B11904.96;38564 B11904.97;39380 B11904.98;27652 B119\
    04.99;32440 B11904.100;29836 B11904.152;33699 B11904.102;34968 B11904.103;38626 B11904.104;374\
    01 B11904.146;39635 B11904.106;38801 B11904.147;40932 B11904.153;41022 B11904.109;41299 B11904\
    .110;39273 B11904.111;41521 B11904.112;41614 B11904.113;41811 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-875723) 16777216, degreeTerms% "09897 1;09902 -\
    1;19087 -1;20250 -1;21114 -1;21204 -1;27747 -1;28728 -1;31426 -1;31559 -1;27855 -1;29781 -1;33\
    358 -1;33623 -1;33177 -1;37149 -1;39211 -1;39380 -1;32232 -1;32440 -1;33399 -1;33699 -1;38508 \
    -1;38626 -1;39453 -1;39635 -1;39146 -1;40932 -1;41208 -1;41299 -1;40378 -1;41521 -1;41706 -1;4\
    1811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09902 B11904.82;19087 B11904.115;20250 B11904.84;21114 B11904.116;21204 B11904.86;27747 B11904\
    .117;28728 B11904.88;31426 B11904.118;31559 B11904.90;27855 B11904.119;29781 B11904.92;33358 B\
    11904.120;33623 B11904.94;33177 B11904.121;37149 B11904.96;39211 B11904.122;39380 B11904.98;32\
    232 B11904.123;32440 B11904.100;33399 B11904.124;33699 B11904.102;38508 B11904.125;38626 B1190\
    4.104;39453 B11904.126;39635 B11904.106;39146 B11904.127;40932 B11904.153;41208 B11904.128;412\
    99 B11904.110;40378 B11904.129;41521 B11904.112;41706 B11904.130;41811 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-34731) 2097152, degreeTerms% "09897 1;0990\
    1 -1;19517 -1;20287 -1;21114 -1;21204 -1;28327 -1;28792 -1;31426 -1;31559 -1;32178 -1;3239\
    3 -1;33358 -1;33623 -1;38462 -1;38564 -1;39211 -1;39380 -1;29104 -1;29836 -1;33399 -1;3369\
    9 -1;37256 -1;37401 -1;39453 -1;39635 -1;40968 -1;41022 -1;41208 -1;41299 -1;41565 -1;4161\
    4 -1;41706 -1;41811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09901 B11904.82;19517 B11904.131;20287 B11904.85;21114 B11904.116;21204 B11904.86;28327 B11904\
    .132;28792 B11904.89;31426 B11904.118;31559 B11904.90;32178 B11904.133;32393 B11904.93;33358 B\
    11904.120;33623 B11904.94;38462 B11904.134;38564 B11904.97;39211 B11904.122;39380 B11904.98;29\
    104 B11904.135;29836 B11904.152;33399 B11904.124;33699 B11904.102;37256 B11904.136;37401 B1190\
    4.146;39453 B11904.126;39635 B11904.106;40968 B11904.148;41022 B11904.109;41208 B11904.128;412\
    99 B11904.110;41565 B11904.138;41614 B11904.113;41706 B11904.130;41811 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (457337) 33554432, degreeTerms% "09897 1;09900 -\
    1;22231 -1;24940 -1;27747 -1;28728 -1;28327 -1;28792 -1;31426 -1;31559 -1;23693 -1;32714 -1;33\
    177 -1;37149 -1;38462 -1;38564 -1;39211 -1;39380 -1;28662 -1;34968 -1;38508 -1;38626 -1;37256 \
    -1;37401 -1;39453 -1;39635 -1;33524 -1;39273 -1;40378 -1;41521 -1;41565 -1;41614 -1;41706 -1;4\
    1811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09900 B11904.82;22231 B11904.139;24940 B11904.87;27747 B11904.117;28728 B11904.88;28327 B11904\
    .132;28792 B11904.89;31426 B11904.118;31559 B11904.90;23693 B11904.140;32714 B11904.95;33177 B\
    11904.121;37149 B11904.96;38462 B11904.134;38564 B11904.97;39211 B11904.122;39380 B11904.98;28\
    662 B11904.141;34968 B11904.103;38508 B11904.125;38626 B11904.104;37256 B11904.136;37401 B1190\
    4.146;39453 B11904.126;39635 B11904.106;33524 B11904.142;39273 B11904.111;40378 B11904.129;415\
    21 B11904.112;41565 B11904.138;41614 B11904.113;41706 B11904.130;41811 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4120201) 67108864, degreeTerms% "09897 1;0\
    9899 -1;22720 -1;27577 -1;27855 -1;29781 -1;32178 -1;32393 -1;33358 -1;33623 -1;23693 -1;3\
    2714 -1;33177 -1;37149 -1;38462 -1;38564 -1;39211 -1;39380 -1;31387 -1;38801 -1;39146 -1;4\
    0932 -1;40968 -1;41022 -1;41208 -1;41299 -1;33524 -1;39273 -1;40378 -1;41521 -1;41565 -1;4\
    1614 -1;41706 -1;41811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09899 B11904.82;22720 B11904.143;27577 B11904.91;27855 B11904.119;29781 B11904.92;32178 B11904\
    .133;32393 B11904.93;33358 B11904.120;33623 B11904.94;23693 B11904.140;32714 B11904.95;33177 B\
    11904.121;37149 B11904.96;38462 B11904.134;38564 B11904.97;39211 B11904.122;39380 B11904.98;31\
    387 B11904.149;38801 B11904.147;39146 B11904.127;40932 B11904.153;40968 B11904.148;41022 B1190\
    4.109;41208 B11904.128;41299 B11904.110;33524 B11904.142;39273 B11904.111;40378 B11904.129;415\
    21 B11904.112;41565 B11904.138;41614 B11904.113;41706 B11904.130;41811 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-979567) 67108864, degreeTerms% "09897 1;09\
    898 -1;26011 -1;27652 -1;32232 -1;32440 -1;29104 -1;29836 -1;33399 -1;33699 -1;28662 -1;34\
    968 -1;38508 -1;38626 -1;37256 -1;37401 -1;39453 -1;39635 -1;31387 -1;38801 -1;39146 -1;40\
    932 -1;40968 -1;41022 -1;41208 -1;41299 -1;33524 -1;39273 -1;40378 -1;41521 -1;41565 -1;41\
    614 -1;41706 -1;41811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09898 B11904.82;26011 B11904.145;27652 B11904.99;32232 B11904.123;32440 B11904.100;29104 B1190\
    4.135;29836 B11904.152;33399 B11904.124;33699 B11904.102;28662 B11904.141;34968 B11904.103;385\
    08 B11904.125;38626 B11904.104;37256 B11904.136;37401 B11904.146;39453 B11904.126;39635 B11904\
    .106;31387 B11904.149;38801 B11904.147;39146 B11904.127;40932 B11904.153;40968 B11904.148;4102\
    2 B11904.109;41208 B11904.128;41299 B11904.110;33524 B11904.142;39273 B11904.111;40378 B11904.\
    129;41521 B11904.112;41565 B11904.138;41614 B11904.113;41706 B11904.130;41811 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1109815) 67108864, degreeTerms% "09904 1;0\
    9910 -1;18315 -1;20251 -1;20296 -1;21205 -1;24950 -1;28739 -1;28813 -1;31561 -1;27555 -1;2\
    9765 -1;32379 -1;33607 -1;32746 -1;37150 -1;38565 -1;39381 -1;27662 -1;32444 -1;29840 -1;3\
    3704 -1;34976 -1;38637 -1;37416 -1;39651 -1;38796 -1;40923 -1;41034 -1;41300 -1;39309 -1;4\
    1522 -1;41625 -1;41812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09910 B11904.82;18315 B11904.83;20251 B11904.84;20296 B11904.85;21205 B11904.86;24950 B11904.8\
    7;28739 B11904.88;28813 B11904.89;31561 B11904.90;27555 B11904.91;29765 B11904.92;32379 B11904\
    .93;33607 B11904.94;32746 B11904.95;37150 B11904.96;38565 B11904.97;39381 B11904.98;27662 B119\
    04.99;32444 B11904.100;29840 B11904.101;33704 B11904.102;34976 B11904.103;38637 B11904.104;374\
    16 B11904.146;39651 B11904.106;38796 B11904.107;40923 B11904.108;41034 B11904.109;41300 B11904\
    .110;39309 B11904.111;41522 B11904.112;41625 B11904.113;41812 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-787097) 67108864, degreeTerms% "09904 1;09\
    909 -1;19088 -1;20251 -1;21115 -1;21205 -1;27748 -1;28739 -1;31428 -1;31561 -1;27847 -1;29\
    765 -1;33343 -1;33607 -1;33199 -1;37150 -1;39212 -1;39381 -1;32237 -1;32444 -1;33404 -1;33\
    704 -1;38519 -1;38637 -1;39469 -1;39651 -1;39123 -1;40923 -1;41209 -1;41300 -1;40390 -1;41\
    522 -1;41707 -1;41812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09909 B11904.82;19088 B11904.115;20251 B11904.84;21115 B11904.116;21205 B11904.86;27748 B11904\
    .117;28739 B11904.88;31428 B11904.118;31561 B11904.90;27847 B11904.119;29765 B11904.92;33343 B\
    11904.120;33607 B11904.94;33199 B11904.121;37150 B11904.96;39212 B11904.122;39381 B11904.98;32\
    237 B11904.123;32444 B11904.100;33404 B11904.124;33704 B11904.102;38519 B11904.125;38637 B1190\
    4.104;39469 B11904.126;39651 B11904.106;39123 B11904.127;40923 B11904.108;41209 B11904.128;413\
    00 B11904.110;40390 B11904.129;41522 B11904.112;41707 B11904.130;41812 B11904.114"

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
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-498277) 33554432, degreeTerms% "09904 1;09\
    908 -1;19544 -1;20296 -1;21115 -1;21205 -1;28339 -1;28813 -1;31428 -1;31561 -1;32165 -1;32\
    379 -1;33343 -1;33607 -1;38463 -1;38565 -1;39212 -1;39381 -1;29127 -1;29840 -1;33404 -1;33\
    704 -1;37280 -1;37416 -1;39469 -1;39651 -1;40971 -1;41034 -1;41209 -1;41300 -1;41576 -1;41\
    625 -1;41707 -1;41812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09908 B11904.82;19544 B11904.131;20296 B11904.85;21115 B11904.116;21205 B11904.86;28339 B11904\
    .132;28813 B11904.89;31428 B11904.118;31561 B11904.90;32165 B11904.133;32379 B11904.93;33343 B\
    11904.120;33607 B11904.94;38463 B11904.134;38565 B11904.97;39212 B11904.122;39381 B11904.98;29\
    127 B11904.135;29840 B11904.101;33404 B11904.124;33704 B11904.102;37280 B11904.136;37416 B1190\
    4.146;39469 B11904.126;39651 B11904.106;40971 B11904.137;41034 B11904.109;41209 B11904.128;413\
    00 B11904.110;41576 B11904.138;41625 B11904.113;41707 B11904.130;41812 B11904.114"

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

end EN.Certificate.ReplayDegreeRows.Rows12016
end
end
end
