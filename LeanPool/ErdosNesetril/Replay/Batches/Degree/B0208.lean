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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows13248
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P048

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0208 -/
section
/- ENReplay.Batches.Degree.B0208 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13312


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11307 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-362013) 16777216, degreeTerms% "11307 1;11308 -\
    1;34873 -1;35099 -1;35327 -1;35545 -1;35914 -1;36220 -1;36321 -1;36529 -1;39276 -1;41464 -1;41\
    596 -1;41756 -1;42146 -1;42285 -1;42512 -1;42695 -1;39332 -1;41472 -1;41597 -1;41757 -1;42148 \
    -1;42287 -1;42513 -1;42696 -1;42344 -1;42876 -1;42964 -1;43030 -1;43139 -1;43215 -1;43281 -1;4\
    3334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11308 B13248.66;34873 B13248.128;35099 B13248.83;35327 B13248.107;35545 B13248.84;35914 B\
      13248.119;36220 B13248.142;36321 B13248.108;36529 B13248.86;39276 B13248.126;41464 B1324\
      8.144;41596 B13248.109;41756 B13248.88;42146 B13248.120;42285 B13248.89;42512 B13248.110\
      \x3b42695 B13248.90;39332 B13248.129;41472 B13248.131;41597 B13248.111;41757 B13248.92;4\
      2148 B13248.121;42287 B13248.93;42513 B13248.112;42696 B13248.94;42344 B13248.127;42876 \
      B13248.133;42964 B13248.113;43030 B13248.96;43139 B13248.122;43215 B13248.97;43281 B1324\
      8.114;43334 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11314 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-490715) 33554432, degreeTerms% "11314 1;11319 -\
    1;19303 -1;20729 -1;21232 -1;21452 -1;28046 -2;30173 -2;33757 -2;34535 -2;35842 -1;37783 -1;40\
    515 -1;40781 -1;35097 -1;35544 -1;36218 -1;36528 -1;41471 -2;41758 -2;42286 -2;42697 -2;42883 \
    -1;43031 -1;43216 -1;43335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11319 B13248.66;19303 B13248.67;20729 B13248.68;21232 B13248.141;21452 B13248.70;28046 B13248.\
    71;30173 B13248.72;33757 B13248.73;34535 B13248.74;28046 B13248.75;30173 B13248.76;33757 B1324\
    8.77;34535 B13248.78;35842 B13248.79;37783 B13248.80;40515 B13248.81;40781 B13248.82;35097 B13\
    248.83;35544 B13248.84;36218 B13248.142;36528 B13248.86;41471 B13248.130;41758 B13248.88;4228\
    6 B13248.89;42697 B13248.90;41471 B13248.131;41758 B13248.92;42286 B13248.93;42697 B13248.94;4\
    2883 B13248.133;43031 B13248.96;43216 B13248.97;43335 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11314 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-142817) 8388608, degreeTerms% "11314 1;1131\
    8 -1;19791 -1;20729 -1;21335 -1;21452 -1;29328 -2;30173 -2;34162 -2;34535 -2;37589 -1;3778\
    3 -1;40664 -1;40781 -1;35326 -1;35544 -1;36320 -1;36528 -1;41598 -2;41758 -2;42514 -2;4269\
    7 -2;42965 -1;43031 -1;43282 -1;43335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11318 B13248.66;19791 B13248.99;20729 B13248.68;21335 B13248.100;21452 B13248.70;29328 B13248.\
    101;30173 B13248.72;34162 B13248.102;34535 B13248.74;29328 B13248.103;30173 B13248.76;34162 B1\
    3248.104;34535 B13248.78;37589 B13248.105;37783 B13248.80;40664 B13248.106;40781 B13248.82;353\
    26 B13248.107;35544 B13248.84;36320 B13248.108;36528 B13248.86;41598 B13248.109;41758 B13248.8\
    8;42514 B13248.110;42697 B13248.90;41598 B13248.111;41758 B13248.92;42514 B13248.112;42697 B13\
    248.94;42965 B13248.113;43031 B13248.96;43282 B13248.114;43335 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11314 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1147779) 67108864, degreeTerms% "11314 1;11317 \
    -1;20958 -1;21232 -1;21335 -1;21452 -1;33242 -2;33757 -2;34162 -2;34535 -2;40422 -1;40515 -1;4\
    0664 -1;40781 -1;35913 -1;36218 -1;36320 -1;36528 -1;42147 -2;42286 -2;42514 -2;42697 -2;4314\
    0 -1;43216 -1;43282 -1;43335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11317 B13248.66;20958 B13248.115;21232 B13248.141;21335 B13248.100;21452 B13248.70;33242 B1324\
    8.116;33757 B13248.73;34162 B13248.102;34535 B13248.74;33242 B13248.117;33757 B13248.77;34162 \
    B13248.104;34535 B13248.78;40422 B13248.118;40515 B13248.81;40664 B13248.106;40781 B13248.82;3\
    5913 B13248.119;36218 B13248.142;36320 B13248.108;36528 B13248.86;42147 B13248.120;42286 B1324\
    8.89;42514 B13248.110;42697 B13248.90;42147 B13248.121;42286 B13248.93;42514 B13248.112;42697 \
    B13248.94;43140 B13248.122;43216 B13248.97;43282 B13248.114;43335 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11314 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-173201) 33554432, degreeTerms% "11314 1;11316 -\
    1;26704 -1;28046 -1;29328 -1;30173 -1;33242 -1;33757 -1;34162 -1;34535 -1;33872 -1;35842 -1;37\
    589 -1;37783 -1;40422 -1;40515 -1;40664 -1;40781 -1;39314 -1;41471 -1;41598 -1;41758 -1;42147 \
    -1;42286 -1;42514 -1;42697 -1;42376 -1;42883 -1;42965 -1;43031 -1;43140 -1;43216 -1;43282 -1;4\
    3335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11316 B13248.123;26704 B13248.124;28046 B13248.71;29328 B13248.101;30173 B13248.72;33242 B1324\
    8.116;33757 B13248.73;34162 B13248.102;34535 B13248.74;33872 B13248.125;35842 B13248.79;37589 \
    B13248.105;37783 B13248.80;40422 B13248.118;40515 B13248.81;40664 B13248.106;40781 B13248.82;3\
    9314 B13248.126;41471 B13248.130;41598 B13248.109;41758 B13248.88;42147 B13248.120;42286 B1324\
    8.89;42514 B13248.110;42697 B13248.90;42376 B13248.127;42883 B13248.133;42965 B13248.113;4303\
    1 B13248.96;43140 B13248.122;43216 B13248.97;43282 B13248.114;43335 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-173201) 33554432, degreeTerms% "11314 1;11316 -\
    1;26704 -1;28046 -1;29328 -1;30173 -1;33242 -1;33757 -1;34162 -1;34535 -1;33872 -1;35842 -1;37\
    589 -1;37783 -1;40422 -1;40515 -1;40664 -1;40781 -1;39314 -1;41471 -1;41598 -1;41758 -1;42147 \
    -1;42286 -1;42514 -1;42697 -1;42376 -1;42883 -1;42965 -1;43031 -1;43140 -1;43216 -1;43282 -1;4\
    3335 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11314 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-415871) 33554432, degreeTerms% "11314 1;11315 -\
    1;34872 -1;35097 -1;35326 -1;35544 -1;35913 -1;36218 -1;36320 -1;36528 -1;39314 -2;41471 -2;41\
    598 -2;41758 -2;42147 -2;42286 -2;42514 -2;42697 -2;42376 -1;42883 -1;42965 -1;43031 -1;43140 \
    -1;43216 -1;43282 -1;43335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11315 B13248.66;34872 B13248.128;35097 B13248.83;35326 B13248.107;35544 B13248.84;35913 B\
      13248.119;36218 B13248.142;36320 B13248.108;36528 B13248.86;39314 B13248.126;41471 B1324\
      8.130;41598 B13248.109;41758 B13248.88;42147 B13248.120;42286 B13248.89;42514 B13248.110\
      \x3b42697 B13248.90;39314 B13248.129;41471 B13248.131;41598 B13248.111;41758 B13248.92;4\
      2147 B13248.121;42286 B13248.93;42514 B13248.112;42697 B13248.94;42376 B13248.127;42883 \
      B13248.133;42965 B13248.113;43031 B13248.96;43140 B13248.122;43216 B13248.97;43282 B1324\
      8.114;43335 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11320 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (897653) 67108864, degreeTerms% "11320 1;1132\
    6 -1;19305 -1;20730 -1;21236 -1;21453 -1;28047 -1;30174 -1;33758 -1;34536 -1;28048 -1;3017\
    5 -1;33759 -1;34537 -1;35848 -1;37784 -1;40516 -1;40783 -1;35101 -1;35547 -1;36224 -1;3653\
    2 -1;41473 -1;41760 -1;42288 -1;42699 -1;41475 -1;41761 -1;42290 -1;42700 -1;42884 -1;4303\
    3 -1;43220 -1;43339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11326 B13248.66;19305 B13248.67;20730 B13248.68;21236 B13248.141;21453 B13248.70;28047 B13248.\
    71;30174 B13248.72;33758 B13248.73;34536 B13248.74;28048 B13248.75;30175 B13248.76;33759 B1324\
    8.77;34537 B13248.78;35848 B13248.79;37784 B13248.80;40516 B13248.81;40783 B13248.82;35101 B13\
    248.83;35547 B13248.84;36224 B13248.142;36532 B13248.86;41473 B13248.130;41760 B13248.88;4228\
    8 B13248.89;42699 B13248.90;41475 B13248.131;41761 B13248.92;42290 B13248.93;42700 B13248.94;4\
    2884 B13248.95;43033 B13248.96;43220 B13248.97;43339 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11320 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-132491) 33554432, degreeTerms% "11320 1;11325 -\
    1;19772 -1;20730 -1;21313 -1;21453 -1;29286 -1;30174 -1;34121 -1;34536 -1;29296 -1;30175 -1;34\
    142 -1;34537 -1;37582 -1;37784 -1;40666 -1;40783 -1;35318 -1;35547 -1;36311 -1;36532 -1;41600 \
    -1;41760 -1;42516 -1;42699 -1;41601 -1;41761 -1;42517 -1;42700 -1;42967 -1;43033 -1;43286 -1;4\
    3339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11325 B13248.66;19772 B13248.99;20730 B13248.68;21313 B13248.100;21453 B13248.70;29286 B13248.\
    101;30174 B13248.72;34121 B13248.102;34536 B13248.74;29296 B13248.103;30175 B13248.76;34142 B1\
    3248.104;34537 B13248.78;37582 B13248.135;37784 B13248.80;40666 B13248.106;40783 B13248.82;353\
    18 B13248.107;35547 B13248.84;36311 B13248.108;36532 B13248.86;41600 B13248.109;41760 B13248.8\
    8;42516 B13248.110;42699 B13248.90;41601 B13248.111;41761 B13248.92;42517 B13248.112;42700 B13\
    248.94;42967 B13248.113;43033 B13248.96;43286 B13248.114;43339 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11320 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1160789) 67108864, degreeTerms% "11320 1;11324 -\
    1;20959 -1;21236 -1;21313 -1;21453 -1;33243 -1;33758 -1;34121 -1;34536 -1;33244 -1;33759 -1;34\
    142 -1;34537 -1;40423 -1;40516 -1;40666 -1;40783 -1;35916 -1;36224 -1;36311 -1;36532 -1;42149 \
    -1;42288 -1;42516 -1;42699 -1;42151 -1;42290 -1;42517 -1;42700 -1;43144 -1;43220 -1;43286 -1;4\
    3339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11324 B13248.66;20959 B13248.115;21236 B13248.141;21313 B13248.100;21453 B13248.70;33243 B1324\
    8.116;33758 B13248.73;34121 B13248.102;34536 B13248.74;33244 B13248.117;33759 B13248.77;34142 \
    B13248.104;34537 B13248.78;40423 B13248.118;40516 B13248.81;40666 B13248.106;40783 B13248.82;3\
    5916 B13248.119;36224 B13248.142;36311 B13248.108;36532 B13248.86;42149 B13248.120;42288 B1324\
    8.89;42516 B13248.110;42699 B13248.90;42151 B13248.121;42290 B13248.93;42517 B13248.112;42700 \
    B13248.94;43144 B13248.122;43220 B13248.97;43286 B13248.114;43339 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11320 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (140727) 16777216, degreeTerms% "11320 1;11323 -\
    1;26668 -1;28047 -1;29286 -1;30174 -1;33243 -1;33758 -1;34121 -1;34536 -1;33851 -1;35848 -1;37\
    582 -1;37784 -1;40423 -1;40516 -1;40666 -1;40783 -1;39287 -1;41473 -1;41600 -1;41760 -1;42149 \
    -1;42288 -1;42516 -1;42699 -1;42355 -1;42884 -1;42967 -1;43033 -1;43144 -1;43220 -1;43286 -1;4\
    3339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11323 B13248.66;26668 B13248.124;28047 B13248.71;29286 B13248.101;30174 B13248.72;33243 B13248\
    .116;33758 B13248.73;34121 B13248.102;34536 B13248.74;33851 B13248.125;35848 B13248.79;37582 B\
    13248.135;37784 B13248.80;40423 B13248.118;40516 B13248.81;40666 B13248.106;40783 B13248.82;39\
    287 B13248.126;41473 B13248.130;41600 B13248.109;41760 B13248.88;42149 B13248.120;42288 B13248\
    .89;42516 B13248.110;42699 B13248.90;42355 B13248.127;42884 B13248.95;42967 B13248.113;43033 B\
    13248.96;43144 B13248.122;43220 B13248.97;43286 B13248.114;43339 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11320 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (209583) 16777216, degreeTerms% "11320 1;11322 -\
    1;26705 -1;28048 -1;29296 -1;30175 -1;33244 -1;33759 -1;34142 -1;34537 -1;33851 -1;35848 -1;37\
    582 -1;37784 -1;40423 -1;40516 -1;40666 -1;40783 -1;39340 -1;41475 -1;41601 -1;41761 -1;42151 \
    -1;42290 -1;42517 -1;42700 -1;42355 -1;42884 -1;42967 -1;43033 -1;43144 -1;43220 -1;43286 -1;4\
    3339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11322 B13248.66;26705 B13248.134;28048 B13248.75;29296 B13248.103;30175 B13248.76;33244 B13248\
    .117;33759 B13248.77;34142 B13248.104;34537 B13248.78;33851 B13248.125;35848 B13248.79;37582 B\
    13248.135;37784 B13248.80;40423 B13248.118;40516 B13248.81;40666 B13248.106;40783 B13248.82;39\
    340 B13248.129;41475 B13248.131;41601 B13248.111;41761 B13248.92;42151 B13248.121;42290 B13248\
    .93;42517 B13248.112;42700 B13248.94;42355 B13248.127;42884 B13248.95;42967 B13248.113;43033 B\
    13248.96;43144 B13248.122;43220 B13248.97;43286 B13248.114;43339 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11320 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (685125) 33554432, degreeTerms% "11320 1;11321 -\
    1;34875 -1;35101 -1;35318 -1;35547 -1;35916 -1;36224 -1;36311 -1;36532 -1;39287 -1;41473 -1;41\
    600 -1;41760 -1;42149 -1;42288 -1;42516 -1;42699 -1;39340 -1;41475 -1;41601 -1;41761 -1;42151 \
    -1;42290 -1;42517 -1;42700 -1;42355 -1;42884 -1;42967 -1;43033 -1;43144 -1;43220 -1;43286 -1;4\
    3339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11321 B13248.66;34875 B13248.128;35101 B13248.83;35318 B13248.107;35547 B13248.84;35916 B\
      13248.119;36224 B13248.142;36311 B13248.108;36532 B13248.86;39287 B13248.126;41473 B1324\
      8.130;41600 B13248.109;41760 B13248.88;42149 B13248.120;42288 B13248.89;42516 B13248.110\
      \x3b42699 B13248.90;39340 B13248.129;41475 B13248.131;41601 B13248.111;41761 B13248.92;4\
      2151 B13248.121;42290 B13248.93;42517 B13248.112;42700 B13248.94;42355 B13248.127;42884 \
      B13248.95;42967 B13248.113;43033 B13248.96;43144 B13248.122;43220 B13248.97;43286 B13248\
      .114;43339 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11327 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-651639) 67108864, degreeTerms% "11327 1;11332 \
    -1;19306 -1;20731 -1;21237 -1;21454 -1;28049 -2;30177 -2;33760 -2;34538 -2;35851 -1;37786 -1;4\
    0517 -1;40784 -1;35100 -1;35546 -1;36223 -1;36531 -1;41474 -2;41762 -2;42289 -2;42701 -2;4288\
    5 -1;43034 -1;43221 -1;43340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11332 B13248.66;19306 B13248.67;20731 B13248.68;21237 B13248.141;21454 B13248.70;28049 B13248.\
    71;30177 B13248.72;33760 B13248.73;34538 B13248.74;28049 B13248.75;30177 B13248.76;33760 B1324\
    8.77;34538 B13248.78;35851 B13248.79;37786 B13248.80;40517 B13248.81;40784 B13248.82;35100 B13\
    248.83;35546 B13248.84;36223 B13248.142;36531 B13248.86;41474 B13248.130;41762 B13248.88;4228\
    9 B13248.89;42701 B13248.90;41474 B13248.131;41762 B13248.92;42289 B13248.93;42701 B13248.94;4\
    2885 B13248.95;43034 B13248.96;43221 B13248.97;43340 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11327 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (10725) 16777216, degreeTerms% "11327 1;1133\
    1 -1;19780 -1;20731 -1;21328 -1;21454 -1;29313 -2;30177 -2;34151 -2;34538 -2;37591 -1;3778\
    6 -1;40667 -1;40784 -1;35304 -1;35546 -1;36303 -1;36531 -1;41602 -2;41762 -2;42518 -2;4270\
    1 -2;42968 -1;43034 -1;43287 -1;43340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11331 B13248.66;19780 B13248.99;20731 B13248.68;21328 B13248.100;21454 B13248.70;29313 B13248.\
    101;30177 B13248.72;34151 B13248.102;34538 B13248.74;29313 B13248.103;30177 B13248.76;34151 B1\
    3248.104;34538 B13248.78;37591 B13248.105;37786 B13248.80;40667 B13248.106;40784 B13248.82;353\
    04 B13248.107;35546 B13248.84;36303 B13248.108;36531 B13248.86;41602 B13248.109;41762 B13248.8\
    8;42518 B13248.110;42701 B13248.90;41602 B13248.111;41762 B13248.92;42518 B13248.112;42701 B13\
    248.94;42968 B13248.113;43034 B13248.96;43287 B13248.114;43340 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11327 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-744695) 67108864, degreeTerms% "11327 1;11330 \
    -1;20960 -1;21237 -1;21328 -1;21454 -1;33245 -2;33760 -2;34151 -2;34538 -2;40424 -1;40517 -1;4\
    0667 -1;40784 -1;35915 -1;36223 -1;36303 -1;36531 -1;42150 -2;42289 -2;42518 -2;42701 -2;4314\
    5 -1;43221 -1;43287 -1;43340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11330 B13248.66;20960 B13248.115;21237 B13248.141;21328 B13248.100;21454 B13248.70;33245 B1324\
    8.116;33760 B13248.73;34151 B13248.102;34538 B13248.74;33245 B13248.117;33760 B13248.77;34151 \
    B13248.104;34538 B13248.78;40424 B13248.118;40517 B13248.81;40667 B13248.106;40784 B13248.82;3\
    5915 B13248.119;36223 B13248.142;36303 B13248.108;36531 B13248.86;42150 B13248.120;42289 B1324\
    8.89;42518 B13248.110;42701 B13248.90;42150 B13248.121;42289 B13248.93;42518 B13248.112;42701 \
    B13248.94;43145 B13248.122;43221 B13248.97;43287 B13248.114;43340 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13328


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11327 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-379835) 33554432, degreeTerms% "11327 1;11329 -\
    1;26706 -1;28049 -1;29313 -1;30177 -1;33245 -1;33760 -1;34151 -1;34538 -1;33875 -1;35851 -1;37\
    591 -1;37786 -1;40424 -1;40517 -1;40667 -1;40784 -1;39321 -1;41474 -1;41602 -1;41762 -1;42150 \
    -1;42289 -1;42518 -1;42701 -1;42384 -1;42885 -1;42968 -1;43034 -1;43145 -1;43221 -1;43287 -1;4\
    3340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11329 B13248.123;26706 B13248.124;28049 B13248.71;29313 B13248.101;30177 B13248.72;33245 B1324\
    8.116;33760 B13248.73;34151 B13248.102;34538 B13248.74;33875 B13248.125;35851 B13248.79;37591 \
    B13248.105;37786 B13248.80;40424 B13248.118;40517 B13248.81;40667 B13248.106;40784 B13248.82;3\
    9321 B13248.126;41474 B13248.130;41602 B13248.109;41762 B13248.88;42150 B13248.120;42289 B1324\
    8.89;42518 B13248.110;42701 B13248.90;42384 B13248.127;42885 B13248.95;42968 B13248.113;43034 \
    B13248.96;43145 B13248.122;43221 B13248.97;43287 B13248.114;43340 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-379835) 33554432, degreeTerms% "11327 1;11329 -\
    1;26706 -1;28049 -1;29313 -1;30177 -1;33245 -1;33760 -1;34151 -1;34538 -1;33875 -1;35851 -1;37\
    591 -1;37786 -1;40424 -1;40517 -1;40667 -1;40784 -1;39321 -1;41474 -1;41602 -1;41762 -1;42150 \
    -1;42289 -1;42518 -1;42701 -1;42384 -1;42885 -1;42968 -1;43034 -1;43145 -1;43221 -1;43287 -1;4\
    3340 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11327 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-94813) 16777216, degreeTerms% "11327 1;1132\
    8 -1;34874 -1;35100 -1;35304 -1;35546 -1;35915 -1;36223 -1;36303 -1;36531 -1;39321 -2;4147\
    4 -2;41602 -2;41762 -2;42150 -2;42289 -2;42518 -2;42701 -2;42384 -1;42885 -1;42968 -1;4303\
    4 -1;43145 -1;43221 -1;43287 -1;43340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11328 B13248.66;34874 B13248.128;35100 B13248.83;35304 B13248.107;35546 B13248.84;35915 B\
      13248.119;36223 B13248.142;36303 B13248.108;36531 B13248.86;39321 B13248.126;41474 B1324\
      8.130;41602 B13248.109;41762 B13248.88;42150 B13248.120;42289 B13248.89;42518 B13248.110\
      \x3b42701 B13248.90;39321 B13248.129;41474 B13248.131;41602 B13248.111;41762 B13248.92;4\
      2150 B13248.121;42289 B13248.93;42518 B13248.112;42701 B13248.94;42384 B13248.127;42885 \
      B13248.95;42968 B13248.113;43034 B13248.96;43145 B13248.122;43221 B13248.97;43287 B13248\
      .114;43340 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11333 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-896061) 67108864, degreeTerms% "11333 1;11339 -\
    1;19307 -1;20732 -1;21234 -1;21455 -1;28050 -1;30178 -1;33761 -1;34539 -1;28052 -1;30180 -1;33\
    763 -1;34540 -1;35849 -1;37788 -1;40519 -1;40787 -1;35102 -1;35548 -1;36222 -1;36534 -1;41476 \
    -1;41765 -1;42292 -1;42705 -1;41477 -1;41766 -1;42293 -1;42706 -1;42886 -1;43035 -1;43222 -1;4\
    3341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11339 B13248.66;19307 B13248.67;20732 B13248.68;21234 B13248.141;21455 B13248.70;28050 B13248.\
    71;30178 B13248.72;33761 B13248.73;34539 B13248.74;28052 B13248.75;30180 B13248.76;33763 B1324\
    8.77;34540 B13248.78;35849 B13248.79;37788 B13248.80;40519 B13248.81;40787 B13248.82;35102 B13\
    248.83;35548 B13248.84;36222 B13248.142;36534 B13248.86;41476 B13248.130;41765 B13248.88;4229\
    2 B13248.89;42705 B13248.90;41477 B13248.131;41766 B13248.92;42293 B13248.93;42706 B13248.94;4\
    2886 B13248.95;43035 B13248.96;43222 B13248.97;43341 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11333 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (166823) 67108864, degreeTerms% "11333 1;1133\
    8 -1;19792 -1;20732 -1;21336 -1;21455 -1;29329 -1;30178 -1;34163 -1;34539 -1;29331 -1;3018\
    0 -1;34165 -1;34540 -1;37593 -1;37788 -1;40670 -1;40787 -1;35328 -1;35548 -1;36323 -1;3653\
    4 -1;41605 -1;41765 -1;42522 -1;42705 -1;41606 -1;41766 -1;42523 -1;42706 -1;42971 -1;4303\
    5 -1;43288 -1;43341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11338 B13248.66;19792 B13248.99;20732 B13248.68;21336 B13248.100;21455 B13248.70;29329 B13248.\
    101;30178 B13248.72;34163 B13248.102;34539 B13248.74;29331 B13248.103;30180 B13248.76;34165 B1\
    3248.104;34540 B13248.78;37593 B13248.105;37788 B13248.80;40670 B13248.106;40787 B13248.82;353\
    28 B13248.107;35548 B13248.84;36323 B13248.108;36534 B13248.86;41605 B13248.109;41765 B13248.8\
    8;42522 B13248.110;42705 B13248.90;41606 B13248.111;41766 B13248.92;42523 B13248.112;42706 B13\
    248.94;42971 B13248.113;43035 B13248.96;43288 B13248.114;43341 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11333 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (5205) 67108864, degreeTerms% "11333 1;11337 \
    -1;20954 -1;21234 -1;21336 -1;21455 -1;33246 -1;33761 -1;34163 -1;34539 -1;33248 -1;33763 \
    -1;34165 -1;34540 -1;40426 -1;40519 -1;40670 -1;40787 -1;35911 -1;36222 -1;36323 -1;36534 \
    -1;42153 -1;42292 -1;42522 -1;42705 -1;42154 -1;42293 -1;42523 -1;42706 -1;43146 -1;43222 \
    -1;43288 -1;43341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11337 B13248.66;20954 B13248.115;21234 B13248.141;21336 B13248.100;21455 B13248.70;33246 B1324\
    8.116;33761 B13248.73;34163 B13248.102;34539 B13248.74;33248 B13248.117;33763 B13248.77;34165 \
    B13248.104;34540 B13248.78;40426 B13248.118;40519 B13248.81;40670 B13248.106;40787 B13248.82;3\
    5911 B13248.119;36222 B13248.142;36323 B13248.108;36534 B13248.86;42153 B13248.120;42292 B1324\
    8.89;42522 B13248.110;42705 B13248.90;42154 B13248.121;42293 B13248.93;42523 B13248.112;42706 \
    B13248.94;43146 B13248.122;43222 B13248.97;43288 B13248.114;43341 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11333 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (154053) 67108864, degreeTerms% "11333 1;1133\
    6 -1;26677 -1;28050 -1;29329 -1;30178 -1;33246 -1;33761 -1;34163 -1;34539 -1;33859 -1;3584\
    9 -1;37593 -1;37788 -1;40426 -1;40519 -1;40670 -1;40787 -1;39297 -1;41476 -1;41605 -1;4176\
    5 -1;42153 -1;42292 -1;42522 -1;42705 -1;42371 -1;42886 -1;42971 -1;43035 -1;43146 -1;4322\
    2 -1;43288 -1;43341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11336 B13248.66;26677 B13248.124;28050 B13248.71;29329 B13248.101;30178 B13248.72;33246 B13248\
    .116;33761 B13248.73;34163 B13248.102;34539 B13248.74;33859 B13248.125;35849 B13248.79;37593 B\
    13248.105;37788 B13248.80;40426 B13248.118;40519 B13248.81;40670 B13248.106;40787 B13248.82;39\
    297 B13248.126;41476 B13248.130;41605 B13248.109;41765 B13248.88;42153 B13248.120;42292 B13248\
    .89;42522 B13248.110;42705 B13248.90;42371 B13248.127;42886 B13248.95;42971 B13248.113;43035 B\
    13248.96;43146 B13248.122;43222 B13248.97;43288 B13248.114;43341 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11333 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-642129) 67108864, degreeTerms% "11333 1;11335 -\
    1;26707 -1;28052 -1;29331 -1;30180 -1;33248 -1;33763 -1;34165 -1;34540 -1;33859 -1;35849 -1;37\
    593 -1;37788 -1;40426 -1;40519 -1;40670 -1;40787 -1;39341 -1;41477 -1;41606 -1;41766 -1;42154 \
    -1;42293 -1;42523 -1;42706 -1;42371 -1;42886 -1;42971 -1;43035 -1;43146 -1;43222 -1;43288 -1;4\
    3341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11335 B13248.66;26707 B13248.134;28052 B13248.75;29331 B13248.103;30180 B13248.76;33248 B13248\
    .117;33763 B13248.77;34165 B13248.104;34540 B13248.78;33859 B13248.125;35849 B13248.79;37593 B\
    13248.105;37788 B13248.80;40426 B13248.118;40519 B13248.81;40670 B13248.106;40787 B13248.82;39\
    341 B13248.129;41477 B13248.131;41606 B13248.111;41766 B13248.92;42154 B13248.121;42293 B13248\
    .93;42523 B13248.112;42706 B13248.94;42371 B13248.127;42886 B13248.95;42971 B13248.113;43035 B\
    13248.96;43146 B13248.122;43222 B13248.97;43288 B13248.114;43341 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11333 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-7887) 8388608, degreeTerms% "11333 1;11334 \
    -1;34876 -1;35102 -1;35328 -1;35548 -1;35911 -1;36222 -1;36323 -1;36534 -1;39297 -1;41476 \
    -1;41605 -1;41765 -1;42153 -1;42292 -1;42522 -1;42705 -1;39341 -1;41477 -1;41606 -1;41766 \
    -1;42154 -1;42293 -1;42523 -1;42706 -1;42371 -1;42886 -1;42971 -1;43035 -1;43146 -1;43222 \
    -1;43288 -1;43341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11334 B13248.66;34876 B13248.128;35102 B13248.83;35328 B13248.107;35548 B13248.84;35911 B\
      13248.119;36222 B13248.142;36323 B13248.108;36534 B13248.86;39297 B13248.126;41476 B1324\
      8.130;41605 B13248.109;41765 B13248.88;42153 B13248.120;42292 B13248.89;42522 B13248.110\
      \x3b42705 B13248.90;39341 B13248.129;41477 B13248.131;41606 B13248.111;41766 B13248.92;4\
      2154 B13248.121;42293 B13248.93;42523 B13248.112;42706 B13248.94;42371 B13248.127;42886 \
      B13248.95;42971 B13248.113;43035 B13248.96;43146 B13248.122;43222 B13248.97;43288 B13248\
      .114;43341 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11340 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-29763) 1048576, degreeTerms% "11340 1;1134\
    6 -1;19308 -1;20733 -1;21238 -1;21456 -1;28031 -1;30158 -1;33765 -1;34542 -1;28043 -1;3018\
    1 -1;33786 -1;34554 -1;35825 -1;37761 -1;40521 -1;40788 -1;35117 -1;35558 -1;36234 -1;3655\
    3 -1;41461 -1;41767 -1;42296 -1;42707 -1;41469 -1;41778 -1;42303 -1;42719 -1;42872 -1;4303\
    6 -1;43223 -1;43342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11346 B13248.66;19308 B13248.67;20733 B13248.68;21238 B13248.69;21456 B13248.70;28031 B13248.1\
    43;30158 B13248.72;33765 B13248.73;34542 B13248.74;28043 B13248.145;30181 B13248.76;33786 B132\
    48.77;34554 B13248.78;35825 B13248.79;37761 B13248.80;40521 B13248.81;40788 B13248.82;35117 B1\
    3248.83;35558 B13248.84;36234 B13248.85;36553 B13248.86;41461 B13248.146;41767 B13248.88;4229\
    6 B13248.89;42707 B13248.90;41469 B13248.147;41778 B13248.92;42303 B13248.132;42719 B13248.94;\
    42872 B13248.133;43036 B13248.96;43223 B13248.97;43342 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11340 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-138303) 8388608, degreeTerms% "11340 1;11345 -\
    1;19793 -1;20733 -1;21338 -1;21456 -1;29319 -1;30158 -1;34167 -1;34542 -1;29332 -1;30181 -1;34\
    174 -1;34554 -1;37576 -1;37761 -1;40671 -1;40788 -1;35334 -1;35558 -1;36330 -1;36553 -1;41607 \
    -1;41767 -1;42524 -1;42707 -1;41617 -1;41778 -1;42535 -1;42719 -1;42972 -1;43036 -1;43289 -1;4\
    3342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11345 B13248.66;19793 B13248.99;20733 B13248.68;21338 B13248.100;21456 B13248.70;29319 B13248.\
    101;30158 B13248.72;34167 B13248.102;34542 B13248.74;29332 B13248.103;30181 B13248.76;34174 B1\
    3248.104;34554 B13248.78;37576 B13248.105;37761 B13248.80;40671 B13248.106;40788 B13248.82;353\
    34 B13248.107;35558 B13248.84;36330 B13248.108;36553 B13248.86;41607 B13248.109;41767 B13248.8\
    8;42524 B13248.110;42707 B13248.90;41617 B13248.111;41778 B13248.92;42535 B13248.112;42719 B13\
    248.94;42972 B13248.113;43036 B13248.96;43289 B13248.114;43342 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11340 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-433) 16384, degreeTerms% "11340 1;11344 -1;209\
    82 -1;21238 -1;21338 -1;21456 -1;33250 -1;33765 -1;34167 -1;34542 -1;33260 -1;33786 -1;34174 -\
    1;34554 -1;40428 -1;40521 -1;40671 -1;40788 -1;35947 -1;36234 -1;36330 -1;36553 -1;42157 -1;42\
    296 -1;42524 -1;42707 -1;42178 -1;42303 -1;42535 -1;42719 -1;43147 -1;43223 -1;43289 -1;43342 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11344 B13248.66;20982 B13248.115;21238 B13248.69;21338 B13248.100;21456 B13248.70;33250 B13248\
    .116;33765 B13248.73;34167 B13248.102;34542 B13248.74;33260 B13248.117;33786 B13248.77;34174 B\
    13248.104;34554 B13248.78;40428 B13248.118;40521 B13248.81;40671 B13248.106;40788 B13248.82;35\
    947 B13248.119;36234 B13248.85;36330 B13248.108;36553 B13248.86;42157 B13248.120;42296 B13248.\
    89;42524 B13248.110;42707 B13248.90;42178 B13248.121;42303 B13248.132;42535 B13248.112;42719 B\
    13248.94;43147 B13248.122;43223 B13248.97;43289 B13248.114;43342 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11340 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-864109) 33554432, degreeTerms% "11340 1;11\
    343 -1;26652 -1;28031 -1;29319 -1;30158 -1;33250 -1;33765 -1;34167 -1;34542 -1;33831 -1;35\
    825 -1;37576 -1;37761 -1;40428 -1;40521 -1;40671 -1;40788 -1;39267 -1;41461 -1;41607 -1;41\
    767 -1;42157 -1;42296 -1;42524 -1;42707 -1;42334 -1;42872 -1;42972 -1;43036 -1;43147 -1;43\
    223 -1;43289 -1;43342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11343 B13248.66;26652 B13248.124;28031 B13248.143;29319 B13248.101;30158 B13248.72;33250 B1324\
    8.116;33765 B13248.73;34167 B13248.102;34542 B13248.74;33831 B13248.125;35825 B13248.79;37576 \
    B13248.105;37761 B13248.80;40428 B13248.118;40521 B13248.81;40671 B13248.106;40788 B13248.82;3\
    9267 B13248.126;41461 B13248.146;41607 B13248.109;41767 B13248.88;42157 B13248.120;42296 B1324\
    8.89;42524 B13248.110;42707 B13248.90;42334 B13248.127;42872 B13248.133;42972 B13248.113;4303\
    6 B13248.96;43147 B13248.122;43223 B13248.97;43289 B13248.114;43342 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11340 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1657807) 67108864, degreeTerms% "11340 1;1\
    1342 -1;26697 -1;28043 -1;29332 -1;30181 -1;33260 -1;33786 -1;34174 -1;34554 -1;33831 -1;3\
    5825 -1;37576 -1;37761 -1;40428 -1;40521 -1;40671 -1;40788 -1;39330 -1;41469 -1;41617 -1;4\
    1778 -1;42178 -1;42303 -1;42535 -1;42719 -1;42334 -1;42872 -1;42972 -1;43036 -1;43147 -1;4\
    3223 -1;43289 -1;43342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11342 B13248.66;26697 B13248.134;28043 B13248.145;29332 B13248.103;30181 B13248.76;33260 B1324\
    8.117;33786 B13248.77;34174 B13248.104;34554 B13248.78;33831 B13248.125;35825 B13248.79;37576 \
    B13248.105;37761 B13248.80;40428 B13248.118;40521 B13248.81;40671 B13248.106;40788 B13248.82;3\
    9330 B13248.129;41469 B13248.147;41617 B13248.111;41778 B13248.92;42178 B13248.121;42303 B1324\
    8.132;42535 B13248.112;42719 B13248.94;42334 B13248.127;42872 B13248.133;42972 B13248.113;4303\
    6 B13248.96;43147 B13248.122;43223 B13248.97;43289 B13248.114;43342 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11340 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1200571) 67108864, degreeTerms% "11340 1;1\
    1341 -1;34884 -1;35117 -1;35334 -1;35558 -1;35947 -1;36234 -1;36330 -1;36553 -1;39267 -1;4\
    1461 -1;41607 -1;41767 -1;42157 -1;42296 -1;42524 -1;42707 -1;39330 -1;41469 -1;41617 -1;4\
    1778 -1;42178 -1;42303 -1;42535 -1;42719 -1;42334 -1;42872 -1;42972 -1;43036 -1;43147 -1;4\
    3223 -1;43289 -1;43342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11341 B13248.66;34884 B13248.128;35117 B13248.83;35334 B13248.107;35558 B13248.84;35947 B13248\
    .119;36234 B13248.85;36330 B13248.108;36553 B13248.86;39267 B13248.126;41461 B13248.146;41607 \
    B13248.109;41767 B13248.88;42157 B13248.120;42296 B13248.89;42524 B13248.110;42707 B13248.90;3\
    9330 B13248.129;41469 B13248.147;41617 B13248.111;41778 B13248.92;42178 B13248.121;42303 B1324\
    8.132;42535 B13248.112;42719 B13248.94;42334 B13248.127;42872 B13248.133;42972 B13248.113;4303\
    6 B13248.96;43147 B13248.122;43223 B13248.97;43289 B13248.114;43342 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11347 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-815781) 33554432, degreeTerms% "11347 1;11352 \
    -1;19309 -1;20734 -1;21239 -1;21457 -1;28033 -2;30160 -2;33767 -2;34544 -2;35826 -1;37762 -1;4\
    0522 -1;40789 -1;35118 -1;35559 -1;36235 -1;36554 -1;41462 -2;41768 -2;42297 -2;42708 -2;4287\
    3 -1;43037 -1;43224 -1;43343 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11352 B13248.66;19309 B13248.67;20734 B13248.68;21239 B13248.69;21457 B13248.70;28033 B13\
      248.143;30160 B13248.72;33767 B13248.73;34544 B13248.74;28033 B13248.145;30160 B13248.76\
      \x3b33767 B13248.77;34544 B13248.78;35826 B13248.79;37762 B13248.80;40522 B13248.81;4078\
      9 B13248.82;35118 B13248.83;35559 B13248.84;36235 B13248.85;36554 B13248.86;41462 B13248\
      .146;41768 B13248.88;42297 B13248.148;42708 B13248.90;41462 B13248.147;41768 B13248.92;4\
      2297 B13248.132;42708 B13248.94;42873 B13248.133;43037 B13248.96;43224 B13248.97;43343 B\
      13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13344


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11347 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-183273) 8388608, degreeTerms% "11347 1;1135\
    1 -1;19794 -1;20734 -1;21339 -1;21457 -1;29321 -2;30160 -2;34168 -2;34544 -2;37577 -1;3776\
    2 -1;40672 -1;40789 -1;35335 -1;35559 -1;36331 -1;36554 -1;41608 -2;41768 -2;42525 -2;4270\
    8 -2;42973 -1;43037 -1;43290 -1;43343 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11351 B13248.66;19794 B13248.99;20734 B13248.68;21339 B13248.100;21457 B13248.70;29321 B13248.\
    101;30160 B13248.72;34168 B13248.102;34544 B13248.74;29321 B13248.103;30160 B13248.76;34168 B1\
    3248.104;34544 B13248.78;37577 B13248.105;37762 B13248.80;40672 B13248.106;40789 B13248.82;353\
    35 B13248.107;35559 B13248.84;36331 B13248.108;36554 B13248.86;41608 B13248.109;41768 B13248.8\
    8;42525 B13248.110;42708 B13248.90;41608 B13248.111;41768 B13248.92;42525 B13248.112;42708 B13\
    248.94;42973 B13248.113;43037 B13248.96;43290 B13248.114;43343 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11347 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-839639) 33554432, degreeTerms% "11347 1;11350 -\
    1;20983 -1;21239 -1;21339 -1;21457 -1;33251 -2;33767 -2;34168 -2;34544 -2;40429 -1;40522 -1;40\
    672 -1;40789 -1;35948 -1;36235 -1;36331 -1;36554 -1;42159 -2;42297 -2;42525 -2;42708 -2;43148 \
    -1;43224 -1;43290 -1;43343 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11350 B13248.66;20983 B13248.115;21239 B13248.69;21339 B13248.100;21457 B13248.70;33251 B13248\
    .116;33767 B13248.73;34168 B13248.102;34544 B13248.74;33251 B13248.117;33767 B13248.77;34168 B\
    13248.104;34544 B13248.78;40429 B13248.118;40522 B13248.81;40672 B13248.106;40789 B13248.82;35\
    948 B13248.119;36235 B13248.85;36331 B13248.108;36554 B13248.86;42159 B13248.120;42297 B13248.\
    148;42525 B13248.110;42708 B13248.90;42159 B13248.121;42297 B13248.132;42525 B13248.112;42708 \
    B13248.94;43148 B13248.122;43224 B13248.97;43290 B13248.114;43343 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11347 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1296539) 67108864, degreeTerms% "11347 1;11\
    349 -1;26657 -1;28033 -1;29321 -1;30160 -1;33251 -1;33767 -1;34168 -1;34544 -1;33835 -1;35\
    826 -1;37577 -1;37762 -1;40429 -1;40522 -1;40672 -1;40789 -1;39274 -1;41462 -1;41608 -1;41\
    768 -1;42159 -1;42297 -1;42525 -1;42708 -1;42338 -1;42873 -1;42973 -1;43037 -1;43148 -1;43\
    224 -1;43290 -1;43343 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11349 B13248.123;26657 B13248.124;28033 B13248.143;29321 B13248.101;30160 B13248.72;3325\
      1 B13248.116;33767 B13248.73;34168 B13248.102;34544 B13248.74;33835 B13248.125;35826 B13\
      248.79;37577 B13248.105;37762 B13248.80;40429 B13248.118;40522 B13248.81;40672 B13248.10\
      6;40789 B13248.82;39274 B13248.126;41462 B13248.146;41608 B13248.109;41768 B13248.88;421\
      59 B13248.120;42297 B13248.148;42525 B13248.110;42708 B13248.90;42338 B13248.127;42873 B\
      13248.133;42973 B13248.113;43037 B13248.96;43148 B13248.122;43224 B13248.97;43290 B13248\
      .114;43343 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1296539) 67108864, degreeTerms% "11347 1;11\
    349 -1;26657 -1;28033 -1;29321 -1;30160 -1;33251 -1;33767 -1;34168 -1;34544 -1;33835 -1;35\
    826 -1;37577 -1;37762 -1;40429 -1;40522 -1;40672 -1;40789 -1;39274 -1;41462 -1;41608 -1;41\
    768 -1;42159 -1;42297 -1;42525 -1;42708 -1;42338 -1;42873 -1;42973 -1;43037 -1;43148 -1;43\
    224 -1;43290 -1;43343 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11347 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-67885) 4194304, degreeTerms% "11347 1;1134\
    8 -1;34885 -1;35118 -1;35335 -1;35559 -1;35948 -1;36235 -1;36331 -1;36554 -1;39274 -2;4146\
    2 -2;41608 -2;41768 -2;42159 -2;42297 -2;42525 -2;42708 -2;42338 -1;42873 -1;42973 -1;4303\
    7 -1;43148 -1;43224 -1;43290 -1;43343 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11348 B13248.66;34885 B13248.128;35118 B13248.83;35335 B13248.107;35559 B13248.84;35948 B13248\
    .119;36235 B13248.85;36331 B13248.108;36554 B13248.86;39274 B13248.126;41462 B13248.146;41608 \
    B13248.109;41768 B13248.88;42159 B13248.120;42297 B13248.148;42525 B13248.110;42708 B13248.90;\
    39274 B13248.129;41462 B13248.147;41608 B13248.111;41768 B13248.92;42159 B13248.121;42297 B132\
    48.132;42525 B13248.112;42708 B13248.94;42338 B13248.127;42873 B13248.133;42973 B13248.113;430\
    37 B13248.96;43148 B13248.122;43224 B13248.97;43290 B13248.114;43343 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11353 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1576899) 67108864, degreeTerms% "11353 1;11\
    359 -1;19310 -1;20735 -1;21240 -1;21458 -1;28035 -1;30162 -1;33768 -1;34545 -1;28045 -1;30\
    183 -1;33787 -1;34555 -1;35828 -1;37765 -1;40523 -1;40790 -1;35106 -1;35552 -1;36228 -1;36\
    546 -1;41462 -1;41769 -1;42297 -1;42709 -1;41470 -1;41779 -1;42304 -1;42720 -1;42874 -1;43\
    038 -1;43225 -1;43344 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11359 B13248.66;19310 B13248.67;20735 B13248.68;21240 B13248.141;21458 B13248.70;28035 B13248.\
    143;30162 B13248.72;33768 B13248.73;34545 B13248.74;28045 B13248.145;30183 B13248.76;33787 B13\
    248.77;34555 B13248.78;35828 B13248.79;37765 B13248.80;40523 B13248.81;40790 B13248.82;35106 B\
    13248.83;35552 B13248.84;36228 B13248.142;36546 B13248.86;41462 B13248.144;41769 B13248.88;422\
    97 B13248.89;42709 B13248.90;41470 B13248.147;41779 B13248.92;42304 B13248.93;42720 B13248.94;\
    42874 B13248.133;43038 B13248.96;43225 B13248.97;43344 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11353 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1574029) 67108864, degreeTerms% "11353 1;11\
    358 -1;19795 -1;20735 -1;21340 -1;21458 -1;29322 -1;30162 -1;34169 -1;34545 -1;29333 -1;30\
    183 -1;34175 -1;34555 -1;37579 -1;37765 -1;40673 -1;40790 -1;35331 -1;35552 -1;36326 -1;36\
    546 -1;41609 -1;41769 -1;42526 -1;42709 -1;41618 -1;41779 -1;42536 -1;42720 -1;42974 -1;43\
    038 -1;43291 -1;43344 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11358 B13248.66;19795 B13248.99;20735 B13248.68;21340 B13248.100;21458 B13248.70;29322 B13248.\
    101;30162 B13248.72;34169 B13248.102;34545 B13248.74;29333 B13248.103;30183 B13248.76;34175 B1\
    3248.104;34555 B13248.78;37579 B13248.105;37765 B13248.80;40673 B13248.106;40790 B13248.82;353\
    31 B13248.107;35552 B13248.84;36326 B13248.108;36546 B13248.86;41609 B13248.109;41769 B13248.8\
    8;42526 B13248.110;42709 B13248.90;41618 B13248.111;41779 B13248.92;42536 B13248.112;42720 B13\
    248.94;42974 B13248.113;43038 B13248.96;43291 B13248.114;43344 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11353 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-174883) 8388608, degreeTerms% "11353 1;1135\
    7 -1;20984 -1;21240 -1;21340 -1;21458 -1;33252 -1;33768 -1;34169 -1;34545 -1;33261 -1;3378\
    7 -1;34175 -1;34555 -1;40430 -1;40523 -1;40673 -1;40790 -1;35943 -1;36228 -1;36326 -1;3654\
    6 -1;42158 -1;42297 -1;42526 -1;42709 -1;42169 -1;42304 -1;42536 -1;42720 -1;43149 -1;4322\
    5 -1;43291 -1;43344 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11357 B13248.66;20984 B13248.115;21240 B13248.141;21340 B13248.100;21458 B13248.70;33252 B1324\
    8.116;33768 B13248.73;34169 B13248.102;34545 B13248.74;33261 B13248.117;33787 B13248.77;34175 \
    B13248.104;34555 B13248.78;40430 B13248.118;40523 B13248.81;40673 B13248.106;40790 B13248.82;3\
    5943 B13248.119;36228 B13248.142;36326 B13248.108;36546 B13248.86;42158 B13248.120;42297 B1324\
    8.89;42526 B13248.110;42709 B13248.90;42169 B13248.121;42304 B13248.93;42536 B13248.112;42720 \
    B13248.94;43149 B13248.122;43225 B13248.97;43291 B13248.114;43344 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11353 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-217413) 16777216, degreeTerms% "11353 1;11356 -\
    1;26659 -1;28035 -1;29322 -1;30162 -1;33252 -1;33768 -1;34169 -1;34545 -1;33840 -1;35828 -1;37\
    579 -1;37765 -1;40430 -1;40523 -1;40673 -1;40790 -1;39271 -1;41462 -1;41609 -1;41769 -1;42158 \
    -1;42297 -1;42526 -1;42709 -1;42342 -1;42874 -1;42974 -1;43038 -1;43149 -1;43225 -1;43291 -1;4\
    3344 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11356 B13248.66;26659 B13248.124;28035 B13248.143;29322 B13248.101;30162 B13248.72;33252 B1324\
    8.116;33768 B13248.73;34169 B13248.102;34545 B13248.74;33840 B13248.125;35828 B13248.79;37579 \
    B13248.105;37765 B13248.80;40430 B13248.118;40523 B13248.81;40673 B13248.106;40790 B13248.82;3\
    9271 B13248.126;41462 B13248.144;41609 B13248.109;41769 B13248.88;42158 B13248.120;42297 B1324\
    8.89;42526 B13248.110;42709 B13248.90;42342 B13248.127;42874 B13248.133;42974 B13248.113;4303\
    8 B13248.96;43149 B13248.122;43225 B13248.97;43291 B13248.114;43344 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11353 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-93335) 4194304, degreeTerms% "11353 1;1135\
    5 -1;26699 -1;28045 -1;29333 -1;30183 -1;33261 -1;33787 -1;34175 -1;34555 -1;33840 -1;3582\
    8 -1;37579 -1;37765 -1;40430 -1;40523 -1;40673 -1;40790 -1;39312 -1;41470 -1;41618 -1;4177\
    9 -1;42169 -1;42304 -1;42536 -1;42720 -1;42342 -1;42874 -1;42974 -1;43038 -1;43149 -1;4322\
    5 -1;43291 -1;43344 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11355 B13248.66;26699 B13248.134;28045 B13248.145;29333 B13248.103;30183 B13248.76;33261 B1324\
    8.117;33787 B13248.77;34175 B13248.104;34555 B13248.78;33840 B13248.125;35828 B13248.79;37579 \
    B13248.105;37765 B13248.80;40430 B13248.118;40523 B13248.81;40673 B13248.106;40790 B13248.82;3\
    9312 B13248.129;41470 B13248.147;41618 B13248.111;41779 B13248.92;42169 B13248.121;42304 B1324\
    8.93;42536 B13248.112;42720 B13248.94;42342 B13248.127;42874 B13248.133;42974 B13248.113;4303\
    8 B13248.96;43149 B13248.122;43225 B13248.97;43291 B13248.114;43344 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11353 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-373691) 16777216, degreeTerms% "11353 1;11\
    354 -1;34879 -1;35106 -1;35331 -1;35552 -1;35943 -1;36228 -1;36326 -1;36546 -1;39271 -1;41\
    462 -1;41609 -1;41769 -1;42158 -1;42297 -1;42526 -1;42709 -1;39312 -1;41470 -1;41618 -1;41\
    779 -1;42169 -1;42304 -1;42536 -1;42720 -1;42342 -1;42874 -1;42974 -1;43038 -1;43149 -1;43\
    225 -1;43291 -1;43344 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11354 B13248.66;34879 B13248.128;35106 B13248.83;35331 B13248.107;35552 B13248.84;35943 B\
      13248.119;36228 B13248.142;36326 B13248.108;36546 B13248.86;39271 B13248.126;41462 B1324\
      8.144;41609 B13248.109;41769 B13248.88;42158 B13248.120;42297 B13248.89;42526 B13248.110\
      \x3b42709 B13248.90;39312 B13248.129;41470 B13248.147;41618 B13248.111;41779 B13248.92;4\
      2169 B13248.121;42304 B13248.93;42536 B13248.112;42720 B13248.94;42342 B13248.127;42874 \
      B13248.133;42974 B13248.113;43038 B13248.96;43149 B13248.122;43225 B13248.97;43291 B1324\
      8.114;43344 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11360 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-51639) 8388608, degreeTerms% "11360 1;1136\
    6 -1;19312 -1;20736 -1;21241 -1;21459 -1;28037 -1;30163 -1;33769 -1;34546 -1;28050 -1;3018\
    5 -1;33789 -1;34557 -1;35830 -1;37766 -1;40524 -1;40792 -1;35120 -1;35561 -1;36237 -1;3655\
    7 -1;41465 -1;41771 -1;42298 -1;42711 -1;41476 -1;41782 -1;42306 -1;42723 -1;42877 -1;4304\
    0 -1;43230 -1;43348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11366 B13248.66;19312 B13248.67;20736 B13248.68;21241 B13248.69;21459 B13248.70;28037 B13248.1\
    43;30163 B13248.72;33769 B13248.73;34546 B13248.74;28050 B13248.145;30185 B13248.76;33789 B132\
    48.77;34557 B13248.78;35830 B13248.79;37766 B13248.80;40524 B13248.81;40792 B13248.82;35120 B1\
    3248.83;35561 B13248.84;36237 B13248.85;36557 B13248.86;41465 B13248.146;41771 B13248.88;4229\
    8 B13248.89;42711 B13248.90;41476 B13248.147;41782 B13248.92;42306 B13248.132;42723 B13248.94;\
    42877 B13248.133;43040 B13248.96;43230 B13248.97;43348 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11360 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1735859) 67108864, degreeTerms% "11360 1;1\
    1365 -1;19773 -1;20736 -1;21314 -1;21459 -1;29285 -1;30163 -1;34122 -1;34546 -1;29297 -1;3\
    0185 -1;34144 -1;34557 -1;37580 -1;37766 -1;40674 -1;40792 -1;35320 -1;35561 -1;36313 -1;3\
    6557 -1;41610 -1;41771 -1;42527 -1;42711 -1;41619 -1;41782 -1;42537 -1;42723 -1;42976 -1;4\
    3040 -1;43295 -1;43348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11365 B13248.66;19773 B13248.99;20736 B13248.68;21314 B13248.100;21459 B13248.70;29285 B13248.\
    101;30163 B13248.72;34122 B13248.102;34546 B13248.74;29297 B13248.103;30185 B13248.76;34144 B1\
    3248.104;34557 B13248.78;37580 B13248.105;37766 B13248.80;40674 B13248.106;40792 B13248.82;353\
    20 B13248.107;35561 B13248.84;36313 B13248.108;36557 B13248.86;41610 B13248.109;41771 B13248.8\
    8;42527 B13248.110;42711 B13248.90;41619 B13248.111;41782 B13248.92;42537 B13248.112;42723 B13\
    248.94;42976 B13248.113;43040 B13248.96;43295 B13248.114;43348 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11360 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-571455) 16777216, degreeTerms% "11360 1;11\
    364 -1;20985 -1;21241 -1;21314 -1;21459 -1;33253 -1;33769 -1;34122 -1;34546 -1;33263 -1;33\
    789 -1;34144 -1;34557 -1;40431 -1;40524 -1;40674 -1;40792 -1;35950 -1;36237 -1;36313 -1;36\
    557 -1;42160 -1;42298 -1;42527 -1;42711 -1;42181 -1;42306 -1;42537 -1;42723 -1;43154 -1;43\
    230 -1;43295 -1;43348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11364 B13248.66;20985 B13248.115;21241 B13248.69;21314 B13248.100;21459 B13248.70;33253 B13248\
    .116;33769 B13248.73;34122 B13248.102;34546 B13248.74;33263 B13248.117;33789 B13248.77;34144 B\
    13248.104;34557 B13248.78;40431 B13248.118;40524 B13248.81;40674 B13248.106;40792 B13248.82;35\
    950 B13248.119;36237 B13248.85;36313 B13248.108;36557 B13248.86;42160 B13248.120;42298 B13248.\
    89;42527 B13248.110;42711 B13248.90;42181 B13248.121;42306 B13248.132;42537 B13248.112;42723 B\
    13248.94;43154 B13248.122;43230 B13248.97;43295 B13248.114;43348 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11360 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-374033) 16777216, degreeTerms% "11360 1;11\
    363 -1;26653 -1;28037 -1;29285 -1;30163 -1;33253 -1;33769 -1;34122 -1;34546 -1;33832 -1;35\
    830 -1;37580 -1;37766 -1;40431 -1;40524 -1;40674 -1;40792 -1;39268 -1;41465 -1;41610 -1;41\
    771 -1;42160 -1;42298 -1;42527 -1;42711 -1;42335 -1;42877 -1;42976 -1;43040 -1;43154 -1;43\
    230 -1;43295 -1;43348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11363 B13248.66;26653 B13248.124;28037 B13248.143;29285 B13248.101;30163 B13248.72;33253 B1324\
    8.116;33769 B13248.73;34122 B13248.102;34546 B13248.74;33832 B13248.125;35830 B13248.79;37580 \
    B13248.105;37766 B13248.80;40431 B13248.118;40524 B13248.81;40674 B13248.106;40792 B13248.82;3\
    9268 B13248.126;41465 B13248.146;41610 B13248.109;41771 B13248.88;42160 B13248.120;42298 B1324\
    8.89;42527 B13248.110;42711 B13248.90;42335 B13248.127;42877 B13248.133;42976 B13248.113;4304\
    0 B13248.96;43154 B13248.122;43230 B13248.97;43295 B13248.114;43348 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11360 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-689393) 33554432, degreeTerms% "11360 1;11\
    362 -1;26700 -1;28050 -1;29297 -1;30185 -1;33263 -1;33789 -1;34144 -1;34557 -1;33832 -1;35\
    830 -1;37580 -1;37766 -1;40431 -1;40524 -1;40674 -1;40792 -1;39333 -1;41476 -1;41619 -1;41\
    782 -1;42181 -1;42306 -1;42537 -1;42723 -1;42335 -1;42877 -1;42976 -1;43040 -1;43154 -1;43\
    230 -1;43295 -1;43348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11362 B13248.66;26700 B13248.134;28050 B13248.145;29297 B13248.103;30185 B13248.76;33263 B1324\
    8.117;33789 B13248.77;34144 B13248.104;34557 B13248.78;33832 B13248.125;35830 B13248.79;37580 \
    B13248.105;37766 B13248.80;40431 B13248.118;40524 B13248.81;40674 B13248.106;40792 B13248.82;3\
    9333 B13248.129;41476 B13248.147;41619 B13248.111;41782 B13248.92;42181 B13248.121;42306 B1324\
    8.132;42537 B13248.112;42723 B13248.94;42335 B13248.127;42877 B13248.133;42976 B13248.113;4304\
    0 B13248.96;43154 B13248.122;43230 B13248.97;43295 B13248.114;43348 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13360


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11360 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-869795) 33554432, degreeTerms% "11360 1;11361 -\
    1;34887 -1;35120 -1;35320 -1;35561 -1;35950 -1;36237 -1;36313 -1;36557 -1;39268 -1;41465 -1;41\
    610 -1;41771 -1;42160 -1;42298 -1;42527 -1;42711 -1;39333 -1;41476 -1;41619 -1;41782 -1;42181 \
    -1;42306 -1;42537 -1;42723 -1;42335 -1;42877 -1;42976 -1;43040 -1;43154 -1;43230 -1;43295 -1;4\
    3348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11361 B13248.66;34887 B13248.128;35120 B13248.83;35320 B13248.107;35561 B13248.84;35950 B13248\
    .119;36237 B13248.85;36313 B13248.108;36557 B13248.86;39268 B13248.126;41465 B13248.146;41610 \
    B13248.109;41771 B13248.88;42160 B13248.120;42298 B13248.89;42527 B13248.110;42711 B13248.90;3\
    9333 B13248.129;41476 B13248.147;41619 B13248.111;41782 B13248.92;42181 B13248.121;42306 B1324\
    8.132;42537 B13248.112;42723 B13248.94;42335 B13248.127;42877 B13248.133;42976 B13248.113;4304\
    0 B13248.96;43154 B13248.122;43230 B13248.97;43295 B13248.114;43348 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11367 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-411859) 16777216, degreeTerms% "11367 1;11373 -\
    1;19313 -1;20737 -1;21242 -1;21460 -1;28040 -1;30164 -1;33770 -1;34548 -1;28047 -1;30184 -1;33\
    788 -1;34556 -1;35832 -1;37767 -1;40525 -1;40793 -1;35121 -1;35562 -1;36238 -1;36558 -1;41467 \
    -1;41772 -1;42299 -1;42712 -1;41473 -1;41781 -1;42305 -1;42722 -1;42879 -1;43041 -1;43231 -1;4\
    3349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11373 B13248.66;19313 B13248.67;20737 B13248.68;21242 B13248.69;21460 B13248.70;28040 B13\
      248.143;30164 B13248.72;33770 B13248.73;34548 B13248.74;28047 B13248.145;30184 B13248.76\
      \x3b33788 B13248.77;34556 B13248.78;35832 B13248.79;37767 B13248.80;40525 B13248.81;4079\
      3 B13248.82;35121 B13248.83;35562 B13248.84;36238 B13248.85;36558 B13248.86;41467 B13248\
      .146;41772 B13248.88;42299 B13248.148;42712 B13248.90;41473 B13248.147;41781 B13248.92;4\
      2305 B13248.132;42722 B13248.94;42879 B13248.133;43041 B13248.96;43231 B13248.97;43349 B\
      13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11367 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-639083) 33554432, degreeTerms% "11367 1;11372 -\
    1;19774 -1;20737 -1;21315 -1;21460 -1;29295 -1;30164 -1;34143 -1;34548 -1;29287 -1;30184 -1;34\
    123 -1;34556 -1;37581 -1;37767 -1;40675 -1;40793 -1;35321 -1;35562 -1;36314 -1;36558 -1;41611 \
    -1;41772 -1;42528 -1;42712 -1;41612 -1;41781 -1;42529 -1;42722 -1;42977 -1;43041 -1;43296 -1;4\
    3349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11372 B13248.66;19774 B13248.149;20737 B13248.68;21315 B13248.150;21460 B13248.70;29295 B13248\
    .101;30164 B13248.72;34143 B13248.102;34548 B13248.74;29287 B13248.103;30184 B13248.76;34123 B\
    13248.104;34556 B13248.78;37581 B13248.105;37767 B13248.80;40675 B13248.106;40793 B13248.82;35\
    321 B13248.151;35562 B13248.84;36314 B13248.152;36558 B13248.86;41611 B13248.109;41772 B13248.\
    88;42528 B13248.110;42712 B13248.90;41612 B13248.139;41781 B13248.92;42529 B13248.140;42722 B1\
    3248.94;42977 B13248.113;43041 B13248.96;43296 B13248.114;43349 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11367 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1525505) 67108864, degreeTerms% "11367 1;11\
    371 -1;20986 -1;21242 -1;21315 -1;21460 -1;33254 -1;33770 -1;34143 -1;34548 -1;33262 -1;33\
    788 -1;34123 -1;34556 -1;40432 -1;40525 -1;40675 -1;40793 -1;35951 -1;36238 -1;36314 -1;36\
    558 -1;42162 -1;42299 -1;42528 -1;42712 -1;42179 -1;42305 -1;42529 -1;42722 -1;43155 -1;43\
    231 -1;43296 -1;43349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11371 B13248.66;20986 B13248.115;21242 B13248.69;21315 B13248.150;21460 B13248.70;33254 B13248\
    .116;33770 B13248.73;34143 B13248.102;34548 B13248.74;33262 B13248.117;33788 B13248.77;34123 B\
    13248.104;34556 B13248.78;40432 B13248.118;40525 B13248.81;40675 B13248.106;40793 B13248.82;35\
    951 B13248.119;36238 B13248.85;36314 B13248.152;36558 B13248.86;42162 B13248.120;42299 B13248.\
    148;42528 B13248.110;42712 B13248.90;42179 B13248.121;42305 B13248.132;42529 B13248.140;42722 \
    B13248.94;43155 B13248.122;43231 B13248.97;43296 B13248.114;43349 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11367 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-517075) 33554432, degreeTerms% "11367 1;11370 -\
    1;26660 -1;28040 -1;29295 -1;30164 -1;33254 -1;33770 -1;34143 -1;34548 -1;33836 -1;35832 -1;37\
    581 -1;37767 -1;40432 -1;40525 -1;40675 -1;40793 -1;39277 -1;41467 -1;41611 -1;41772 -1;42162 \
    -1;42299 -1;42528 -1;42712 -1;42339 -1;42879 -1;42977 -1;43041 -1;43155 -1;43231 -1;43296 -1;4\
    3349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11370 B13248.66;26660 B13248.124;28040 B13248.143;29295 B13248.101;30164 B13248.72;33254 B1324\
    8.116;33770 B13248.73;34143 B13248.102;34548 B13248.74;33836 B13248.125;35832 B13248.79;37581 \
    B13248.105;37767 B13248.80;40432 B13248.118;40525 B13248.81;40675 B13248.106;40793 B13248.82;3\
    9277 B13248.126;41467 B13248.146;41611 B13248.109;41772 B13248.88;42162 B13248.120;42299 B1324\
    8.148;42528 B13248.110;42712 B13248.90;42339 B13248.127;42879 B13248.133;42977 B13248.113;4304\
    1 B13248.96;43155 B13248.122;43231 B13248.97;43296 B13248.114;43349 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11367 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-113521) 8388608, degreeTerms% "11367 1;1136\
    9 -1;26667 -1;28047 -1;29287 -1;30184 -1;33262 -1;33788 -1;34123 -1;34556 -1;33836 -1;3583\
    2 -1;37581 -1;37767 -1;40432 -1;40525 -1;40675 -1;40793 -1;39285 -1;41473 -1;41612 -1;4178\
    1 -1;42179 -1;42305 -1;42529 -1;42722 -1;42339 -1;42879 -1;42977 -1;43041 -1;43155 -1;4323\
    1 -1;43296 -1;43349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11369 B13248.66;26667 B13248.134;28047 B13248.145;29287 B13248.103;30184 B13248.76;33262 B1324\
    8.117;33788 B13248.77;34123 B13248.104;34556 B13248.78;33836 B13248.125;35832 B13248.79;37581 \
    B13248.105;37767 B13248.80;40432 B13248.118;40525 B13248.81;40675 B13248.106;40793 B13248.82;3\
    9285 B13248.129;41473 B13248.147;41612 B13248.139;41781 B13248.92;42179 B13248.121;42305 B1324\
    8.132;42529 B13248.140;42722 B13248.94;42339 B13248.127;42879 B13248.133;42977 B13248.113;4304\
    1 B13248.96;43155 B13248.122;43231 B13248.97;43296 B13248.114;43349 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11367 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1656771) 67108864, degreeTerms% "11367 1;11\
    368 -1;34888 -1;35121 -1;35321 -1;35562 -1;35951 -1;36238 -1;36314 -1;36558 -1;39277 -1;41\
    467 -1;41611 -1;41772 -1;42162 -1;42299 -1;42528 -1;42712 -1;39285 -1;41473 -1;41612 -1;41\
    781 -1;42179 -1;42305 -1;42529 -1;42722 -1;42339 -1;42879 -1;42977 -1;43041 -1;43155 -1;43\
    231 -1;43296 -1;43349 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11368 B13248.66;34888 B13248.128;35121 B13248.83;35321 B13248.151;35562 B13248.84;35951 B13248\
    .119;36238 B13248.85;36314 B13248.152;36558 B13248.86;39277 B13248.126;41467 B13248.146;41611 \
    B13248.109;41772 B13248.88;42162 B13248.120;42299 B13248.148;42528 B13248.110;42712 B13248.90;\
    39285 B13248.129;41473 B13248.147;41612 B13248.139;41781 B13248.92;42179 B13248.121;42305 B132\
    48.132;42529 B13248.140;42722 B13248.94;42339 B13248.127;42879 B13248.133;42977 B13248.113;430\
    41 B13248.96;43155 B13248.122;43231 B13248.97;43296 B13248.114;43349 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11374 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1915291) 67108864, degreeTerms% "11374 1;11\
    380 -1;19314 -1;20738 -1;21243 -1;21461 -1;28041 -1;30166 -1;33771 -1;34549 -1;28051 -1;30\
    187 -1;33790 -1;34558 -1;35834 -1;37769 -1;40526 -1;40794 -1;35119 -1;35560 -1;36236 -1;36\
    556 -1;41467 -1;41773 -1;42299 -1;42713 -1;41478 -1;41783 -1;42307 -1;42724 -1;42881 -1;43\
    042 -1;43232 -1;43350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11380 B13248.66;19314 B13248.67;20738 B13248.68;21243 B13248.69;21461 B13248.70;28041 B13248.1\
    43;30166 B13248.72;33771 B13248.73;34549 B13248.74;28051 B13248.145;30187 B13248.76;33790 B132\
    48.77;34558 B13248.78;35834 B13248.79;37769 B13248.80;40526 B13248.81;40794 B13248.82;35119 B1\
    3248.83;35560 B13248.84;36236 B13248.85;36556 B13248.86;41467 B13248.144;41773 B13248.88;4229\
    9 B13248.89;42713 B13248.90;41478 B13248.147;41783 B13248.92;42307 B13248.132;42724 B13248.94;\
    42881 B13248.133;43042 B13248.96;43232 B13248.97;43350 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11374 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-446969) 16777216, degreeTerms% "11374 1;11379 -\
    1;19781 -1;20738 -1;21329 -1;21461 -1;29312 -1;30166 -1;34152 -1;34549 -1;29314 -1;30187 -1;34\
    153 -1;34558 -1;37583 -1;37769 -1;40676 -1;40794 -1;35306 -1;35560 -1;36305 -1;36556 -1;41612 \
    -1;41773 -1;42529 -1;42713 -1;41620 -1;41783 -1;42538 -1;42724 -1;42978 -1;43042 -1;43297 -1;4\
    3350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11379 B13248.66;19781 B13248.99;20738 B13248.68;21329 B13248.100;21461 B13248.70;29312 B13248.\
    101;30166 B13248.72;34152 B13248.102;34549 B13248.74;29314 B13248.103;30187 B13248.76;34153 B1\
    3248.104;34558 B13248.78;37583 B13248.105;37769 B13248.80;40676 B13248.106;40794 B13248.82;353\
    06 B13248.107;35560 B13248.84;36305 B13248.108;36556 B13248.86;41612 B13248.109;41773 B13248.8\
    8;42529 B13248.110;42713 B13248.90;41620 B13248.111;41783 B13248.92;42538 B13248.112;42724 B13\
    248.94;42978 B13248.113;43042 B13248.96;43297 B13248.114;43350 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11374 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-713497) 33554432, degreeTerms% "11374 1;11378 -\
    1;20987 -1;21243 -1;21329 -1;21461 -1;33255 -1;33771 -1;34152 -1;34549 -1;33264 -1;33790 -1;34\
    153 -1;34558 -1;40433 -1;40526 -1;40676 -1;40794 -1;35949 -1;36236 -1;36305 -1;36556 -1;42161 \
    -1;42299 -1;42529 -1;42713 -1;42180 -1;42307 -1;42538 -1;42724 -1;43156 -1;43232 -1;43297 -1;4\
    3350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11378 B13248.66;20987 B13248.115;21243 B13248.69;21329 B13248.100;21461 B13248.70;33255 B13248\
    .116;33771 B13248.73;34152 B13248.102;34549 B13248.74;33264 B13248.117;33790 B13248.77;34153 B\
    13248.104;34558 B13248.78;40433 B13248.118;40526 B13248.81;40676 B13248.106;40794 B13248.82;35\
    949 B13248.119;36236 B13248.85;36305 B13248.108;36556 B13248.86;42161 B13248.120;42299 B13248.\
    89;42529 B13248.110;42713 B13248.90;42180 B13248.121;42307 B13248.132;42538 B13248.112;42724 B\
    13248.94;43156 B13248.122;43232 B13248.97;43297 B13248.114;43350 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11374 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1261005) 67108864, degreeTerms% "11374 1;1\
    1377 -1;26661 -1;28041 -1;29312 -1;30166 -1;33255 -1;33771 -1;34152 -1;34549 -1;33842 -1;3\
    5834 -1;37583 -1;37769 -1;40433 -1;40526 -1;40676 -1;40794 -1;39272 -1;41467 -1;41612 -1;4\
    1773 -1;42161 -1;42299 -1;42529 -1;42713 -1;42345 -1;42881 -1;42978 -1;43042 -1;43156 -1;4\
    3232 -1;43297 -1;43350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11377 B13248.66;26661 B13248.124;28041 B13248.143;29312 B13248.101;30166 B13248.72;33255 B1324\
    8.116;33771 B13248.73;34152 B13248.102;34549 B13248.74;33842 B13248.125;35834 B13248.79;37583 \
    B13248.105;37769 B13248.80;40433 B13248.118;40526 B13248.81;40676 B13248.106;40794 B13248.82;3\
    9272 B13248.126;41467 B13248.144;41612 B13248.109;41773 B13248.88;42161 B13248.120;42299 B1324\
    8.89;42529 B13248.110;42713 B13248.90;42345 B13248.127;42881 B13248.133;42978 B13248.113;4304\
    2 B13248.96;43156 B13248.122;43232 B13248.97;43297 B13248.114;43350 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11374 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-345847) 33554432, degreeTerms% "11374 1;11\
    376 -1;26701 -1;28051 -1;29314 -1;30187 -1;33264 -1;33790 -1;34153 -1;34558 -1;33842 -1;35\
    834 -1;37583 -1;37769 -1;40433 -1;40526 -1;40676 -1;40794 -1;39319 -1;41478 -1;41620 -1;41\
    783 -1;42180 -1;42307 -1;42538 -1;42724 -1;42345 -1;42881 -1;42978 -1;43042 -1;43156 -1;43\
    232 -1;43297 -1;43350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11376 B13248.66;26701 B13248.134;28051 B13248.145;29314 B13248.103;30187 B13248.76;33264 B1324\
    8.117;33790 B13248.77;34153 B13248.104;34558 B13248.78;33842 B13248.125;35834 B13248.79;37583 \
    B13248.105;37769 B13248.80;40433 B13248.118;40526 B13248.81;40676 B13248.106;40794 B13248.82;3\
    9319 B13248.129;41478 B13248.147;41620 B13248.111;41783 B13248.92;42180 B13248.121;42307 B1324\
    8.132;42538 B13248.112;42724 B13248.94;42345 B13248.127;42881 B13248.133;42978 B13248.113;4304\
    2 B13248.96;43156 B13248.122;43232 B13248.97;43297 B13248.114;43350 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11374 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-569645) 16777216, degreeTerms% "11374 1;11\
    375 -1;34886 -1;35119 -1;35306 -1;35560 -1;35949 -1;36236 -1;36305 -1;36556 -1;39272 -1;41\
    467 -1;41612 -1;41773 -1;42161 -1;42299 -1;42529 -1;42713 -1;39319 -1;41478 -1;41620 -1;41\
    783 -1;42180 -1;42307 -1;42538 -1;42724 -1;42345 -1;42881 -1;42978 -1;43042 -1;43156 -1;43\
    232 -1;43297 -1;43350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11375 B13248.66;34886 B13248.128;35119 B13248.83;35306 B13248.107;35560 B13248.84;35949 B13248\
    .119;36236 B13248.85;36305 B13248.108;36556 B13248.86;39272 B13248.126;41467 B13248.144;41612 \
    B13248.109;41773 B13248.88;42161 B13248.120;42299 B13248.89;42529 B13248.110;42713 B13248.90;3\
    9319 B13248.129;41478 B13248.147;41620 B13248.111;41783 B13248.92;42180 B13248.121;42307 B1324\
    8.132;42538 B13248.112;42724 B13248.94;42345 B13248.127;42881 B13248.133;42978 B13248.113;4304\
    2 B13248.96;43156 B13248.122;43232 B13248.97;43297 B13248.114;43350 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11381 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1311017) 67108864, degreeTerms% "11381 1;1\
    1387 -1;19315 -1;20739 -1;21241 -1;21462 -1;28038 -1;30167 -1;33772 -1;34550 -1;28052 -1;3\
    0190 -1;33793 -1;34560 -1;35831 -1;37771 -1;40528 -1;40798 -1;35122 -1;35563 -1;36237 -1;3\
    6560 -1;41466 -1;41776 -1;42301 -1;42717 -1;41477 -1;41787 -1;42312 -1;42729 -1;42878 -1;4\
    3043 -1;43233 -1;43351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11387 B13248.66;19315 B13248.67;20739 B13248.68;21241 B13248.141;21462 B13248.70;28038 B1\
      3248.143;30167 B13248.72;33772 B13248.73;34550 B13248.74;28052 B13248.145;30190 B13248.7\
      6;33793 B13248.77;34560 B13248.78;35831 B13248.79;37771 B13248.80;40528 B13248.81;40798 \
      B13248.82;35122 B13248.83;35563 B13248.84;36237 B13248.142;36560 B13248.86;41466 B13248.\
      144;41776 B13248.88;42301 B13248.89;42717 B13248.90;41477 B13248.147;41787 B13248.92;423\
      12 B13248.132;42729 B13248.94;42878 B13248.133;43043 B13248.96;43233 B13248.97;43351 B13\
      248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11381 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1627461) 67108864, degreeTerms% "11381 1;1\
    1386 -1;19796 -1;20739 -1;21341 -1;21462 -1;29323 -1;30167 -1;34170 -1;34550 -1;29336 -1;3\
    0190 -1;34178 -1;34560 -1;37585 -1;37771 -1;40680 -1;40798 -1;35336 -1;35563 -1;36333 -1;3\
    6560 -1;41615 -1;41776 -1;42533 -1;42717 -1;41624 -1;41787 -1;42543 -1;42729 -1;42982 -1;4\
    3043 -1;43298 -1;43351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11386 B13248.66;19796 B13248.99;20739 B13248.68;21341 B13248.100;21462 B13248.70;29323 B13248.\
    101;30167 B13248.72;34170 B13248.102;34550 B13248.74;29336 B13248.103;30190 B13248.76;34178 B1\
    3248.104;34560 B13248.78;37585 B13248.105;37771 B13248.80;40680 B13248.106;40798 B13248.82;353\
    36 B13248.107;35563 B13248.84;36333 B13248.108;36560 B13248.86;41615 B13248.109;41776 B13248.8\
    8;42533 B13248.110;42717 B13248.90;41624 B13248.111;41787 B13248.92;42543 B13248.112;42729 B13\
    248.94;42982 B13248.113;43043 B13248.96;43298 B13248.114;43351 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11381 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-134805) 16777216, degreeTerms% "11381 1;11\
    385 -1;20965 -1;21241 -1;21341 -1;21462 -1;33256 -1;33772 -1;34170 -1;34550 -1;33267 -1;33\
    793 -1;34178 -1;34560 -1;40435 -1;40528 -1;40680 -1;40798 -1;35930 -1;36237 -1;36333 -1;36\
    560 -1;42164 -1;42301 -1;42533 -1;42717 -1;42184 -1;42312 -1;42543 -1;42729 -1;43157 -1;43\
    233 -1;43298 -1;43351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11385 B13248.66;20965 B13248.115;21241 B13248.141;21341 B13248.100;21462 B13248.70;33256 B1324\
    8.116;33772 B13248.73;34170 B13248.102;34550 B13248.74;33267 B13248.117;33793 B13248.77;34178 \
    B13248.104;34560 B13248.78;40435 B13248.118;40528 B13248.81;40680 B13248.106;40798 B13248.82;3\
    5930 B13248.119;36237 B13248.142;36333 B13248.108;36560 B13248.86;42164 B13248.120;42301 B1324\
    8.89;42533 B13248.110;42717 B13248.90;42184 B13248.121;42312 B13248.132;42543 B13248.112;4272\
    9 B13248.94;43157 B13248.122;43233 B13248.97;43298 B13248.114;43351 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13360
end
end

/- ENReplay.Batches.Degree.B0209 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13376


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11381 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-468233) 67108864, degreeTerms% "11381 1;11384 -\
    1;26654 -1;28038 -1;29323 -1;30167 -1;33256 -1;33772 -1;34170 -1;34550 -1;33833 -1;35831 -1;37\
    585 -1;37771 -1;40435 -1;40528 -1;40680 -1;40798 -1;39269 -1;41466 -1;41615 -1;41776 -1;42164 \
    -1;42301 -1;42533 -1;42717 -1;42337 -1;42878 -1;42982 -1;43043 -1;43157 -1;43233 -1;43298 -1;4\
    3351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11384 B13248.66;26654 B13248.124;28038 B13248.143;29323 B13248.101;30167 B13248.72;33256 B1324\
    8.116;33772 B13248.73;34170 B13248.102;34550 B13248.74;33833 B13248.125;35831 B13248.79;37585 \
    B13248.105;37771 B13248.80;40435 B13248.118;40528 B13248.81;40680 B13248.106;40798 B13248.82;3\
    9269 B13248.126;41466 B13248.144;41615 B13248.109;41776 B13248.88;42164 B13248.120;42301 B1324\
    8.89;42533 B13248.110;42717 B13248.90;42337 B13248.127;42878 B13248.133;42982 B13248.113;4304\
    3 B13248.96;43157 B13248.122;43233 B13248.97;43298 B13248.114;43351 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11381 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1986185) 67108864, degreeTerms% "11381 1;11\
    383 -1;26702 -1;28052 -1;29336 -1;30190 -1;33267 -1;33793 -1;34178 -1;34560 -1;33833 -1;35\
    831 -1;37585 -1;37771 -1;40435 -1;40528 -1;40680 -1;40798 -1;39334 -1;41477 -1;41624 -1;41\
    787 -1;42184 -1;42312 -1;42543 -1;42729 -1;42337 -1;42878 -1;42982 -1;43043 -1;43157 -1;43\
    233 -1;43298 -1;43351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11383 B13248.66;26702 B13248.134;28052 B13248.145;29336 B13248.103;30190 B13248.76;33267 B1324\
    8.117;33793 B13248.77;34178 B13248.104;34560 B13248.78;33833 B13248.125;35831 B13248.79;37585 \
    B13248.105;37771 B13248.80;40435 B13248.118;40528 B13248.81;40680 B13248.106;40798 B13248.82;3\
    9334 B13248.129;41477 B13248.147;41624 B13248.111;41787 B13248.92;42184 B13248.121;42312 B1324\
    8.132;42543 B13248.112;42729 B13248.94;42337 B13248.127;42878 B13248.133;42982 B13248.113;4304\
    3 B13248.96;43157 B13248.122;43233 B13248.97;43298 B13248.114;43351 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11381 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-328739) 67108864, degreeTerms% "11381 1;11382 -\
    1;34889 -1;35122 -1;35336 -1;35563 -1;35930 -1;36237 -1;36333 -1;36560 -1;39269 -1;41466 -1;41\
    615 -1;41776 -1;42164 -1;42301 -1;42533 -1;42717 -1;39334 -1;41477 -1;41624 -1;41787 -1;42184 \
    -1;42312 -1;42543 -1;42729 -1;42337 -1;42878 -1;42982 -1;43043 -1;43157 -1;43233 -1;43298 -1;4\
    3351 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11382 B13248.66;34889 B13248.128;35122 B13248.83;35336 B13248.107;35563 B13248.84;35930 B\
      13248.119;36237 B13248.142;36333 B13248.108;36560 B13248.86;39269 B13248.126;41466 B1324\
      8.144;41615 B13248.109;41776 B13248.88;42164 B13248.120;42301 B13248.89;42533 B13248.110\
      \x3b42717 B13248.90;39334 B13248.129;41477 B13248.147;41624 B13248.111;41787 B13248.92;4\
      2184 B13248.121;42312 B13248.132;42543 B13248.112;42729 B13248.94;42337 B13248.127;4287\
      8 B13248.133;42982 B13248.113;43043 B13248.96;43157 B13248.122;43233 B13248.97;43298 B13\
      248.114;43351 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11388 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (254225) 67108864, degreeTerms% "11388 1;1139\
    4 -1;19316 -1;20740 -1;21242 -1;21463 -1;28042 -1;30169 -1;33774 -1;34552 -1;28048 -1;3018\
    8 -1;33791 -1;34559 -1;35833 -1;37773 -1;40529 -1;40799 -1;35123 -1;35564 -1;36238 -1;3656\
    1 -1;41468 -1;41777 -1;42302 -1;42718 -1;41475 -1;41786 -1;42311 -1;42728 -1;42880 -1;4304\
    4 -1;43234 -1;43352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11394 B13248.66;19316 B13248.67;20740 B13248.68;21242 B13248.141;21463 B13248.70;28042 B1\
      3248.143;30169 B13248.72;33774 B13248.73;34552 B13248.74;28048 B13248.145;30188 B13248.7\
      6;33791 B13248.77;34559 B13248.78;35833 B13248.79;37773 B13248.80;40529 B13248.81;40799 \
      B13248.82;35123 B13248.83;35564 B13248.84;36238 B13248.142;36561 B13248.86;41468 B13248.\
      146;41777 B13248.88;42302 B13248.89;42718 B13248.90;41475 B13248.147;41786 B13248.92;423\
      11 B13248.132;42728 B13248.94;42880 B13248.133;43044 B13248.96;43234 B13248.97;43352 B13\
      248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11388 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (35395) 67108864, degreeTerms% "11388 1;1139\
    3 -1;19797 -1;20740 -1;21342 -1;21463 -1;29325 -1;30169 -1;34172 -1;34552 -1;29334 -1;3018\
    8 -1;34176 -1;34559 -1;37587 -1;37773 -1;40681 -1;40799 -1;35337 -1;35564 -1;36334 -1;3656\
    1 -1;41616 -1;41777 -1;42534 -1;42718 -1;41623 -1;41786 -1;42542 -1;42728 -1;42983 -1;4304\
    4 -1;43299 -1;43352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11393 B13248.66;19797 B13248.99;20740 B13248.68;21342 B13248.100;21463 B13248.70;29325 B13248.\
    101;30169 B13248.72;34172 B13248.102;34552 B13248.74;29334 B13248.103;30188 B13248.76;34176 B1\
    3248.104;34559 B13248.78;37587 B13248.105;37773 B13248.80;40681 B13248.106;40799 B13248.82;353\
    37 B13248.107;35564 B13248.84;36334 B13248.108;36561 B13248.86;41616 B13248.109;41777 B13248.8\
    8;42534 B13248.110;42718 B13248.90;41623 B13248.111;41786 B13248.92;42542 B13248.112;42728 B13\
    248.94;42983 B13248.113;43044 B13248.96;43299 B13248.114;43352 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11388 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (223187) 67108864, degreeTerms% "11388 1;1139\
    2 -1;20966 -1;21242 -1;21342 -1;21463 -1;33258 -1;33774 -1;34172 -1;34552 -1;33265 -1;3379\
    1 -1;34176 -1;34559 -1;40436 -1;40529 -1;40681 -1;40799 -1;35931 -1;36238 -1;36334 -1;3656\
    1 -1;42165 -1;42302 -1;42534 -1;42718 -1;42183 -1;42311 -1;42542 -1;42728 -1;43158 -1;4323\
    4 -1;43299 -1;43352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11392 B13248.66;20966 B13248.153;21242 B13248.141;21342 B13248.100;21463 B13248.70;33258 B1324\
    8.116;33774 B13248.73;34172 B13248.102;34552 B13248.74;33265 B13248.117;33791 B13248.77;34176 \
    B13248.104;34559 B13248.78;40436 B13248.118;40529 B13248.81;40681 B13248.106;40799 B13248.82;3\
    5931 B13248.154;36238 B13248.142;36334 B13248.108;36561 B13248.86;42165 B13248.120;42302 B1324\
    8.89;42534 B13248.110;42718 B13248.90;42183 B13248.121;42311 B13248.132;42542 B13248.112;4272\
    8 B13248.94;43158 B13248.122;43234 B13248.97;43299 B13248.114;43352 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11388 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-95307) 8388608, degreeTerms% "11388 1;1139\
    1 -1;26662 -1;28042 -1;29325 -1;30169 -1;33258 -1;33774 -1;34172 -1;34552 -1;33837 -1;3583\
    3 -1;37587 -1;37773 -1;40436 -1;40529 -1;40681 -1;40799 -1;39278 -1;41468 -1;41616 -1;4177\
    7 -1;42165 -1;42302 -1;42534 -1;42718 -1;42341 -1;42880 -1;42983 -1;43044 -1;43158 -1;4323\
    4 -1;43299 -1;43352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11391 B13248.66;26662 B13248.124;28042 B13248.143;29325 B13248.101;30169 B13248.72;33258 B1324\
    8.116;33774 B13248.73;34172 B13248.102;34552 B13248.74;33837 B13248.125;35833 B13248.79;37587 \
    B13248.105;37773 B13248.80;40436 B13248.118;40529 B13248.81;40681 B13248.106;40799 B13248.82;3\
    9278 B13248.126;41468 B13248.146;41616 B13248.109;41777 B13248.88;42165 B13248.120;42302 B1324\
    8.89;42534 B13248.110;42718 B13248.90;42341 B13248.127;42880 B13248.133;42983 B13248.113;4304\
    4 B13248.96;43158 B13248.122;43234 B13248.97;43299 B13248.114;43352 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11388 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-799083) 67108864, degreeTerms% "11388 1;11390 -\
    1;26676 -1;28048 -1;29334 -1;30188 -1;33265 -1;33791 -1;34176 -1;34559 -1;33837 -1;35833 -1;37\
    587 -1;37773 -1;40436 -1;40529 -1;40681 -1;40799 -1;39295 -1;41475 -1;41623 -1;41786 -1;42183 \
    -1;42311 -1;42542 -1;42728 -1;42341 -1;42880 -1;42983 -1;43044 -1;43158 -1;43234 -1;43299 -1;4\
    3352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11390 B13248.66;26676 B13248.134;28048 B13248.145;29334 B13248.103;30188 B13248.76;33265 B1324\
    8.117;33791 B13248.77;34176 B13248.104;34559 B13248.78;33837 B13248.125;35833 B13248.79;37587 \
    B13248.105;37773 B13248.80;40436 B13248.118;40529 B13248.81;40681 B13248.106;40799 B13248.82;3\
    9295 B13248.129;41475 B13248.147;41623 B13248.111;41786 B13248.92;42183 B13248.121;42311 B1324\
    8.132;42542 B13248.112;42728 B13248.94;42341 B13248.127;42880 B13248.133;42983 B13248.113;4304\
    4 B13248.96;43158 B13248.122;43234 B13248.97;43299 B13248.114;43352 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11388 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (405929) 33554432, degreeTerms% "11388 1;1138\
    9 -1;34890 -1;35123 -1;35337 -1;35564 -1;35931 -1;36238 -1;36334 -1;36561 -1;39278 -1;4146\
    8 -1;41616 -1;41777 -1;42165 -1;42302 -1;42534 -1;42718 -1;39295 -1;41475 -1;41623 -1;4178\
    6 -1;42183 -1;42311 -1;42542 -1;42728 -1;42341 -1;42880 -1;42983 -1;43044 -1;43158 -1;4323\
    4 -1;43299 -1;43352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11389 B13248.66;34890 B13248.128;35123 B13248.83;35337 B13248.107;35564 B13248.84;35931 B\
      13248.154;36238 B13248.142;36334 B13248.108;36561 B13248.86;39278 B13248.126;41468 B1324\
      8.146;41616 B13248.109;41777 B13248.88;42165 B13248.120;42302 B13248.89;42534 B13248.110\
      \x3b42718 B13248.90;39295 B13248.129;41475 B13248.147;41623 B13248.111;41786 B13248.92;4\
      2183 B13248.121;42311 B13248.132;42542 B13248.112;42728 B13248.94;42341 B13248.127;4288\
      0 B13248.133;42983 B13248.113;43044 B13248.96;43158 B13248.122;43234 B13248.97;43299 B13\
      248.114;43352 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11395 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1930383) 67108864, degreeTerms% "11395 1;11400 \
    -1;19317 -1;20741 -1;21244 -1;21464 -1;28053 -2;30200 -2;33795 -2;34562 -2;35841 -1;37789 -1;4\
    0530 -1;40800 -1;35104 -1;35550 -1;36226 -1;36545 -1;41469 -2;41788 -2;42303 -2;42730 -2;4288\
    2 -1;43045 -1;43235 -1;43353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11400 B13248.66;19317 B13248.67;20741 B13248.68;21244 B13248.141;21464 B13248.70;28053 B13248.\
    143;30200 B13248.72;33795 B13248.73;34562 B13248.74;28053 B13248.145;30200 B13248.76;33795 B13\
    248.77;34562 B13248.78;35841 B13248.79;37789 B13248.80;40530 B13248.81;40800 B13248.82;35104 B\
    13248.83;35550 B13248.84;36226 B13248.142;36545 B13248.86;41469 B13248.144;41788 B13248.88;423\
    03 B13248.89;42730 B13248.90;41469 B13248.155;41788 B13248.92;42303 B13248.93;42730 B13248.94;\
    42882 B13248.133;43045 B13248.96;43235 B13248.97;43353 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11395 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-146661) 8388608, degreeTerms% "11395 1;11399 -\
    1;19798 -1;20741 -1;21344 -1;21464 -1;29337 -2;30200 -2;34180 -2;34562 -2;37594 -1;37789 -1;40\
    682 -1;40800 -1;35330 -1;35550 -1;36325 -1;36545 -1;41625 -2;41788 -2;42544 -2;42730 -2;42984 \
    -1;43045 -1;43300 -1;43353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11399 B13248.66;19798 B13248.99;20741 B13248.68;21344 B13248.100;21464 B13248.70;29337 B13248.\
    101;30200 B13248.72;34180 B13248.102;34562 B13248.74;29337 B13248.103;30200 B13248.76;34180 B1\
    3248.104;34562 B13248.78;37594 B13248.105;37789 B13248.80;40682 B13248.106;40800 B13248.82;353\
    30 B13248.107;35550 B13248.84;36325 B13248.108;36545 B13248.86;41625 B13248.109;41788 B13248.8\
    8;42544 B13248.110;42730 B13248.90;41625 B13248.111;41788 B13248.92;42544 B13248.112;42730 B13\
    248.94;42984 B13248.113;43045 B13248.96;43300 B13248.114;43353 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11395 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1307123) 67108864, degreeTerms% "11395 1;1\
    1398 -1;20988 -1;21244 -1;21344 -1;21464 -1;33269 -2;33795 -2;34180 -2;34562 -2;40439 -1;4\
    0530 -1;40682 -1;40800 -1;35942 -1;36226 -1;36325 -1;36545 -1;42168 -2;42303 -2;42544 -2;4\
    2730 -2;43159 -1;43235 -1;43300 -1;43353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11398 B13248.66;20988 B13248.115;21244 B13248.141;21344 B13248.100;21464 B13248.70;33269 B1324\
    8.116;33795 B13248.73;34180 B13248.102;34562 B13248.74;33269 B13248.117;33795 B13248.77;34180 \
    B13248.104;34562 B13248.78;40439 B13248.118;40530 B13248.81;40682 B13248.106;40800 B13248.82;3\
    5942 B13248.119;36226 B13248.142;36325 B13248.108;36545 B13248.86;42168 B13248.120;42303 B1324\
    8.89;42544 B13248.110;42730 B13248.90;42168 B13248.121;42303 B13248.93;42544 B13248.112;42730 \
    B13248.94;43159 B13248.122;43235 B13248.97;43300 B13248.114;43353 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11395 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1162349) 67108864, degreeTerms% "11395 1;1\
    1397 -1;26708 -1;28053 -1;29337 -1;30200 -1;33269 -1;33795 -1;34180 -1;34562 -1;33871 -1;3\
    5841 -1;37594 -1;37789 -1;40439 -1;40530 -1;40682 -1;40800 -1;39309 -1;41469 -1;41625 -1;4\
    1788 -1;42168 -1;42303 -1;42544 -1;42730 -1;42374 -1;42882 -1;42984 -1;43045 -1;43159 -1;4\
    3235 -1;43300 -1;43353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11397 B13248.123;26708 B13248.124;28053 B13248.143;29337 B13248.101;30200 B13248.72;3326\
      9 B13248.116;33795 B13248.73;34180 B13248.102;34562 B13248.74;33871 B13248.125;35841 B13\
      248.79;37594 B13248.105;37789 B13248.80;40439 B13248.118;40530 B13248.81;40682 B13248.10\
      6;40800 B13248.82;39309 B13248.126;41469 B13248.144;41625 B13248.109;41788 B13248.88;421\
      68 B13248.120;42303 B13248.89;42544 B13248.110;42730 B13248.90;42374 B13248.127;42882 B1\
      3248.133;42984 B13248.113;43045 B13248.96;43159 B13248.122;43235 B13248.97;43300 B13248.\
      114;43353 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1162349) 67108864, degreeTerms% "11395 1;1\
    1397 -1;26708 -1;28053 -1;29337 -1;30200 -1;33269 -1;33795 -1;34180 -1;34562 -1;33871 -1;3\
    5841 -1;37594 -1;37789 -1;40439 -1;40530 -1;40682 -1;40800 -1;39309 -1;41469 -1;41625 -1;4\
    1788 -1;42168 -1;42303 -1;42544 -1;42730 -1;42374 -1;42882 -1;42984 -1;43045 -1;43159 -1;4\
    3235 -1;43300 -1;43353 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11395 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-945455) 67108864, degreeTerms% "11395 1;11396 \
    -1;34878 -1;35104 -1;35330 -1;35550 -1;35942 -1;36226 -1;36325 -1;36545 -1;39309 -2;41469 -2;4\
    1625 -2;41788 -2;42168 -2;42303 -2;42544 -2;42730 -2;42374 -1;42882 -1;42984 -1;43045 -1;4315\
    9 -1;43235 -1;43300 -1;43353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11396 B13248.66;34878 B13248.128;35104 B13248.83;35330 B13248.107;35550 B13248.84;35942 B\
      13248.119;36226 B13248.142;36325 B13248.108;36545 B13248.86;39309 B13248.126;41469 B1324\
      8.144;41625 B13248.109;41788 B13248.88;42168 B13248.120;42303 B13248.89;42544 B13248.110\
      \x3b42730 B13248.90;39309 B13248.129;41469 B13248.155;41625 B13248.111;41788 B13248.92;4\
      2168 B13248.121;42303 B13248.93;42544 B13248.112;42730 B13248.94;42374 B13248.127;42882 \
      B13248.133;42984 B13248.113;43045 B13248.96;43159 B13248.122;43235 B13248.97;43300 B1324\
      8.114;43353 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11401 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-340963) 67108864, degreeTerms% "11401 1;11\
    407 -1;19319 -1;20743 -1;21248 -1;21465 -1;28055 -1;30201 -1;33796 -1;34563 -1;28058 -1;30\
    202 -1;33797 -1;34564 -1;35843 -1;37790 -1;40531 -1;40802 -1;35108 -1;35555 -1;36232 -1;36\
    549 -1;41473 -1;41790 -1;42305 -1;42732 -1;41478 -1;41791 -1;42307 -1;42733 -1;42884 -1;43\
    047 -1;43239 -1;43355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11407 B13248.66;19319 B13248.67;20743 B13248.68;21248 B13248.141;21465 B13248.70;28055 B13248.\
    143;30201 B13248.72;33796 B13248.73;34563 B13248.74;28058 B13248.145;30202 B13248.76;33797 B13\
    248.77;34564 B13248.78;35843 B13248.79;37790 B13248.80;40531 B13248.81;40802 B13248.82;35108 B\
    13248.83;35555 B13248.84;36232 B13248.142;36549 B13248.86;41473 B13248.144;41790 B13248.88;423\
    05 B13248.89;42732 B13248.90;41478 B13248.155;41791 B13248.92;42307 B13248.93;42733 B13248.94;\
    42884 B13248.133;43047 B13248.96;43239 B13248.97;43355 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13392


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11401 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (139163) 16777216, degreeTerms% "11401 1;1140\
    6 -1;19775 -1;20743 -1;21316 -1;21465 -1;29288 -1;30201 -1;34124 -1;34563 -1;29298 -1;3020\
    2 -1;34145 -1;34564 -1;37583 -1;37790 -1;40676 -1;40802 -1;35319 -1;35555 -1;36312 -1;3654\
    9 -1;41611 -1;41790 -1;42528 -1;42732 -1;41626 -1;41791 -1;42545 -1;42733 -1;42986 -1;4304\
    7 -1;43302 -1;43355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11406 B13248.66;19775 B13248.99;20743 B13248.68;21316 B13248.100;21465 B13248.70;29288 B13248.\
    101;30201 B13248.72;34124 B13248.102;34563 B13248.74;29298 B13248.103;30202 B13248.76;34145 B1\
    3248.104;34564 B13248.78;37583 B13248.135;37790 B13248.80;40676 B13248.136;40802 B13248.82;353\
    19 B13248.107;35555 B13248.84;36312 B13248.108;36549 B13248.86;41611 B13248.137;41790 B13248.8\
    8;42528 B13248.138;42732 B13248.90;41626 B13248.111;41791 B13248.92;42545 B13248.112;42733 B13\
    248.94;42986 B13248.113;43047 B13248.96;43302 B13248.114;43355 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11401 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-167403) 16777216, degreeTerms% "11401 1;11405 -\
    1;20989 -1;21248 -1;21316 -1;21465 -1;33270 -1;33796 -1;34124 -1;34563 -1;33271 -1;33797 -1;34\
    145 -1;34564 -1;40440 -1;40531 -1;40676 -1;40802 -1;35945 -1;36232 -1;36312 -1;36549 -1;42170 \
    -1;42305 -1;42528 -1;42732 -1;42172 -1;42307 -1;42545 -1;42733 -1;43163 -1;43239 -1;43302 -1;4\
    3355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11405 B13248.66;20989 B13248.115;21248 B13248.141;21316 B13248.100;21465 B13248.70;33270 B1324\
    8.116;33796 B13248.73;34124 B13248.102;34563 B13248.74;33271 B13248.117;33797 B13248.77;34145 \
    B13248.104;34564 B13248.78;40440 B13248.118;40531 B13248.81;40676 B13248.136;40802 B13248.82;3\
    5945 B13248.119;36232 B13248.142;36312 B13248.108;36549 B13248.86;42170 B13248.120;42305 B1324\
    8.89;42528 B13248.138;42732 B13248.90;42172 B13248.121;42307 B13248.93;42545 B13248.112;42733 \
    B13248.94;43163 B13248.122;43239 B13248.97;43302 B13248.114;43355 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11401 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-554851) 33554432, degreeTerms% "11401 1;11404 -\
    1;26669 -1;28055 -1;29288 -1;30201 -1;33270 -1;33796 -1;34124 -1;34563 -1;33850 -1;35843 -1;37\
    583 -1;37790 -1;40440 -1;40531 -1;40676 -1;40802 -1;39282 -1;41473 -1;41611 -1;41790 -1;42170 \
    -1;42305 -1;42528 -1;42732 -1;42353 -1;42884 -1;42986 -1;43047 -1;43163 -1;43239 -1;43302 -1;4\
    3355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11404 B13248.66;26669 B13248.124;28055 B13248.143;29288 B13248.101;30201 B13248.72;33270 B1324\
    8.116;33796 B13248.73;34124 B13248.102;34563 B13248.74;33850 B13248.125;35843 B13248.79;37583 \
    B13248.135;37790 B13248.80;40440 B13248.118;40531 B13248.81;40676 B13248.136;40802 B13248.82;3\
    9282 B13248.126;41473 B13248.144;41611 B13248.137;41790 B13248.88;42170 B13248.120;42305 B1324\
    8.89;42528 B13248.138;42732 B13248.90;42353 B13248.127;42884 B13248.133;42986 B13248.113;4304\
    7 B13248.96;43163 B13248.122;43239 B13248.97;43302 B13248.114;43355 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11401 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (386647) 67108864, degreeTerms% "11401 1;1140\
    3 -1;26709 -1;28058 -1;29298 -1;30202 -1;33271 -1;33797 -1;34145 -1;34564 -1;33850 -1;3584\
    3 -1;37583 -1;37790 -1;40440 -1;40531 -1;40676 -1;40802 -1;39315 -1;41478 -1;41626 -1;4179\
    1 -1;42172 -1;42307 -1;42545 -1;42733 -1;42353 -1;42884 -1;42986 -1;43047 -1;43163 -1;4323\
    9 -1;43302 -1;43355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11403 B13248.66;26709 B13248.134;28058 B13248.145;29298 B13248.103;30202 B13248.76;33271 B1324\
    8.117;33797 B13248.77;34145 B13248.104;34564 B13248.78;33850 B13248.125;35843 B13248.79;37583 \
    B13248.135;37790 B13248.80;40440 B13248.118;40531 B13248.81;40676 B13248.136;40802 B13248.82;3\
    9315 B13248.129;41478 B13248.155;41626 B13248.111;41791 B13248.92;42172 B13248.121;42307 B1324\
    8.93;42545 B13248.112;42733 B13248.94;42353 B13248.127;42884 B13248.133;42986 B13248.113;4304\
    7 B13248.96;43163 B13248.122;43239 B13248.97;43302 B13248.114;43355 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11401 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (5371) 2097152, degreeTerms% "11401 1;11402 -1;34\
    881 -1;35108 -1;35319 -1;35555 -1;35945 -1;36232 -1;36312 -1;36549 -1;39282 -1;41473 -1;41611 \
    -1;41790 -1;42170 -1;42305 -1;42528 -1;42732 -1;39315 -1;41478 -1;41626 -1;41791 -1;42172 -1;4\
    2307 -1;42545 -1;42733 -1;42353 -1;42884 -1;42986 -1;43047 -1;43163 -1;43239 -1;43302 -1;4335\
    5 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11402 B13248.66;34881 B13248.128;35108 B13248.83;35319 B13248.107;35555 B13248.84;35945 B\
      13248.119;36232 B13248.142;36312 B13248.108;36549 B13248.86;39282 B13248.126;41473 B1324\
      8.144;41611 B13248.137;41790 B13248.88;42170 B13248.120;42305 B13248.89;42528 B13248.138\
      \x3b42732 B13248.90;39315 B13248.129;41478 B13248.155;41626 B13248.111;41791 B13248.92;4\
      2172 B13248.121;42307 B13248.93;42545 B13248.112;42733 B13248.94;42353 B13248.127;42884 \
      B13248.133;42986 B13248.113;43047 B13248.96;43163 B13248.122;43239 B13248.97;43302 B1324\
      8.114;43355 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11408 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-625239) 67108864, degreeTerms% "11408 1;11413 -\
    1;19320 -1;20744 -1;21249 -1;21466 -1;28059 -2;30204 -2;33798 -2;34565 -2;35845 -1;37792 -1;40\
    532 -1;40803 -1;35107 -1;35553 -1;36231 -1;36548 -1;41476 -2;41792 -2;42306 -2;42734 -2;42886 \
    -1;43048 -1;43240 -1;43356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11413 B13248.66;19320 B13248.67;20744 B13248.68;21249 B13248.141;21466 B13248.70;28059 B13248.\
    143;30204 B13248.72;33798 B13248.73;34565 B13248.74;28059 B13248.145;30204 B13248.76;33798 B13\
    248.77;34565 B13248.78;35845 B13248.79;37792 B13248.80;40532 B13248.81;40803 B13248.82;35107 B\
    13248.83;35553 B13248.84;36231 B13248.142;36548 B13248.86;41476 B13248.144;41792 B13248.88;423\
    06 B13248.89;42734 B13248.90;41476 B13248.155;41792 B13248.92;42306 B13248.93;42734 B13248.94;\
    42886 B13248.133;43048 B13248.96;43240 B13248.97;43356 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11408 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-609349) 67108864, degreeTerms% "11408 1;11412 -\
    1;19782 -1;20744 -1;21330 -1;21466 -1;29315 -2;30204 -2;34154 -2;34565 -2;37595 -1;37792 -1;40\
    683 -1;40803 -1;35305 -1;35553 -1;36304 -1;36548 -1;41619 -2;41792 -2;42537 -2;42734 -2;42987 \
    -1;43048 -1;43303 -1;43356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11412 B13248.66;19782 B13248.99;20744 B13248.68;21330 B13248.100;21466 B13248.70;29315 B13248.\
    101;30204 B13248.72;34154 B13248.102;34565 B13248.74;29315 B13248.103;30204 B13248.76;34154 B1\
    3248.104;34565 B13248.78;37595 B13248.105;37792 B13248.80;40683 B13248.106;40803 B13248.82;353\
    05 B13248.107;35553 B13248.84;36304 B13248.108;36548 B13248.86;41619 B13248.137;41792 B13248.8\
    8;42537 B13248.138;42734 B13248.90;41619 B13248.139;41792 B13248.92;42537 B13248.140;42734 B13\
    248.94;42987 B13248.113;43048 B13248.96;43303 B13248.114;43356 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11408 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-755609) 33554432, degreeTerms% "11408 1;11411 -\
    1;20990 -1;21249 -1;21330 -1;21466 -1;33272 -2;33798 -2;34154 -2;34565 -2;40441 -1;40532 -1;40\
    683 -1;40803 -1;35944 -1;36231 -1;36304 -1;36548 -1;42171 -2;42306 -2;42537 -2;42734 -2;43164 \
    -1;43240 -1;43303 -1;43356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11411 B13248.66;20990 B13248.115;21249 B13248.141;21330 B13248.100;21466 B13248.70;33272 B1324\
    8.116;33798 B13248.73;34154 B13248.102;34565 B13248.74;33272 B13248.117;33798 B13248.77;34154 \
    B13248.104;34565 B13248.78;40441 B13248.118;40532 B13248.81;40683 B13248.106;40803 B13248.82;3\
    5944 B13248.119;36231 B13248.142;36304 B13248.108;36548 B13248.86;42171 B13248.120;42306 B1324\
    8.89;42537 B13248.138;42734 B13248.90;42171 B13248.121;42306 B13248.93;42537 B13248.140;42734 \
    B13248.94;43164 B13248.122;43240 B13248.97;43303 B13248.114;43356 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11408 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-682295) 33554432, degreeTerms% "11408 1;11410 -\
    1;26710 -1;28059 -1;29315 -1;30204 -1;33272 -1;33798 -1;34154 -1;34565 -1;33873 -1;35845 -1;37\
    595 -1;37792 -1;40441 -1;40532 -1;40683 -1;40803 -1;39310 -1;41476 -1;41619 -1;41792 -1;42171 \
    -1;42306 -1;42537 -1;42734 -1;42377 -1;42886 -1;42987 -1;43048 -1;43164 -1;43240 -1;43303 -1;4\
    3356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11410 B13248.123;26710 B13248.124;28059 B13248.143;29315 B13248.101;30204 B13248.72;3327\
      2 B13248.116;33798 B13248.73;34154 B13248.102;34565 B13248.74;33873 B13248.125;35845 B13\
      248.79;37595 B13248.105;37792 B13248.80;40441 B13248.118;40532 B13248.81;40683 B13248.10\
      6;40803 B13248.82;39310 B13248.126;41476 B13248.144;41619 B13248.137;41792 B13248.88;421\
      71 B13248.120;42306 B13248.89;42537 B13248.138;42734 B13248.90;42377 B13248.127;42886 B1\
      3248.133;42987 B13248.113;43048 B13248.96;43164 B13248.122;43240 B13248.97;43303 B13248.\
      114;43356 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-682295) 33554432, degreeTerms% "11408 1;11410 -\
    1;26710 -1;28059 -1;29315 -1;30204 -1;33272 -1;33798 -1;34154 -1;34565 -1;33873 -1;35845 -1;37\
    595 -1;37792 -1;40441 -1;40532 -1;40683 -1;40803 -1;39310 -1;41476 -1;41619 -1;41792 -1;42171 \
    -1;42306 -1;42537 -1;42734 -1;42377 -1;42886 -1;42987 -1;43048 -1;43164 -1;43240 -1;43303 -1;4\
    3356 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11408 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1009349) 67108864, degreeTerms% "11408 1;1\
    1409 -1;34880 -1;35107 -1;35305 -1;35553 -1;35944 -1;36231 -1;36304 -1;36548 -1;39310 -2;4\
    1476 -2;41619 -2;41792 -2;42171 -2;42306 -2;42537 -2;42734 -2;42377 -1;42886 -1;42987 -1;4\
    3048 -1;43164 -1;43240 -1;43303 -1;43356 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11409 B13248.66;34880 B13248.128;35107 B13248.83;35305 B13248.107;35553 B13248.84;35944 B\
      13248.119;36231 B13248.142;36304 B13248.108;36548 B13248.86;39310 B13248.126;41476 B1324\
      8.144;41619 B13248.137;41792 B13248.88;42171 B13248.120;42306 B13248.89;42537 B13248.138\
      \x3b42734 B13248.90;39310 B13248.129;41476 B13248.155;41619 B13248.139;41792 B13248.92;4\
      2171 B13248.121;42306 B13248.93;42537 B13248.140;42734 B13248.94;42377 B13248.127;42886 \
      B13248.133;42987 B13248.113;43048 B13248.96;43164 B13248.122;43240 B13248.97;43303 B1324\
      8.114;43356 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11414 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-205741) 33554432, degreeTerms% "11414 1;11\
    420 -1;19321 -1;20746 -1;21246 -1;21467 -1;28056 -1;30205 -1;33799 -1;34566 -1;28060 -1;30\
    207 -1;33801 -1;34567 -1;35844 -1;37794 -1;40534 -1;40806 -1;35109 -1;35556 -1;36230 -1;36\
    551 -1;41474 -1;41795 -1;42309 -1;42738 -1;41479 -1;41796 -1;42310 -1;42739 -1;42885 -1;43\
    049 -1;43241 -1;43357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11420 B13248.66;19321 B13248.67;20746 B13248.68;21246 B13248.141;21467 B13248.70;28056 B13248.\
    143;30205 B13248.72;33799 B13248.73;34566 B13248.74;28060 B13248.145;30207 B13248.76;33801 B13\
    248.77;34567 B13248.78;35844 B13248.79;37794 B13248.80;40534 B13248.81;40806 B13248.82;35109 B\
    13248.83;35556 B13248.84;36230 B13248.142;36551 B13248.86;41474 B13248.144;41795 B13248.88;423\
    09 B13248.89;42738 B13248.90;41479 B13248.155;41796 B13248.92;42310 B13248.93;42739 B13248.94;\
    42885 B13248.133;43049 B13248.96;43241 B13248.97;43357 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11414 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-462605) 33554432, degreeTerms% "11414 1;11\
    419 -1;19799 -1;20746 -1;21345 -1;21467 -1;29338 -1;30205 -1;34181 -1;34566 -1;29340 -1;30\
    207 -1;34183 -1;34567 -1;37597 -1;37794 -1;40686 -1;40806 -1;35332 -1;35556 -1;36328 -1;36\
    551 -1;41629 -1;41795 -1;42549 -1;42738 -1;41630 -1;41796 -1;42550 -1;42739 -1;42990 -1;43\
    049 -1;43304 -1;43357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11419 B13248.66;19799 B13248.99;20746 B13248.68;21345 B13248.100;21467 B13248.70;29338 B13248.\
    101;30205 B13248.72;34181 B13248.102;34566 B13248.74;29340 B13248.103;30207 B13248.76;34183 B1\
    3248.104;34567 B13248.78;37597 B13248.105;37794 B13248.80;40686 B13248.106;40806 B13248.82;353\
    32 B13248.107;35556 B13248.84;36328 B13248.108;36551 B13248.86;41629 B13248.109;41795 B13248.8\
    8;42549 B13248.110;42738 B13248.90;41630 B13248.111;41796 B13248.92;42550 B13248.112;42739 B13\
    248.94;42990 B13248.113;43049 B13248.96;43304 B13248.114;43357 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11414 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-167053) 16777216, degreeTerms% "11414 1;11\
    418 -1;20967 -1;21246 -1;21345 -1;21467 -1;33273 -1;33799 -1;34181 -1;34566 -1;33275 -1;33\
    801 -1;34183 -1;34567 -1;40443 -1;40534 -1;40686 -1;40806 -1;35929 -1;36230 -1;36328 -1;36\
    551 -1;42174 -1;42309 -1;42549 -1;42738 -1;42175 -1;42310 -1;42550 -1;42739 -1;43165 -1;43\
    241 -1;43304 -1;43357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11418 B13248.66;20967 B13248.115;21246 B13248.141;21345 B13248.100;21467 B13248.70;33273 B1324\
    8.116;33799 B13248.73;34181 B13248.102;34566 B13248.74;33275 B13248.117;33801 B13248.77;34183 \
    B13248.104;34567 B13248.78;40443 B13248.118;40534 B13248.81;40686 B13248.106;40806 B13248.82;3\
    5929 B13248.119;36230 B13248.142;36328 B13248.108;36551 B13248.86;42174 B13248.120;42309 B1324\
    8.89;42549 B13248.110;42738 B13248.90;42175 B13248.121;42310 B13248.93;42550 B13248.112;42739 \
    B13248.94;43165 B13248.122;43241 B13248.97;43304 B13248.114;43357 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11414 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1969467) 67108864, degreeTerms% "11414 1;1\
    1417 -1;26678 -1;28056 -1;29338 -1;30205 -1;33273 -1;33799 -1;34181 -1;34566 -1;33858 -1;3\
    5844 -1;37597 -1;37794 -1;40443 -1;40534 -1;40686 -1;40806 -1;39292 -1;41474 -1;41629 -1;4\
    1795 -1;42174 -1;42309 -1;42549 -1;42738 -1;42369 -1;42885 -1;42990 -1;43049 -1;43165 -1;4\
    3241 -1;43304 -1;43357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11417 B13248.66;26678 B13248.124;28056 B13248.143;29338 B13248.101;30205 B13248.72;33273 B1324\
    8.116;33799 B13248.73;34181 B13248.102;34566 B13248.74;33858 B13248.125;35844 B13248.79;37597 \
    B13248.105;37794 B13248.80;40443 B13248.118;40534 B13248.81;40686 B13248.106;40806 B13248.82;3\
    9292 B13248.126;41474 B13248.144;41629 B13248.109;41795 B13248.88;42174 B13248.120;42309 B1324\
    8.89;42549 B13248.110;42738 B13248.90;42369 B13248.127;42885 B13248.133;42990 B13248.113;4304\
    9 B13248.96;43165 B13248.122;43241 B13248.97;43304 B13248.114;43357 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11414 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-633371) 16777216, degreeTerms% "11414 1;11\
    416 -1;26711 -1;28060 -1;29340 -1;30207 -1;33275 -1;33801 -1;34183 -1;34567 -1;33858 -1;35\
    844 -1;37597 -1;37794 -1;40443 -1;40534 -1;40686 -1;40806 -1;39316 -1;41479 -1;41630 -1;41\
    796 -1;42175 -1;42310 -1;42550 -1;42739 -1;42369 -1;42885 -1;42990 -1;43049 -1;43165 -1;43\
    241 -1;43304 -1;43357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11416 B13248.66;26711 B13248.134;28060 B13248.145;29340 B13248.103;30207 B13248.76;33275 B1324\
    8.117;33801 B13248.77;34183 B13248.104;34567 B13248.78;33858 B13248.125;35844 B13248.79;37597 \
    B13248.105;37794 B13248.80;40443 B13248.118;40534 B13248.81;40686 B13248.106;40806 B13248.82;3\
    9316 B13248.129;41479 B13248.155;41630 B13248.111;41796 B13248.92;42175 B13248.121;42310 B1324\
    8.93;42550 B13248.112;42739 B13248.94;42369 B13248.127;42885 B13248.133;42990 B13248.113;4304\
    9 B13248.96;43165 B13248.122;43241 B13248.97;43304 B13248.114;43357 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13408


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11414 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2307497) 67108864, degreeTerms% "11414 1;11\
    415 -1;34882 -1;35109 -1;35332 -1;35556 -1;35929 -1;36230 -1;36328 -1;36551 -1;39292 -1;41\
    474 -1;41629 -1;41795 -1;42174 -1;42309 -1;42549 -1;42738 -1;39316 -1;41479 -1;41630 -1;41\
    796 -1;42175 -1;42310 -1;42550 -1;42739 -1;42369 -1;42885 -1;42990 -1;43049 -1;43165 -1;43\
    241 -1;43304 -1;43357 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11415 B13248.66;34882 B13248.128;35109 B13248.83;35332 B13248.107;35556 B13248.84;35929 B\
      13248.119;36230 B13248.142;36328 B13248.108;36551 B13248.86;39292 B13248.126;41474 B1324\
      8.144;41629 B13248.109;41795 B13248.88;42174 B13248.120;42309 B13248.89;42549 B13248.110\
      \x3b42738 B13248.90;39316 B13248.129;41479 B13248.155;41630 B13248.111;41796 B13248.92;4\
      2175 B13248.121;42310 B13248.93;42550 B13248.112;42739 B13248.94;42369 B13248.127;42885 \
      B13248.133;42990 B13248.113;43049 B13248.96;43165 B13248.122;43241 B13248.97;43304 B1324\
      8.114;43357 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11421 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-850427) 33554432, degreeTerms% "11421 1;11427 -\
    1;19326 -1;20747 -1;21250 -1;21468 -1;28061 -1;30208 -1;33803 -1;34569 -1;28065 -1;30215 -1;33\
    810 -1;34577 -1;35852 -1;37795 -1;40535 -1;40813 -1;35129 -1;35571 -1;36245 -1;36574 -1;41480 \
    -1;41805 -1;42313 -1;42749 -1;41483 -1;41812 -1;42318 -1;42757 -1;42887 -1;43054 -1;43260 -1;4\
    3358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11427 B13248.66;19326 B13248.67;20747 B13248.68;21250 B13248.69;21468 B13248.70;28061 B13248.7\
    1;30208 B13248.72;33803 B13248.73;34569 B13248.74;28065 B13248.75;30215 B13248.76;33810 B13248\
    .77;34577 B13248.78;35852 B13248.79;37795 B13248.80;40535 B13248.81;40813 B13248.82;35129 B132\
    48.83;35571 B13248.84;36245 B13248.85;36574 B13248.86;41480 B13248.87;41805 B13248.88;42313 B1\
    3248.89;42749 B13248.90;41483 B13248.91;41812 B13248.92;42318 B13248.132;42757 B13248.94;4288\
    7 B13248.133;43054 B13248.96;43260 B13248.97;43358 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11421 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1493757) 67108864, degreeTerms% "11421 1;11\
    426 -1;19768 -1;20747 -1;21309 -1;21468 -1;29281 -1;30208 -1;34117 -1;34569 -1;29292 -1;30\
    215 -1;34140 -1;34577 -1;37576 -1;37795 -1;40671 -1;40813 -1;35316 -1;35571 -1;36309 -1;36\
    574 -1;41607 -1;41805 -1;42524 -1;42749 -1;41625 -1;41812 -1;42544 -1;42757 -1;42997 -1;43\
    054 -1;43305 -1;43358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11426 B13248.66;19768 B13248.99;20747 B13248.68;21309 B13248.100;21468 B13248.70;29281 B13248.\
    101;30208 B13248.72;34117 B13248.102;34569 B13248.74;29292 B13248.103;30215 B13248.76;34140 B1\
    3248.104;34577 B13248.78;37576 B13248.135;37795 B13248.80;40671 B13248.136;40813 B13248.82;353\
    16 B13248.107;35571 B13248.84;36309 B13248.108;36574 B13248.86;41607 B13248.137;41805 B13248.8\
    8;42524 B13248.138;42749 B13248.90;41625 B13248.139;41812 B13248.92;42544 B13248.140;42757 B13\
    248.94;42997 B13248.113;43054 B13248.96;43305 B13248.114;43358 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11421 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1412483) 67108864, degreeTerms% "11421 1;11\
    425 -1;20991 -1;21250 -1;21309 -1;21468 -1;33277 -1;33803 -1;34117 -1;34569 -1;33284 -1;33\
    810 -1;34140 -1;34577 -1;40445 -1;40535 -1;40671 -1;40813 -1;35956 -1;36245 -1;36309 -1;36\
    574 -1;42187 -1;42313 -1;42524 -1;42749 -1;42202 -1;42318 -1;42544 -1;42757 -1;43184 -1;43\
    260 -1;43305 -1;43358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11425 B13248.66;20991 B13248.115;21250 B13248.69;21309 B13248.100;21468 B13248.70;33277 B13248\
    .116;33803 B13248.73;34117 B13248.102;34569 B13248.74;33284 B13248.117;33810 B13248.77;34140 B\
    13248.104;34577 B13248.78;40445 B13248.118;40535 B13248.81;40671 B13248.136;40813 B13248.82;35\
    956 B13248.119;36245 B13248.85;36309 B13248.108;36574 B13248.86;42187 B13248.120;42313 B13248.\
    89;42524 B13248.138;42749 B13248.90;42202 B13248.121;42318 B13248.132;42544 B13248.140;42757 B\
    13248.94;43184 B13248.122;43260 B13248.97;43305 B13248.114;43358 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11421 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-751459) 33554432, degreeTerms% "11421 1;11424 -\
    1;26663 -1;28061 -1;29281 -1;30208 -1;33277 -1;33803 -1;34117 -1;34569 -1;33843 -1;35852 -1;37\
    576 -1;37795 -1;40445 -1;40535 -1;40671 -1;40813 -1;39279 -1;41480 -1;41607 -1;41805 -1;42187 \
    -1;42313 -1;42524 -1;42749 -1;42347 -1;42887 -1;42997 -1;43054 -1;43184 -1;43260 -1;43305 -1;4\
    3358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11424 B13248.66;26663 B13248.124;28061 B13248.71;29281 B13248.101;30208 B13248.72;33277 B13248\
    .116;33803 B13248.73;34117 B13248.102;34569 B13248.74;33843 B13248.125;35852 B13248.79;37576 B\
    13248.135;37795 B13248.80;40445 B13248.118;40535 B13248.81;40671 B13248.136;40813 B13248.82;39\
    279 B13248.126;41480 B13248.87;41607 B13248.137;41805 B13248.88;42187 B13248.120;42313 B13248.\
    89;42524 B13248.138;42749 B13248.90;42347 B13248.127;42887 B13248.133;42997 B13248.113;43054 B\
    13248.96;43184 B13248.122;43260 B13248.97;43305 B13248.114;43358 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11421 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-721519) 33554432, degreeTerms% "11421 1;11423 -\
    1;26712 -1;28065 -1;29292 -1;30215 -1;33284 -1;33810 -1;34140 -1;34577 -1;33843 -1;35852 -1;37\
    576 -1;37795 -1;40445 -1;40535 -1;40671 -1;40813 -1;39342 -1;41483 -1;41625 -1;41812 -1;42202 \
    -1;42318 -1;42544 -1;42757 -1;42347 -1;42887 -1;42997 -1;43054 -1;43184 -1;43260 -1;43305 -1;4\
    3358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11423 B13248.66;26712 B13248.134;28065 B13248.75;29292 B13248.103;30215 B13248.76;33284 B13248\
    .117;33810 B13248.77;34140 B13248.104;34577 B13248.78;33843 B13248.125;35852 B13248.79;37576 B\
    13248.135;37795 B13248.80;40445 B13248.118;40535 B13248.81;40671 B13248.136;40813 B13248.82;39\
    342 B13248.129;41483 B13248.91;41625 B13248.139;41812 B13248.92;42202 B13248.121;42318 B13248.\
    132;42544 B13248.140;42757 B13248.94;42347 B13248.127;42887 B13248.133;42997 B13248.113;43054 \
    B13248.96;43184 B13248.122;43260 B13248.97;43305 B13248.114;43358 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11421 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-753645) 33554432, degreeTerms% "11421 1;11422 -\
    1;34896 -1;35129 -1;35316 -1;35571 -1;35956 -1;36245 -1;36309 -1;36574 -1;39279 -1;41480 -1;41\
    607 -1;41805 -1;42187 -1;42313 -1;42524 -1;42749 -1;39342 -1;41483 -1;41625 -1;41812 -1;42202 \
    -1;42318 -1;42544 -1;42757 -1;42347 -1;42887 -1;42997 -1;43054 -1;43184 -1;43260 -1;43305 -1;4\
    3358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11422 B13248.66;34896 B13248.128;35129 B13248.83;35316 B13248.107;35571 B13248.84;35956 B13248\
    .119;36245 B13248.85;36309 B13248.108;36574 B13248.86;39279 B13248.126;41480 B13248.87;41607 B\
    13248.137;41805 B13248.88;42187 B13248.120;42313 B13248.89;42524 B13248.138;42749 B13248.90;39\
    342 B13248.129;41483 B13248.91;41625 B13248.139;41812 B13248.92;42202 B13248.121;42318 B13248.\
    132;42544 B13248.140;42757 B13248.94;42347 B13248.127;42887 B13248.133;42997 B13248.113;43054 \
    B13248.96;43184 B13248.122;43260 B13248.97;43305 B13248.114;43358 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11428 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1103933) 33554432, degreeTerms% "11428 1;11433 \
    -1;19327 -1;20748 -1;21251 -1;21469 -1;28062 -2;30209 -2;33804 -2;34571 -2;35854 -1;37796 -1;4\
    0536 -1;40814 -1;35130 -1;35572 -1;36246 -1;36575 -1;41481 -2;41806 -2;42314 -2;42750 -2;4288\
    8 -1;43055 -1;43261 -1;43359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11433 B13248.66;19327 B13248.67;20748 B13248.68;21251 B13248.69;21469 B13248.70;28062 B13248.7\
    1;30209 B13248.72;33804 B13248.73;34571 B13248.74;28062 B13248.75;30209 B13248.76;33804 B13248\
    .77;34571 B13248.78;35854 B13248.79;37796 B13248.80;40536 B13248.81;40814 B13248.82;35130 B132\
    48.83;35572 B13248.84;36246 B13248.85;36575 B13248.86;41481 B13248.87;41806 B13248.88;42314 B1\
    3248.148;42750 B13248.90;41481 B13248.91;41806 B13248.92;42314 B13248.132;42750 B13248.94;4288\
    8 B13248.95;43055 B13248.96;43261 B13248.97;43359 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11428 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1428879) 67108864, degreeTerms% "11428 1;11432 \
    -1;19769 -1;20748 -1;21310 -1;21469 -1;29282 -2;30209 -2;34119 -2;34571 -2;37577 -1;37796 -1;4\
    0672 -1;40814 -1;35317 -1;35572 -1;36310 -1;36575 -1;41609 -2;41806 -2;42526 -2;42750 -2;4299\
    8 -1;43055 -1;43306 -1;43359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11432 B13248.66;19769 B13248.99;20748 B13248.68;21310 B13248.100;21469 B13248.70;29282 B13248.\
    101;30209 B13248.72;34119 B13248.102;34571 B13248.74;29282 B13248.103;30209 B13248.76;34119 B1\
    3248.104;34571 B13248.78;37577 B13248.135;37796 B13248.80;40672 B13248.136;40814 B13248.82;353\
    17 B13248.107;35572 B13248.84;36310 B13248.108;36575 B13248.86;41609 B13248.137;41806 B13248.8\
    8;42526 B13248.138;42750 B13248.90;41609 B13248.139;41806 B13248.92;42526 B13248.140;42750 B13\
    248.94;42998 B13248.113;43055 B13248.96;43306 B13248.114;43359 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11428 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-953455) 33554432, degreeTerms% "11428 1;11431 -\
    1;20992 -1;21251 -1;21310 -1;21469 -1;33278 -2;33804 -2;34119 -2;34571 -2;40446 -1;40536 -1;40\
    672 -1;40814 -1;35957 -1;36246 -1;36310 -1;36575 -1;42189 -2;42314 -2;42526 -2;42750 -2;43185 \
    -1;43261 -1;43306 -1;43359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11431 B13248.66;20992 B13248.115;21251 B13248.69;21310 B13248.100;21469 B13248.70;33278 B13248\
    .116;33804 B13248.73;34119 B13248.102;34571 B13248.74;33278 B13248.117;33804 B13248.77;34119 B\
    13248.104;34571 B13248.78;40446 B13248.118;40536 B13248.81;40672 B13248.136;40814 B13248.82;35\
    957 B13248.119;36246 B13248.85;36310 B13248.108;36575 B13248.86;42189 B13248.120;42314 B13248.\
    148;42526 B13248.138;42750 B13248.90;42189 B13248.121;42314 B13248.132;42526 B13248.140;42750 \
    B13248.94;43185 B13248.122;43261 B13248.97;43306 B13248.114;43359 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11428 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-450903) 16777216, degreeTerms% "11428 1;11\
    430 -1;26670 -1;28062 -1;29282 -1;30209 -1;33278 -1;33804 -1;34119 -1;34571 -1;33846 -1;35\
    854 -1;37577 -1;37796 -1;40446 -1;40536 -1;40672 -1;40814 -1;39288 -1;41481 -1;41609 -1;41\
    806 -1;42189 -1;42314 -1;42526 -1;42750 -1;42350 -1;42888 -1;42998 -1;43055 -1;43185 -1;43\
    261 -1;43306 -1;43359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11430 B13248.123;26670 B13248.124;28062 B13248.71;29282 B13248.101;30209 B13248.72;33278 B1324\
    8.116;33804 B13248.73;34119 B13248.102;34571 B13248.74;33846 B13248.125;35854 B13248.79;37577 \
    B13248.135;37796 B13248.80;40446 B13248.118;40536 B13248.81;40672 B13248.136;40814 B13248.82;3\
    9288 B13248.126;41481 B13248.87;41609 B13248.137;41806 B13248.88;42189 B13248.120;42314 B13248\
    .148;42526 B13248.138;42750 B13248.90;42350 B13248.127;42888 B13248.95;42998 B13248.113;43055 \
    B13248.96;43185 B13248.122;43261 B13248.97;43306 B13248.114;43359 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-450903) 16777216, degreeTerms% "11428 1;11\
    430 -1;26670 -1;28062 -1;29282 -1;30209 -1;33278 -1;33804 -1;34119 -1;34571 -1;33846 -1;35\
    854 -1;37577 -1;37796 -1;40446 -1;40536 -1;40672 -1;40814 -1;39288 -1;41481 -1;41609 -1;41\
    806 -1;42189 -1;42314 -1;42526 -1;42750 -1;42350 -1;42888 -1;42998 -1;43055 -1;43185 -1;43\
    261 -1;43306 -1;43359 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11428 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-107767) 4194304, degreeTerms% "11428 1;11429 -\
    1;34897 -1;35130 -1;35317 -1;35572 -1;35957 -1;36246 -1;36310 -1;36575 -1;39288 -2;41481 -2;41\
    609 -2;41806 -2;42189 -2;42314 -2;42526 -2;42750 -2;42350 -1;42888 -1;42998 -1;43055 -1;43185 \
    -1;43261 -1;43306 -1;43359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11429 B13248.66;34897 B13248.128;35130 B13248.83;35317 B13248.107;35572 B13248.84;35957 B13248\
    .119;36246 B13248.85;36310 B13248.108;36575 B13248.86;39288 B13248.126;41481 B13248.87;41609 B\
    13248.137;41806 B13248.88;42189 B13248.120;42314 B13248.148;42526 B13248.138;42750 B13248.90;3\
    9288 B13248.129;41481 B13248.91;41609 B13248.139;41806 B13248.92;42189 B13248.121;42314 B13248\
    .132;42526 B13248.140;42750 B13248.94;42350 B13248.127;42888 B13248.95;42998 B13248.113;43055 \
    B13248.96;43185 B13248.122;43261 B13248.97;43306 B13248.114;43359 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11434 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1024695) 33554432, degreeTerms% "11434 1;1\
    1440 -1;19328 -1;20749 -1;21252 -1;21470 -1;28063 -1;30211 -1;33805 -1;34572 -1;28066 -1;3\
    0217 -1;33811 -1;34578 -1;35856 -1;37798 -1;40537 -1;40815 -1;35126 -1;35568 -1;36241 -1;3\
    6570 -1;41481 -1;41807 -1;42314 -1;42751 -1;41484 -1;41813 -1;42319 -1;42758 -1;42889 -1;4\
    3056 -1;43262 -1;43360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11440 B13248.66;19328 B13248.67;20749 B13248.68;21252 B13248.69;21470 B13248.70;28063 B13248.7\
    1;30211 B13248.72;33805 B13248.73;34572 B13248.74;28066 B13248.75;30217 B13248.76;33811 B13248\
    .77;34578 B13248.78;35856 B13248.79;37798 B13248.80;40537 B13248.81;40815 B13248.82;35126 B132\
    48.83;35568 B13248.84;36241 B13248.85;36570 B13248.86;41481 B13248.130;41807 B13248.88;42314 B\
    13248.89;42751 B13248.90;41484 B13248.91;41813 B13248.92;42319 B13248.93;42758 B13248.94;4288\
    9 B13248.95;43056 B13248.96;43262 B13248.97;43360 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11434 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-796637) 67108864, degreeTerms% "11434 1;11\
    439 -1;19770 -1;20749 -1;21312 -1;21470 -1;29284 -1;30211 -1;34120 -1;34572 -1;29294 -1;30\
    217 -1;34141 -1;34578 -1;37579 -1;37798 -1;40673 -1;40815 -1;35303 -1;35568 -1;36302 -1;36\
    570 -1;41608 -1;41807 -1;42525 -1;42751 -1;41618 -1;41813 -1;42536 -1;42758 -1;42999 -1;43\
    056 -1;43307 -1;43360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11439 B13248.66;19770 B13248.99;20749 B13248.68;21312 B13248.100;21470 B13248.70;29284 B13248.\
    101;30211 B13248.72;34120 B13248.102;34572 B13248.74;29294 B13248.103;30217 B13248.76;34141 B1\
    3248.104;34578 B13248.78;37579 B13248.135;37798 B13248.80;40673 B13248.136;40815 B13248.82;353\
    03 B13248.107;35568 B13248.84;36302 B13248.108;36570 B13248.86;41608 B13248.137;41807 B13248.8\
    8;42525 B13248.138;42751 B13248.90;41618 B13248.139;41813 B13248.92;42536 B13248.140;42758 B13\
    248.94;42999 B13248.113;43056 B13248.96;43307 B13248.114;43360 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11434 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2909067) 67108864, degreeTerms% "11434 1;1\
    1438 -1;20993 -1;21252 -1;21312 -1;21470 -1;33279 -1;33805 -1;34120 -1;34572 -1;33285 -1;3\
    3811 -1;34141 -1;34578 -1;40447 -1;40537 -1;40673 -1;40815 -1;35954 -1;36241 -1;36302 -1;3\
    6570 -1;42188 -1;42314 -1;42525 -1;42751 -1;42196 -1;42319 -1;42536 -1;42758 -1;43186 -1;4\
    3262 -1;43307 -1;43360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11438 B13248.66;20993 B13248.115;21252 B13248.69;21312 B13248.100;21470 B13248.70;33279 B13248\
    .116;33805 B13248.73;34120 B13248.102;34572 B13248.74;33285 B13248.117;33811 B13248.77;34141 B\
    13248.104;34578 B13248.78;40447 B13248.118;40537 B13248.81;40673 B13248.136;40815 B13248.82;35\
    954 B13248.119;36241 B13248.85;36302 B13248.108;36570 B13248.86;42188 B13248.120;42314 B13248.\
    89;42525 B13248.138;42751 B13248.90;42196 B13248.121;42319 B13248.93;42536 B13248.140;42758 B1\
    3248.94;43186 B13248.122;43262 B13248.97;43307 B13248.114;43360 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13424


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11434 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-613319) 33554432, degreeTerms% "11434 1;11437 -\
    1;26671 -1;28063 -1;29284 -1;30211 -1;33279 -1;33805 -1;34120 -1;34572 -1;33852 -1;35856 -1;37\
    579 -1;37798 -1;40447 -1;40537 -1;40673 -1;40815 -1;39283 -1;41481 -1;41608 -1;41807 -1;42188 \
    -1;42314 -1;42525 -1;42751 -1;42356 -1;42889 -1;42999 -1;43056 -1;43186 -1;43262 -1;43307 -1;4\
    3360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11437 B13248.66;26671 B13248.124;28063 B13248.71;29284 B13248.101;30211 B13248.72;33279 B13248\
    .116;33805 B13248.73;34120 B13248.102;34572 B13248.74;33852 B13248.125;35856 B13248.79;37579 B\
    13248.135;37798 B13248.80;40447 B13248.118;40537 B13248.81;40673 B13248.136;40815 B13248.82;39\
    283 B13248.126;41481 B13248.130;41608 B13248.137;41807 B13248.88;42188 B13248.120;42314 B13248\
    .89;42525 B13248.138;42751 B13248.90;42356 B13248.127;42889 B13248.95;42999 B13248.113;43056 B\
    13248.96;43186 B13248.122;43262 B13248.97;43307 B13248.114;43360 B13248.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11434 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-495179) 33554432, degreeTerms% "11434 1;11436 -\
    1;26713 -1;28066 -1;29294 -1;30217 -1;33285 -1;33811 -1;34141 -1;34578 -1;33852 -1;35856 -1;37\
    579 -1;37798 -1;40447 -1;40537 -1;40673 -1;40815 -1;39322 -1;41484 -1;41618 -1;41813 -1;42196 \
    -1;42319 -1;42536 -1;42758 -1;42356 -1;42889 -1;42999 -1;43056 -1;43186 -1;43262 -1;43307 -1;4\
    3360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11436 B13248.66;26713 B13248.134;28066 B13248.75;29294 B13248.103;30217 B13248.76;33285 B13248\
    .117;33811 B13248.77;34141 B13248.104;34578 B13248.78;33852 B13248.125;35856 B13248.79;37579 B\
    13248.135;37798 B13248.80;40447 B13248.118;40537 B13248.81;40673 B13248.136;40815 B13248.82;39\
    322 B13248.129;41484 B13248.91;41618 B13248.139;41813 B13248.92;42196 B13248.121;42319 B13248.\
    93;42536 B13248.140;42758 B13248.94;42356 B13248.127;42889 B13248.95;42999 B13248.113;43056 B1\
    3248.96;43186 B13248.122;43262 B13248.97;43307 B13248.114;43360 B13248.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11434 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2685205) 67108864, degreeTerms% "11434 1;11\
    435 -1;34893 -1;35126 -1;35303 -1;35568 -1;35954 -1;36241 -1;36302 -1;36570 -1;39283 -1;41\
    481 -1;41608 -1;41807 -1;42188 -1;42314 -1;42525 -1;42751 -1;39322 -1;41484 -1;41618 -1;41\
    813 -1;42196 -1;42319 -1;42536 -1;42758 -1;42356 -1;42889 -1;42999 -1;43056 -1;43186 -1;43\
    262 -1;43307 -1;43360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11435 B13248.66;34893 B13248.128;35126 B13248.83;35303 B13248.107;35568 B13248.84;35954 B13248\
    .119;36241 B13248.85;36302 B13248.108;36570 B13248.86;39283 B13248.126;41481 B13248.130;41608 \
    B13248.137;41807 B13248.88;42188 B13248.120;42314 B13248.89;42525 B13248.138;42751 B13248.90;3\
    9322 B13248.129;41484 B13248.91;41618 B13248.139;41813 B13248.92;42196 B13248.121;42319 B13248\
    .93;42536 B13248.140;42758 B13248.94;42356 B13248.127;42889 B13248.95;42999 B13248.113;43056 B\
    13248.96;43186 B13248.122;43262 B13248.97;43307 B13248.114;43360 B13248.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11441 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-603769) 67108864, degreeTerms% "11441 1;11447 -\
    1;19329 -1;20750 -1;21253 -1;21471 -1;28062 -1;30212 -1;33806 -1;34573 -1;28069 -1;30220 -1;33\
    814 -1;34580 -1;35853 -1;37800 -1;40539 -1;40819 -1;35131 -1;35573 -1;36247 -1;36577 -1;41481 \
    -1;41810 -1;42316 -1;42755 -1;41488 -1;41817 -1;42324 -1;42763 -1;42889 -1;43060 -1;43263 -1;4\
    3361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11447 B13248.66;19329 B13248.67;20750 B13248.68;21253 B13248.69;21471 B13248.70;28062 B13248.1\
    43;30212 B13248.72;33806 B13248.73;34573 B13248.74;28069 B13248.75;30220 B13248.76;33814 B1324\
    8.77;34580 B13248.78;35853 B13248.79;37800 B13248.80;40539 B13248.81;40819 B13248.82;35131 B13\
    248.83;35573 B13248.84;36247 B13248.85;36577 B13248.86;41481 B13248.144;41810 B13248.88;42316 \
    B13248.89;42755 B13248.90;41488 B13248.91;41817 B13248.92;42324 B13248.132;42763 B13248.94;428\
    89 B13248.133;43060 B13248.96;43263 B13248.97;43361 B13248.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11441 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1055573) 67108864, degreeTerms% "11441 1;11\
    446 -1;19776 -1;20750 -1;21317 -1;21471 -1;29289 -1;30212 -1;34125 -1;34573 -1;29301 -1;30\
    220 -1;34148 -1;34580 -1;37584 -1;37800 -1;40678 -1;40819 -1;35322 -1;35573 -1;36316 -1;36\
    577 -1;41613 -1;41810 -1;42531 -1;42755 -1;41628 -1;41817 -1;42548 -1;42763 -1;43003 -1;43\
    060 -1;43308 -1;43361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11446 B13248.66;19776 B13248.99;20750 B13248.68;21317 B13248.100;21471 B13248.70;29289 B13248.\
    101;30212 B13248.72;34125 B13248.102;34573 B13248.74;29301 B13248.103;30220 B13248.76;34148 B1\
    3248.104;34580 B13248.78;37584 B13248.135;37800 B13248.80;40678 B13248.136;40819 B13248.82;353\
    22 B13248.107;35573 B13248.84;36316 B13248.108;36577 B13248.86;41613 B13248.137;41810 B13248.8\
    8;42531 B13248.138;42755 B13248.90;41628 B13248.139;41817 B13248.92;42548 B13248.140;42763 B13\
    248.94;43003 B13248.113;43060 B13248.96;43308 B13248.114;43361 B13248.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11441 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3388579) 67108864, degreeTerms% "11441 1;11\
    445 -1;20968 -1;21253 -1;21317 -1;21471 -1;33280 -1;33806 -1;34125 -1;34573 -1;33288 -1;33\
    814 -1;34148 -1;34580 -1;40449 -1;40539 -1;40678 -1;40819 -1;35933 -1;36247 -1;36316 -1;36\
    577 -1;42191 -1;42316 -1;42531 -1;42755 -1;42205 -1;42324 -1;42548 -1;42763 -1;43187 -1;43\
    263 -1;43308 -1;43361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11445 B13248.66;20968 B13248.115;21253 B13248.69;21317 B13248.100;21471 B13248.70;33280 B13248\
    .116;33806 B13248.73;34125 B13248.102;34573 B13248.74;33288 B13248.117;33814 B13248.77;34148 B\
    13248.104;34580 B13248.78;40449 B13248.118;40539 B13248.81;40678 B13248.136;40819 B13248.82;35\
    933 B13248.119;36247 B13248.85;36316 B13248.108;36577 B13248.86;42191 B13248.120;42316 B13248.\
    89;42531 B13248.138;42755 B13248.90;42205 B13248.121;42324 B13248.132;42548 B13248.140;42763 B\
    13248.94;43187 B13248.122;43263 B13248.97;43308 B13248.114;43361 B13248.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11441 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3183349) 67108864, degreeTerms% "11441 1;11\
    444 -1;26664 -1;28062 -1;29289 -1;30212 -1;33280 -1;33806 -1;34125 -1;34573 -1;33844 -1;35\
    853 -1;37584 -1;37800 -1;40449 -1;40539 -1;40678 -1;40819 -1;39280 -1;41481 -1;41613 -1;41\
    810 -1;42191 -1;42316 -1;42531 -1;42755 -1;42349 -1;42889 -1;43003 -1;43060 -1;43187 -1;43\
    263 -1;43308 -1;43361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11444 B13248.66;26664 B13248.124;28062 B13248.143;29289 B13248.101;30212 B13248.72;33280 B1324\
    8.116;33806 B13248.73;34125 B13248.102;34573 B13248.74;33844 B13248.125;35853 B13248.79;37584 \
    B13248.135;37800 B13248.80;40449 B13248.118;40539 B13248.81;40678 B13248.136;40819 B13248.82;3\
    9280 B13248.126;41481 B13248.144;41613 B13248.137;41810 B13248.88;42191 B13248.120;42316 B1324\
    8.89;42531 B13248.138;42755 B13248.90;42349 B13248.127;42889 B13248.133;43003 B13248.113;4306\
    0 B13248.96;43187 B13248.122;43263 B13248.97;43308 B13248.114;43361 B13248.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11441 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-695811) 16777216, degreeTerms% "11441 1;11443 -\
    1;26714 -1;28069 -1;29301 -1;30220 -1;33288 -1;33814 -1;34148 -1;34580 -1;33844 -1;35853 -1;37\
    584 -1;37800 -1;40449 -1;40539 -1;40678 -1;40819 -1;39343 -1;41488 -1;41628 -1;41817 -1;42205 \
    -1;42324 -1;42548 -1;42763 -1;42349 -1;42889 -1;43003 -1;43060 -1;43187 -1;43263 -1;43308 -1;4\
    3361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11443 B13248.66;26714 B13248.134;28069 B13248.75;29301 B13248.103;30220 B13248.76;33288 B13248\
    .117;33814 B13248.77;34148 B13248.104;34580 B13248.78;33844 B13248.125;35853 B13248.79;37584 B\
    13248.135;37800 B13248.80;40449 B13248.118;40539 B13248.81;40678 B13248.136;40819 B13248.82;39\
    343 B13248.129;41488 B13248.91;41628 B13248.139;41817 B13248.92;42205 B13248.121;42324 B13248.\
    132;42548 B13248.140;42763 B13248.94;42349 B13248.127;42889 B13248.133;43003 B13248.113;43060 \
    B13248.96;43187 B13248.122;43263 B13248.97;43308 B13248.114;43361 B13248.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11441 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2137227) 33554432, degreeTerms% "11441 1;11\
    442 -1;34898 -1;35131 -1;35322 -1;35573 -1;35933 -1;36247 -1;36316 -1;36577 -1;39280 -1;41\
    481 -1;41613 -1;41810 -1;42191 -1;42316 -1;42531 -1;42755 -1;39343 -1;41488 -1;41628 -1;41\
    817 -1;42205 -1;42324 -1;42548 -1;42763 -1;42349 -1;42889 -1;43003 -1;43060 -1;43187 -1;43\
    263 -1;43308 -1;43361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11442 B13248.66;34898 B13248.128;35131 B13248.83;35322 B13248.107;35573 B13248.84;35933 B13248\
    .119;36247 B13248.85;36316 B13248.108;36577 B13248.86;39280 B13248.126;41481 B13248.144;41613 \
    B13248.137;41810 B13248.88;42191 B13248.120;42316 B13248.89;42531 B13248.138;42755 B13248.90;3\
    9343 B13248.129;41488 B13248.91;41628 B13248.139;41817 B13248.92;42205 B13248.121;42324 B13248\
    .132;42548 B13248.140;42763 B13248.94;42349 B13248.127;42889 B13248.133;43003 B13248.113;4306\
    0 B13248.96;43187 B13248.122;43263 B13248.97;43308 B13248.114;43361 B13248.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11448 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2120159) 67108864, degreeTerms% "11448 1;11\
    454 -1;19330 -1;20751 -1;21254 -1;21472 -1;28064 -1;30214 -1;33808 -1;34575 -1;28067 -1;30\
    218 -1;33812 -1;34579 -1;35855 -1;37802 -1;40540 -1;40820 -1;35132 -1;35574 -1;36248 -1;36\
    578 -1;41482 -1;41811 -1;42317 -1;42756 -1;41487 -1;41816 -1;42323 -1;42762 -1;42891 -1;43\
    061 -1;43264 -1;43362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11454 B13248.66;19330 B13248.67;20751 B13248.68;21254 B13248.69;21472 B13248.70;28064 B13248.7\
    1;30214 B13248.72;33808 B13248.73;34575 B13248.74;28067 B13248.75;30218 B13248.76;33812 B13248\
    .77;34579 B13248.78;35855 B13248.79;37802 B13248.80;40540 B13248.81;40820 B13248.82;35132 B132\
    48.83;35574 B13248.84;36248 B13248.85;36578 B13248.86;41482 B13248.130;41811 B13248.88;42317 B\
    13248.89;42756 B13248.90;41487 B13248.91;41816 B13248.92;42323 B13248.132;42762 B13248.94;4289\
    1 B13248.133;43061 B13248.96;43264 B13248.97;43362 B13248.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11448 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1034527) 67108864, degreeTerms% "11448 1;1\
    1453 -1;19777 -1;20751 -1;21318 -1;21472 -1;29291 -1;30214 -1;34127 -1;34575 -1;29299 -1;3\
    0218 -1;34146 -1;34579 -1;37586 -1;37802 -1;40679 -1;40820 -1;35323 -1;35574 -1;36317 -1;3\
    6578 -1;41614 -1;41811 -1;42532 -1;42756 -1;41627 -1;41816 -1;42547 -1;42762 -1;43004 -1;4\
    3061 -1;43309 -1;43362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11453 B13248.66;19777 B13248.99;20751 B13248.68;21318 B13248.100;21472 B13248.70;29291 B13248.\
    101;30214 B13248.72;34127 B13248.102;34575 B13248.74;29299 B13248.103;30218 B13248.76;34146 B1\
    3248.104;34579 B13248.78;37586 B13248.135;37802 B13248.80;40679 B13248.136;40820 B13248.82;353\
    23 B13248.107;35574 B13248.84;36317 B13248.108;36578 B13248.86;41614 B13248.137;41811 B13248.8\
    8;42532 B13248.138;42756 B13248.90;41627 B13248.139;41816 B13248.92;42547 B13248.140;42762 B13\
    248.94;43004 B13248.113;43061 B13248.96;43309 B13248.114;43362 B13248.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11448 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-690725) 16777216, degreeTerms% "11448 1;11\
    452 -1;20969 -1;21254 -1;21318 -1;21472 -1;33282 -1;33808 -1;34127 -1;34575 -1;33286 -1;33\
    812 -1;34146 -1;34579 -1;40450 -1;40540 -1;40679 -1;40820 -1;35934 -1;36248 -1;36317 -1;36\
    578 -1;42192 -1;42317 -1;42532 -1;42756 -1;42204 -1;42323 -1;42547 -1;42762 -1;43188 -1;43\
    264 -1;43309 -1;43362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11452 B13248.66;20969 B13248.153;21254 B13248.69;21318 B13248.100;21472 B13248.70;33282 B13248\
    .116;33808 B13248.73;34127 B13248.102;34575 B13248.74;33286 B13248.117;33812 B13248.77;34146 B\
    13248.104;34579 B13248.78;40450 B13248.118;40540 B13248.81;40679 B13248.136;40820 B13248.82;35\
    934 B13248.154;36248 B13248.85;36317 B13248.108;36578 B13248.86;42192 B13248.120;42317 B13248.\
    89;42532 B13248.138;42756 B13248.90;42204 B13248.121;42323 B13248.132;42547 B13248.140;42762 B\
    13248.94;43188 B13248.122;43264 B13248.97;43309 B13248.114;43362 B13248.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11448 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-44925) 4194304, degreeTerms% "11448 1;1145\
    1 -1;26672 -1;28064 -1;29291 -1;30214 -1;33282 -1;33808 -1;34127 -1;34575 -1;33847 -1;3585\
    5 -1;37586 -1;37802 -1;40450 -1;40540 -1;40679 -1;40820 -1;39289 -1;41482 -1;41614 -1;4181\
    1 -1;42192 -1;42317 -1;42532 -1;42756 -1;42352 -1;42891 -1;43004 -1;43061 -1;43188 -1;4326\
    4 -1;43309 -1;43362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11451 B13248.66;26672 B13248.124;28064 B13248.71;29291 B13248.101;30214 B13248.72;33282 B13248\
    .116;33808 B13248.73;34127 B13248.102;34575 B13248.74;33847 B13248.125;35855 B13248.79;37586 B\
    13248.135;37802 B13248.80;40450 B13248.118;40540 B13248.81;40679 B13248.136;40820 B13248.82;39\
    289 B13248.126;41482 B13248.130;41614 B13248.137;41811 B13248.88;42192 B13248.120;42317 B13248\
    .89;42532 B13248.138;42756 B13248.90;42352 B13248.127;42891 B13248.133;43004 B13248.113;43061 \
    B13248.96;43188 B13248.122;43264 B13248.97;43309 B13248.114;43362 B13248.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11448 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-708217) 67108864, degreeTerms% "11448 1;11\
    450 -1;26679 -1;28067 -1;29299 -1;30218 -1;33286 -1;33812 -1;34146 -1;34579 -1;33847 -1;35\
    855 -1;37586 -1;37802 -1;40450 -1;40540 -1;40679 -1;40820 -1;39298 -1;41487 -1;41627 -1;41\
    816 -1;42204 -1;42323 -1;42547 -1;42762 -1;42352 -1;42891 -1;43004 -1;43061 -1;43188 -1;43\
    264 -1;43309 -1;43362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11450 B13248.66;26679 B13248.134;28067 B13248.75;29299 B13248.103;30218 B13248.76;33286 B13248\
    .117;33812 B13248.77;34146 B13248.104;34579 B13248.78;33847 B13248.125;35855 B13248.79;37586 B\
    13248.135;37802 B13248.80;40450 B13248.118;40540 B13248.81;40679 B13248.136;40820 B13248.82;39\
    298 B13248.129;41487 B13248.91;41627 B13248.139;41816 B13248.92;42204 B13248.121;42323 B13248.\
    132;42547 B13248.140;42762 B13248.94;42352 B13248.127;42891 B13248.133;43004 B13248.113;43061 \
    B13248.96;43188 B13248.122;43264 B13248.97;43309 B13248.114;43362 B13248.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11448 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-659739) 16777216, degreeTerms% "11448 1;11\
    449 -1;34899 -1;35132 -1;35323 -1;35574 -1;35934 -1;36248 -1;36317 -1;36578 -1;39289 -1;41\
    482 -1;41614 -1;41811 -1;42192 -1;42317 -1;42532 -1;42756 -1;39298 -1;41487 -1;41627 -1;41\
    816 -1;42204 -1;42323 -1;42547 -1;42762 -1;42352 -1;42891 -1;43004 -1;43061 -1;43188 -1;43\
    264 -1;43309 -1;43362 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11449 B13248.66;34899 B13248.128;35132 B13248.83;35323 B13248.107;35574 B13248.84;35934 B13248\
    .154;36248 B13248.85;36317 B13248.108;36578 B13248.86;39289 B13248.126;41482 B13248.130;41614 \
    B13248.137;41811 B13248.88;42192 B13248.120;42317 B13248.89;42532 B13248.138;42756 B13248.90;3\
    9298 B13248.129;41487 B13248.91;41627 B13248.139;41816 B13248.92;42204 B13248.121;42323 B13248\
    .132;42547 B13248.140;42762 B13248.94;42352 B13248.127;42891 B13248.133;43004 B13248.113;4306\
    1 B13248.96;43188 B13248.122;43264 B13248.97;43309 B13248.114;43362 B13248.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11455 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1672167) 67108864, degreeTerms% "11455 1;1\
    1460 -1;19331 -1;20752 -1;21256 -1;21473 -1;28070 -2;30226 -2;33816 -2;34582 -2;35862 -1;3\
    7807 -1;40541 -1;40821 -1;35125 -1;35566 -1;36240 -1;36569 -1;41483 -2;41818 -2;42318 -2;4\
    2764 -2;42892 -1;43062 -1;43265 -1;43363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11460 B13248.66;19331 B13248.67;20752 B13248.68;21256 B13248.69;21473 B13248.70;28070 B13248.7\
    1;30226 B13248.72;33816 B13248.73;34582 B13248.74;28070 B13248.75;30226 B13248.76;33816 B13248\
    .77;34582 B13248.78;35862 B13248.79;37807 B13248.80;40541 B13248.81;40821 B13248.82;35125 B132\
    48.83;35566 B13248.84;36240 B13248.85;36569 B13248.86;41483 B13248.130;41818 B13248.88;42318 B\
    13248.89;42764 B13248.90;41483 B13248.131;41818 B13248.92;42318 B13248.93;42764 B13248.94;4289\
    2 B13248.95;43062 B13248.96;43265 B13248.97;43363 B13248.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13424
end
end
end

/- ENReplay.Batches.Degree.B0210 -/
section
/- ENReplay.Batches.Degree.B0210 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13440


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11455 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-558143) 33554432, degreeTerms% "11455 1;11459 -\
    1;19778 -1;20752 -1;21327 -1;21473 -1;29311 -2;30226 -2;34150 -2;34582 -2;37594 -1;37807 -1;40\
    682 -1;40821 -1;35301 -1;35566 -1;36301 -1;36569 -1;41617 -2;41818 -2;42535 -2;42764 -2;43005 \
    -1;43062 -1;43310 -1;43363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11459 B13440.0;19778 B13440.1;20752 B13440.2;21327 B13440.3;21473 B13440.4;29311 B13440.5;3022\
    6 B13440.6;34150 B13440.7;34582 B13440.8;29311 B13440.9;30226 B13440.10;34150 B13440.11;34582 \
    B13440.12;37594 B13440.13;37807 B13440.14;40682 B13440.15;40821 B13440.16;35301 B13440.17;3556\
    6 B13440.18;36301 B13440.19;36569 B13440.20;41617 B13440.21;41818 B13440.22;42535 B13440.23;42\
    764 B13440.24;41617 B13440.25;41818 B13440.26;42535 B13440.27;42764 B13440.28;43005 B13440.29;\
    43062 B13440.30;43310 B13440.31;43363 B13440.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11455 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-321439) 16777216, degreeTerms% "11455 1;11458 -\
    1;20994 -1;21256 -1;21327 -1;21473 -1;33290 -2;33816 -2;34150 -2;34582 -2;40453 -1;40541 -1;40\
    682 -1;40821 -1;35953 -1;36240 -1;36301 -1;36569 -1;42195 -2;42318 -2;42535 -2;42764 -2;43189 \
    -1;43265 -1;43310 -1;43363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11458 B13440.0;20994 B13440.33;21256 B13440.34;21327 B13440.3;21473 B13440.4;33290 B13440\
      .35;33816 B13440.36;34150 B13440.7;34582 B13440.8;33290 B13440.37;33816 B13440.38;34150 \
      B13440.11;34582 B13440.12;40453 B13440.39;40541 B13440.40;40682 B13440.15;40821 B13440.1\
      6;35953 B13440.41;36240 B13440.42;36301 B13440.19;36569 B13440.20;42195 B13440.43;42318 \
      B13440.44;42535 B13440.23;42764 B13440.24;42195 B13440.45;42318 B13440.46;42535 B13440.2\
      7;42764 B13440.28;43189 B13440.47;43265 B13440.48;43310 B13440.31;43363 B13440.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11455 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1086069) 67108864, degreeTerms% "11455 1;11\
    457 -1;26715 -1;28070 -1;29311 -1;30226 -1;33290 -1;33816 -1;34150 -1;34582 -1;33876 -1;35\
    862 -1;37594 -1;37807 -1;40453 -1;40541 -1;40682 -1;40821 -1;39317 -1;41483 -1;41617 -1;41\
    818 -1;42195 -1;42318 -1;42535 -1;42764 -1;42386 -1;42892 -1;43005 -1;43062 -1;43189 -1;43\
    265 -1;43310 -1;43363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11457 B13440.49;26715 B13440.50;28070 B13440.51;29311 B13440.5;30226 B13440.6;33290 B13440.35;\
    33816 B13440.36;34150 B13440.7;34582 B13440.8;33876 B13440.52;35862 B13440.53;37594 B13440.13;\
    37807 B13440.14;40453 B13440.39;40541 B13440.40;40682 B13440.15;40821 B13440.16;39317 B13440.5\
    4;41483 B13440.55;41617 B13440.21;41818 B13440.22;42195 B13440.43;42318 B13440.44;42535 B13440\
    .23;42764 B13440.24;42386 B13440.56;42892 B13440.57;43005 B13440.29;43062 B13440.30;43189 B134\
    40.47;43265 B13440.48;43310 B13440.31;43363 B13440.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1086069) 67108864, degreeTerms% "11455 1;11\
    457 -1;26715 -1;28070 -1;29311 -1;30226 -1;33290 -1;33816 -1;34150 -1;34582 -1;33876 -1;35\
    862 -1;37594 -1;37807 -1;40453 -1;40541 -1;40682 -1;40821 -1;39317 -1;41483 -1;41617 -1;41\
    818 -1;42195 -1;42318 -1;42535 -1;42764 -1;42386 -1;42892 -1;43005 -1;43062 -1;43189 -1;43\
    265 -1;43310 -1;43363 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11455 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-148093) 8388608, degreeTerms% "11455 1;1145\
    6 -1;34892 -1;35125 -1;35301 -1;35566 -1;35953 -1;36240 -1;36301 -1;36569 -1;39317 -2;4148\
    3 -2;41617 -2;41818 -2;42195 -2;42318 -2;42535 -2;42764 -2;42386 -1;42892 -1;43005 -1;4306\
    2 -1;43189 -1;43265 -1;43310 -1;43363 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11456 B13440.0;34892 B13440.58;35125 B13440.59;35301 B13440.17;35566 B13440.18;35953 B134\
      40.41;36240 B13440.42;36301 B13440.19;36569 B13440.20;39317 B13440.54;41483 B13440.55;41\
      617 B13440.21;41818 B13440.22;42195 B13440.43;42318 B13440.44;42535 B13440.23;42764 B134\
      40.24;39317 B13440.60;41483 B13440.61;41617 B13440.25;41818 B13440.26;42195 B13440.45;42\
      318 B13440.46;42535 B13440.27;42764 B13440.28;42386 B13440.56;42892 B13440.57;43005 B134\
      40.29;43062 B13440.30;43189 B13440.47;43265 B13440.48;43310 B13440.31;43363 B13440.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11461 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-856937) 16777216, degreeTerms% "11461 1;11467 -\
    1;19332 -1;20754 -1;21255 -1;21474 -1;28068 -1;30227 -1;33817 -1;34583 -1;28072 -1;30229 -1;33\
    819 -1;34584 -1;35861 -1;37809 -1;40543 -1;40824 -1;35127 -1;35569 -1;36243 -1;36572 -1;41485 \
    -1;41821 -1;42321 -1;42768 -1;41486 -1;41822 -1;42322 -1;42769 -1;42894 -1;43064 -1;43266 -1;4\
    3364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11467 B13440.0;19332 B13440.62;20754 B13440.2;21255 B13440.63;21474 B13440.4;28068 B13440\
      .64;30227 B13440.6;33817 B13440.36;34583 B13440.8;28072 B13440.65;30229 B13440.10;33819 \
      B13440.38;34584 B13440.12;35861 B13440.53;37809 B13440.14;40543 B13440.40;40824 B13440.1\
      6;35127 B13440.59;35569 B13440.18;36243 B13440.42;36572 B13440.20;41485 B13440.55;41821 \
      B13440.22;42321 B13440.44;42768 B13440.24;41486 B13440.61;41822 B13440.26;42322 B13440.4\
      6;42769 B13440.28;42894 B13440.66;43064 B13440.30;43266 B13440.48;43364 B13440.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11461 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3354565) 33554432, degreeTerms% "11461 1;11\
    466 -1;19783 -1;20754 -1;21331 -1;21474 -1;29316 -1;30227 -1;34155 -1;34583 -1;29318 -1;30\
    229 -1;34157 -1;34584 -1;37596 -1;37809 -1;40685 -1;40824 -1;35307 -1;35569 -1;36307 -1;36\
    572 -1;41621 -1;41821 -1;42540 -1;42768 -1;41622 -1;41822 -1;42541 -1;42769 -1;43008 -1;43\
    064 -1;43311 -1;43364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11466 B13440.0;19783 B13440.1;20754 B13440.2;21331 B13440.3;21474 B13440.4;29316 B13440.5;3022\
    7 B13440.6;34155 B13440.7;34583 B13440.8;29318 B13440.9;30229 B13440.10;34157 B13440.11;34584 \
    B13440.12;37596 B13440.13;37809 B13440.14;40685 B13440.15;40824 B13440.16;35307 B13440.17;3556\
    9 B13440.18;36307 B13440.19;36572 B13440.20;41621 B13440.21;41821 B13440.22;42540 B13440.23;42\
    768 B13440.24;41622 B13440.25;41822 B13440.26;42541 B13440.27;42769 B13440.28;43008 B13440.29;\
    43064 B13440.30;43311 B13440.31;43364 B13440.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11461 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3355511) 33554432, degreeTerms% "11461 1;11\
    465 -1;20970 -1;21255 -1;21331 -1;21474 -1;33291 -1;33817 -1;34155 -1;34583 -1;33293 -1;33\
    819 -1;34157 -1;34584 -1;40455 -1;40543 -1;40685 -1;40824 -1;35932 -1;36243 -1;36307 -1;36\
    572 -1;42198 -1;42321 -1;42540 -1;42768 -1;42199 -1;42322 -1;42541 -1;42769 -1;43190 -1;43\
    266 -1;43311 -1;43364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11465 B13440.0;20970 B13440.33;21255 B13440.63;21331 B13440.3;21474 B13440.4;33291 B13440\
      .35;33817 B13440.36;34155 B13440.7;34583 B13440.8;33293 B13440.37;33819 B13440.38;34157 \
      B13440.11;34584 B13440.12;40455 B13440.39;40543 B13440.40;40685 B13440.15;40824 B13440.1\
      6;35932 B13440.41;36243 B13440.42;36307 B13440.19;36572 B13440.20;42198 B13440.43;42321 \
      B13440.44;42540 B13440.23;42768 B13440.24;42199 B13440.45;42322 B13440.46;42541 B13440.2\
      7;42769 B13440.28;43190 B13440.47;43266 B13440.48;43311 B13440.31;43364 B13440.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11461 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2098403) 67108864, degreeTerms% "11461 1;11\
    464 -1;26680 -1;28068 -1;29316 -1;30227 -1;33291 -1;33817 -1;34155 -1;34583 -1;33860 -1;35\
    861 -1;37596 -1;37809 -1;40455 -1;40543 -1;40685 -1;40824 -1;39293 -1;41485 -1;41621 -1;41\
    821 -1;42198 -1;42321 -1;42540 -1;42768 -1;42372 -1;42894 -1;43008 -1;43064 -1;43190 -1;43\
    266 -1;43311 -1;43364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11464 B13440.0;26680 B13440.50;28068 B13440.64;29316 B13440.5;30227 B13440.6;33291 B13440\
      .35;33817 B13440.36;34155 B13440.7;34583 B13440.8;33860 B13440.52;35861 B13440.53;37596 \
      B13440.13;37809 B13440.14;40455 B13440.39;40543 B13440.40;40685 B13440.15;40824 B13440.1\
      6;39293 B13440.54;41485 B13440.55;41621 B13440.21;41821 B13440.22;42198 B13440.43;42321 \
      B13440.44;42540 B13440.23;42768 B13440.24;42372 B13440.56;42894 B13440.66;43008 B13440.2\
      9;43064 B13440.30;43190 B13440.47;43266 B13440.48;43311 B13440.31;43364 B13440.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11461 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2680123) 67108864, degreeTerms% "11461 1;11\
    463 -1;26716 -1;28072 -1;29318 -1;30229 -1;33293 -1;33819 -1;34157 -1;34584 -1;33860 -1;35\
    861 -1;37596 -1;37809 -1;40455 -1;40543 -1;40685 -1;40824 -1;39323 -1;41486 -1;41622 -1;41\
    822 -1;42199 -1;42322 -1;42541 -1;42769 -1;42372 -1;42894 -1;43008 -1;43064 -1;43190 -1;43\
    266 -1;43311 -1;43364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11463 B13440.0;26716 B13440.67;28072 B13440.65;29318 B13440.9;30229 B13440.10;33293 B13440.37;\
    33819 B13440.38;34157 B13440.11;34584 B13440.12;33860 B13440.52;35861 B13440.53;37596 B13440.1\
    3;37809 B13440.14;40455 B13440.39;40543 B13440.40;40685 B13440.15;40824 B13440.16;39323 B13440\
    .60;41486 B13440.61;41622 B13440.25;41822 B13440.26;42199 B13440.45;42322 B13440.46;42541 B134\
    40.27;42769 B13440.28;42372 B13440.56;42894 B13440.66;43008 B13440.29;43064 B13440.30;43190 B1\
    3440.47;43266 B13440.48;43311 B13440.31;43364 B13440.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11461 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2302865) 67108864, degreeTerms% "11461 1;1\
    1462 -1;34894 -1;35127 -1;35307 -1;35569 -1;35932 -1;36243 -1;36307 -1;36572 -1;39293 -1;4\
    1485 -1;41621 -1;41821 -1;42198 -1;42321 -1;42540 -1;42768 -1;39323 -1;41486 -1;41622 -1;4\
    1822 -1;42199 -1;42322 -1;42541 -1;42769 -1;42372 -1;42894 -1;43008 -1;43064 -1;43190 -1;4\
    3266 -1;43311 -1;43364 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11462 B13440.0;34894 B13440.58;35127 B13440.59;35307 B13440.17;35569 B13440.18;35932 B134\
      40.41;36243 B13440.42;36307 B13440.19;36572 B13440.20;39293 B13440.54;41485 B13440.55;41\
      621 B13440.21;41821 B13440.22;42198 B13440.43;42321 B13440.44;42540 B13440.23;42768 B134\
      40.24;39323 B13440.60;41486 B13440.61;41622 B13440.25;41822 B13440.26;42199 B13440.45;42\
      322 B13440.46;42541 B13440.27;42769 B13440.28;42372 B13440.56;42894 B13440.66;43008 B134\
      40.29;43064 B13440.30;43190 B13440.47;43266 B13440.48;43311 B13440.31;43364 B13440.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11468 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-955221) 67108864, degreeTerms% "11468 1;11\
    474 -1;19333 -1;20755 -1;21250 -1;21475 -1;28065 -1;30230 -1;33821 -1;34586 -1;28073 -1;30\
    235 -1;33828 -1;34590 -1;35857 -1;37814 -1;40546 -1;40832 -1;35134 -1;35576 -1;36245 -1;36\
    583 -1;41483 -1;41830 -1;42328 -1;42782 -1;41489 -1;41832 -1;42332 -1;42784 -1;42892 -1;43\
    065 -1;43267 -1;43365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11474 B13440.0;19333 B13440.62;20755 B13440.2;21250 B13440.63;21475 B13440.4;28065 B13440\
      .64;30230 B13440.6;33821 B13440.36;34586 B13440.8;28073 B13440.65;30235 B13440.10;33828 \
      B13440.38;34590 B13440.12;35857 B13440.53;37814 B13440.14;40546 B13440.40;40832 B13440.1\
      6;35134 B13440.59;35576 B13440.18;36245 B13440.68;36583 B13440.20;41483 B13440.69;41830 \
      B13440.22;42328 B13440.44;42782 B13440.24;41489 B13440.61;41832 B13440.26;42332 B13440.4\
      6;42784 B13440.28;42892 B13440.66;43065 B13440.30;43267 B13440.48;43365 B13440.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11468 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1130593) 67108864, degreeTerms% "11468 1;1\
    1473 -1;19800 -1;20755 -1;21347 -1;21475 -1;29341 -1;30230 -1;34185 -1;34586 -1;29346 -1;3\
    0235 -1;34192 -1;34590 -1;37598 -1;37814 -1;40689 -1;40832 -1;35339 -1;35576 -1;36339 -1;3\
    6583 -1;41631 -1;41830 -1;42554 -1;42782 -1;41635 -1;41832 -1;42558 -1;42784 -1;43016 -1;4\
    3065 -1;43312 -1;43365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11473 B13440.0;19800 B13440.1;20755 B13440.2;21347 B13440.3;21475 B13440.4;29341 B13440.5;3023\
    0 B13440.6;34185 B13440.7;34586 B13440.8;29346 B13440.9;30235 B13440.10;34192 B13440.11;34590 \
    B13440.12;37598 B13440.13;37814 B13440.14;40689 B13440.15;40832 B13440.16;35339 B13440.17;3557\
    6 B13440.18;36339 B13440.19;36583 B13440.20;41631 B13440.21;41830 B13440.22;42554 B13440.23;42\
    782 B13440.24;41635 B13440.25;41832 B13440.26;42558 B13440.27;42784 B13440.28;43016 B13440.29;\
    43065 B13440.30;43312 B13440.31;43365 B13440.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11468 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-950931) 67108864, degreeTerms% "11468 1;11\
    472 -1;20961 -1;21250 -1;21347 -1;21475 -1;33295 -1;33821 -1;34185 -1;34586 -1;33302 -1;33\
    828 -1;34192 -1;34590 -1;40460 -1;40546 -1;40689 -1;40832 -1;35926 -1;36245 -1;36339 -1;36\
    583 -1;42213 -1;42328 -1;42554 -1;42782 -1;42217 -1;42332 -1;42558 -1;42784 -1;43191 -1;43\
    267 -1;43312 -1;43365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11472 B13440.0;20961 B13440.33;21250 B13440.63;21347 B13440.3;21475 B13440.4;33295 B13440\
      .35;33821 B13440.36;34185 B13440.7;34586 B13440.8;33302 B13440.37;33828 B13440.38;34192 \
      B13440.11;34590 B13440.12;40460 B13440.39;40546 B13440.40;40689 B13440.15;40832 B13440.1\
      6;35926 B13440.41;36245 B13440.68;36339 B13440.19;36583 B13440.20;42213 B13440.43;42328 \
      B13440.44;42554 B13440.23;42782 B13440.24;42217 B13440.45;42332 B13440.46;42558 B13440.2\
      7;42784 B13440.28;43191 B13440.47;43267 B13440.48;43312 B13440.31;43365 B13440.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11468 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-593503) 33554432, degreeTerms% "11468 1;11\
    471 -1;26673 -1;28065 -1;29341 -1;30230 -1;33295 -1;33821 -1;34185 -1;34586 -1;33853 -1;35\
    857 -1;37598 -1;37814 -1;40460 -1;40546 -1;40689 -1;40832 -1;39290 -1;41483 -1;41631 -1;41\
    830 -1;42213 -1;42328 -1;42554 -1;42782 -1;42367 -1;42892 -1;43016 -1;43065 -1;43191 -1;43\
    267 -1;43312 -1;43365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11471 B13440.0;26673 B13440.50;28065 B13440.64;29341 B13440.5;30230 B13440.6;33295 B13440\
      .35;33821 B13440.36;34185 B13440.7;34586 B13440.8;33853 B13440.52;35857 B13440.53;37598 \
      B13440.13;37814 B13440.14;40460 B13440.39;40546 B13440.40;40689 B13440.15;40832 B13440.1\
      6;39290 B13440.54;41483 B13440.69;41631 B13440.21;41830 B13440.22;42213 B13440.43;42328 \
      B13440.44;42554 B13440.23;42782 B13440.24;42367 B13440.56;42892 B13440.66;43016 B13440.2\
      9;43065 B13440.30;43191 B13440.47;43267 B13440.48;43312 B13440.31;43365 B13440.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11468 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-884289) 67108864, degreeTerms% "11468 1;11\
    470 -1;26717 -1;28073 -1;29346 -1;30235 -1;33302 -1;33828 -1;34192 -1;34590 -1;33853 -1;35\
    857 -1;37598 -1;37814 -1;40460 -1;40546 -1;40689 -1;40832 -1;39344 -1;41489 -1;41635 -1;41\
    832 -1;42217 -1;42332 -1;42558 -1;42784 -1;42367 -1;42892 -1;43016 -1;43065 -1;43191 -1;43\
    267 -1;43312 -1;43365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11470 B13440.0;26717 B13440.67;28073 B13440.65;29346 B13440.9;30235 B13440.10;33302 B13440.37;\
    33828 B13440.38;34192 B13440.11;34590 B13440.12;33853 B13440.52;35857 B13440.53;37598 B13440.1\
    3;37814 B13440.14;40460 B13440.39;40546 B13440.40;40689 B13440.15;40832 B13440.16;39344 B13440\
    .60;41489 B13440.61;41635 B13440.25;41832 B13440.26;42217 B13440.45;42332 B13440.46;42558 B134\
    40.27;42784 B13440.28;42367 B13440.56;42892 B13440.66;43016 B13440.29;43065 B13440.30;43191 B1\
    3440.47;43267 B13440.48;43312 B13440.31;43365 B13440.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13456


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11468 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-640073) 33554432, degreeTerms% "11468 1;11469 -\
    1;34901 -1;35134 -1;35339 -1;35576 -1;35926 -1;36245 -1;36339 -1;36583 -1;39290 -1;41483 -1;41\
    631 -1;41830 -1;42213 -1;42328 -1;42554 -1;42782 -1;39344 -1;41489 -1;41635 -1;41832 -1;42217 \
    -1;42332 -1;42558 -1;42784 -1;42367 -1;42892 -1;43016 -1;43065 -1;43191 -1;43267 -1;43312 -1;4\
    3365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11469 B13440.0;34901 B13440.58;35134 B13440.59;35339 B13440.17;35576 B13440.18;35926 B134\
      40.41;36245 B13440.68;36339 B13440.19;36583 B13440.20;39290 B13440.54;41483 B13440.69;41\
      631 B13440.21;41830 B13440.22;42213 B13440.43;42328 B13440.44;42554 B13440.23;42782 B134\
      40.24;39344 B13440.60;41489 B13440.61;41635 B13440.25;41832 B13440.26;42217 B13440.45;42\
      332 B13440.46;42558 B13440.27;42784 B13440.28;42367 B13440.56;42892 B13440.66;43016 B134\
      40.29;43065 B13440.30;43191 B13440.47;43267 B13440.48;43312 B13440.31;43365 B13440.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11475 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-195193) 8388608, degreeTerms% "11475 1;1148\
    0 -1;19334 -1;20756 -1;21251 -1;21476 -1;28069 -2;30232 -2;33823 -2;34588 -2;35859 -1;3781\
    5 -1;40547 -1;40833 -1;35135 -1;35577 -1;36246 -1;36584 -1;41488 -2;41831 -2;42329 -2;4278\
    3 -2;42893 -1;43066 -1;43268 -1;43366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11480 B13440.0;19334 B13440.62;20756 B13440.2;21251 B13440.63;21476 B13440.4;28069 B13440\
      .64;30232 B13440.6;33823 B13440.36;34588 B13440.8;28069 B13440.70;30232 B13440.10;33823 \
      B13440.38;34588 B13440.12;35859 B13440.53;37815 B13440.14;40547 B13440.40;40833 B13440.1\
      6;35135 B13440.59;35577 B13440.18;36246 B13440.68;36584 B13440.20;41488 B13440.69;41831 \
      B13440.22;42329 B13440.44;42783 B13440.24;41488 B13440.71;41831 B13440.26;42329 B13440.4\
      6;42783 B13440.28;42893 B13440.66;43066 B13440.30;43268 B13440.48;43366 B13440.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11475 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-620431) 33554432, degreeTerms% "11475 1;11479 -\
    1;19801 -1;20756 -1;21348 -1;21476 -1;29343 -2;30232 -2;34187 -2;34588 -2;37600 -1;37815 -1;40\
    690 -1;40833 -1;35340 -1;35577 -1;36340 -1;36584 -1;41632 -2;41831 -2;42555 -2;42783 -2;43017 \
    -1;43066 -1;43313 -1;43366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11479 B13440.0;19801 B13440.1;20756 B13440.2;21348 B13440.3;21476 B13440.4;29343 B13440.5;3023\
    2 B13440.6;34187 B13440.7;34588 B13440.8;29343 B13440.9;30232 B13440.10;34187 B13440.11;34588 \
    B13440.12;37600 B13440.13;37815 B13440.14;40690 B13440.15;40833 B13440.16;35340 B13440.17;3557\
    7 B13440.18;36340 B13440.19;36584 B13440.20;41632 B13440.21;41831 B13440.22;42555 B13440.23;42\
    783 B13440.24;41632 B13440.25;41831 B13440.26;42555 B13440.27;42783 B13440.28;43017 B13440.29;\
    43066 B13440.30;43313 B13440.31;43366 B13440.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11475 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-522451) 16777216, degreeTerms% "11475 1;11478 -\
    1;20962 -1;21251 -1;21348 -1;21476 -1;33297 -2;33823 -2;34187 -2;34588 -2;40461 -1;40547 -1;40\
    690 -1;40833 -1;35927 -1;36246 -1;36340 -1;36584 -1;42214 -2;42329 -2;42555 -2;42783 -2;43192 \
    -1;43268 -1;43313 -1;43366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11478 B13440.0;20962 B13440.33;21251 B13440.63;21348 B13440.3;21476 B13440.4;33297 B13440\
      .35;33823 B13440.36;34187 B13440.7;34588 B13440.8;33297 B13440.37;33823 B13440.38;34187 \
      B13440.11;34588 B13440.12;40461 B13440.39;40547 B13440.40;40690 B13440.15;40833 B13440.1\
      6;35927 B13440.41;36246 B13440.68;36340 B13440.19;36584 B13440.20;42214 B13440.43;42329 \
      B13440.44;42555 B13440.23;42783 B13440.24;42214 B13440.45;42329 B13440.46;42555 B13440.2\
      7;42783 B13440.28;43192 B13440.47;43268 B13440.48;43313 B13440.31;43366 B13440.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11475 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1000205) 67108864, degreeTerms% "11475 1;11\
    477 -1;26681 -1;28069 -1;29343 -1;30232 -1;33297 -1;33823 -1;34187 -1;34588 -1;33855 -1;35\
    859 -1;37600 -1;37815 -1;40461 -1;40547 -1;40690 -1;40833 -1;39299 -1;41488 -1;41632 -1;41\
    831 -1;42214 -1;42329 -1;42555 -1;42783 -1;42368 -1;42893 -1;43017 -1;43066 -1;43192 -1;43\
    268 -1;43313 -1;43366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11477 B13440.49;26681 B13440.50;28069 B13440.64;29343 B13440.5;30232 B13440.6;33297 B13440.35;\
    33823 B13440.36;34187 B13440.7;34588 B13440.8;33855 B13440.52;35859 B13440.53;37600 B13440.13;\
    37815 B13440.14;40461 B13440.39;40547 B13440.40;40690 B13440.15;40833 B13440.16;39299 B13440.5\
    4;41488 B13440.69;41632 B13440.21;41831 B13440.22;42214 B13440.43;42329 B13440.44;42555 B13440\
    .23;42783 B13440.24;42368 B13440.56;42893 B13440.66;43017 B13440.29;43066 B13440.30;43192 B134\
    40.47;43268 B13440.48;43313 B13440.31;43366 B13440.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1000205) 67108864, degreeTerms% "11475 1;11\
    477 -1;26681 -1;28069 -1;29343 -1;30232 -1;33297 -1;33823 -1;34187 -1;34588 -1;33855 -1;35\
    859 -1;37600 -1;37815 -1;40461 -1;40547 -1;40690 -1;40833 -1;39299 -1;41488 -1;41632 -1;41\
    831 -1;42214 -1;42329 -1;42555 -1;42783 -1;42368 -1;42893 -1;43017 -1;43066 -1;43192 -1;43\
    268 -1;43313 -1;43366 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11475 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-627429) 33554432, degreeTerms% "11475 1;11476 -\
    1;34902 -1;35135 -1;35340 -1;35577 -1;35927 -1;36246 -1;36340 -1;36584 -1;39299 -2;41488 -2;41\
    632 -2;41831 -2;42214 -2;42329 -2;42555 -2;42783 -2;42368 -1;42893 -1;43017 -1;43066 -1;43192 \
    -1;43268 -1;43313 -1;43366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11476 B13440.0;34902 B13440.58;35135 B13440.59;35340 B13440.17;35577 B13440.18;35927 B134\
      40.41;36246 B13440.68;36340 B13440.19;36584 B13440.20;39299 B13440.54;41488 B13440.69;41\
      632 B13440.21;41831 B13440.22;42214 B13440.43;42329 B13440.44;42555 B13440.23;42783 B134\
      40.24;39299 B13440.60;41488 B13440.71;41632 B13440.25;41831 B13440.26;42214 B13440.45;42\
      329 B13440.46;42555 B13440.27;42783 B13440.28;42368 B13440.56;42893 B13440.66;43017 B134\
      40.29;43066 B13440.30;43192 B13440.47;43268 B13440.48;43313 B13440.31;43366 B13440.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11481 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-720549) 33554432, degreeTerms% "11481 1;11486 -\
    1;19802 -1;20757 -1;21300 -1;21477 -1;29503 -2;30236 -2;34195 -2;34593 -2;37709 -1;37816 -1;40\
    693 -1;40834 -1;35343 -1;35580 -1;36282 -1;36587 -1;41637 -2;41833 -2;42560 -2;42785 -2;43138 \
    -1;43280 -1;43395 -1;43469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11486 B13440.72;19802 B13440.73;20757 B13440.74;21300 B13440.75;21477 B13440.76;29503 B13440.7\
    7;30236 B13440.78;34195 B13440.79;34593 B13440.80;29503 B13440.81;30236 B13440.82;34195 B13440\
    .83;34593 B13440.84;37709 B13440.85;37816 B13440.86;40693 B13440.87;40834 B13440.88;35343 B134\
    40.89;35580 B13440.90;36282 B13440.91;36587 B13440.92;41637 B13440.93;41833 B13440.94;42560 B1\
    3440.95;42785 B13440.96;41637 B13440.97;41833 B13440.98;42560 B13440.99;42785 B13440.100;4313\
    8 B13440.101;43280 B13440.102;43395 B13440.103;43469 B13440.104"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11481 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1427577) 67108864, degreeTerms% "11481 1;11485 \
    -1;19831 -1;20757 -1;21333 -1;21477 -1;29548 -2;30236 -2;34250 -2;34593 -2;37738 -1;37816 -1;4\
    0731 -1;40834 -1;35376 -1;35580 -1;36319 -1;36587 -1;41692 -2;41833 -2;42620 -2;42785 -2;4316\
    6 -1;43280 -1;43423 -1;43469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11485 B13440.72;19831 B13440.105;20757 B13440.74;21333 B13440.106;21477 B13440.76;29548 B13440\
    .107;30236 B13440.78;34250 B13440.108;34593 B13440.80;29548 B13440.109;30236 B13440.82;34250 B\
    13440.110;34593 B13440.84;37738 B13440.111;37816 B13440.86;40731 B13440.112;40834 B13440.88;35\
    376 B13440.113;35580 B13440.90;36319 B13440.114;36587 B13440.92;41692 B13440.115;41833 B13440.\
    94;42620 B13440.116;42785 B13440.96;41692 B13440.117;41833 B13440.98;42620 B13440.118;42785 B1\
    3440.100;43166 B13440.119;43280 B13440.102;43423 B13440.120;43469 B13440.104"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11481 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-530725) 33554432, degreeTerms% "11481 1;11484 -\
    1;20857 -1;21300 -1;21333 -1;21477 -1;33831 -2;34195 -2;34250 -2;34593 -2;40550 -1;40693 -1;40\
    731 -1;40834 -1;35726 -1;36282 -1;36319 -1;36587 -1;42334 -2;42560 -2;42620 -2;42785 -2;43367 \
    -1;43395 -1;43423 -1;43469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11484 B13440.72;20857 B13440.121;21300 B13440.75;21333 B13440.106;21477 B13440.76;33831 B13440\
    .122;34195 B13440.79;34250 B13440.108;34593 B13440.80;33831 B13440.123;34195 B13440.83;34250 B\
    13440.110;34593 B13440.84;40550 B13440.124;40693 B13440.87;40731 B13440.112;40834 B13440.88;35\
    726 B13440.125;36282 B13440.91;36319 B13440.114;36587 B13440.92;42334 B13440.126;42560 B13440.\
    95;42620 B13440.116;42785 B13440.96;42334 B13440.127;42560 B13440.99;42620 B13440.118;42785 B1\
    3440.100;43367 B13440.128;43395 B13440.103;43423 B13440.120;43469 B13440.104"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11481 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (459997) 67108864, degreeTerms% "11481 1;11483 -\
    1;28930 -1;29503 -1;29548 -1;30236 -1;33831 -1;34195 -1;34250 -1;34593 -1;37502 -1;37709 -1;37\
    738 -1;37816 -1;40550 -1;40693 -1;40731 -1;40834 -1;40405 -1;41637 -1;41692 -1;41833 -1;42334 \
    -1;42560 -1;42620 -1;42785 -1;43067 -1;43138 -1;43166 -1;43280 -1;43367 -1;43395 -1;43423 -1;4\
    3469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11483 B13440.129;28930 B13440.130;29503 B13440.77;29548 B13440.107;30236 B13440.78;33831 B1344\
    0.122;34195 B13440.79;34250 B13440.108;34593 B13440.80;37502 B13440.131;37709 B13440.85;37738 \
    B13440.111;37816 B13440.86;40550 B13440.124;40693 B13440.87;40731 B13440.112;40834 B13440.88;4\
    0405 B13440.132;41637 B13440.93;41692 B13440.115;41833 B13440.94;42334 B13440.126;42560 B13440\
    .95;42620 B13440.116;42785 B13440.96;43067 B13440.133;43138 B13440.101;43166 B13440.119;43280 \
    B13440.102;43367 B13440.128;43395 B13440.103;43423 B13440.120;43469 B13440.104"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (459997) 67108864, degreeTerms% "11481 1;11483 -\
    1;28930 -1;29503 -1;29548 -1;30236 -1;33831 -1;34195 -1;34250 -1;34593 -1;37502 -1;37709 -1;37\
    738 -1;37816 -1;40550 -1;40693 -1;40731 -1;40834 -1;40405 -1;41637 -1;41692 -1;41833 -1;42334 \
    -1;42560 -1;42620 -1;42785 -1;43067 -1;43138 -1;43166 -1;43280 -1;43367 -1;43395 -1;43423 -1;4\
    3469 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11481 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-916347) 67108864, degreeTerms% "11481 1;11482 \
    -1;35138 -1;35343 -1;35376 -1;35580 -1;35726 -1;36282 -1;36319 -1;36587 -1;40405 -2;41637 -2;4\
    1692 -2;41833 -2;42334 -2;42560 -2;42620 -2;42785 -2;43067 -1;43138 -1;43166 -1;43280 -1;4336\
    7 -1;43395 -1;43423 -1;43469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11482 B13440.72;35138 B13440.134;35343 B13440.89;35376 B13440.113;35580 B13440.90;35726 B13440\
    .125;36282 B13440.91;36319 B13440.114;36587 B13440.92;40405 B13440.132;41637 B13440.93;41692 B\
    13440.115;41833 B13440.94;42334 B13440.126;42560 B13440.95;42620 B13440.116;42785 B13440.96;40\
    405 B13440.135;41637 B13440.97;41692 B13440.117;41833 B13440.98;42334 B13440.127;42560 B13440.\
    99;42620 B13440.118;42785 B13440.100;43067 B13440.133;43138 B13440.101;43166 B13440.119;43280 \
    B13440.102;43367 B13440.128;43395 B13440.103;43423 B13440.120;43469 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11487 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-365585) 16777216, degreeTerms% "11487 1;11\
    493 -1;19803 -1;20758 -1;21301 -1;21478 -1;29492 -1;30237 -1;34196 -1;34594 -1;29504 -1;30\
    239 -1;34198 -1;34595 -1;37698 -1;37818 -1;40695 -1;40836 -1;35346 -1;35582 -1;36285 -1;36\
    590 -1;41639 -1;41835 -1;42562 -1;42787 -1;41641 -1;41837 -1;42564 -1;42789 -1;43139 -1;43\
    281 -1;43396 -1;43470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11493 B13440.72;19803 B13440.73;20758 B13440.74;21301 B13440.75;21478 B13440.76;29492 B13440.7\
    7;30237 B13440.78;34196 B13440.79;34594 B13440.80;29504 B13440.81;30239 B13440.82;34198 B13440\
    .83;34595 B13440.84;37698 B13440.85;37818 B13440.136;40695 B13440.87;40836 B13440.88;35346 B13\
    440.89;35582 B13440.90;36285 B13440.91;36590 B13440.92;41639 B13440.93;41835 B13440.94;42562 B\
    13440.95;42787 B13440.96;41641 B13440.97;41837 B13440.98;42564 B13440.99;42789 B13440.100;4313\
    9 B13440.101;43281 B13440.102;43396 B13440.103;43470 B13440.104"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11487 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-105841) 4194304, degreeTerms% "11487 1;11492 -\
    1;19832 -1;20758 -1;21336 -1;21478 -1;29542 -1;30237 -1;34251 -1;34594 -1;29549 -1;30239 -1;34\
    252 -1;34595 -1;37732 -1;37818 -1;40732 -1;40836 -1;35378 -1;35582 -1;36323 -1;36590 -1;41693 \
    -1;41835 -1;42621 -1;42787 -1;41695 -1;41837 -1;42623 -1;42789 -1;43167 -1;43281 -1;43424 -1;4\
    3470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11492 B13440.72;19832 B13440.105;20758 B13440.74;21336 B13440.106;21478 B13440.76;29542 B13440\
    .107;30237 B13440.78;34251 B13440.108;34594 B13440.80;29549 B13440.109;30239 B13440.82;34252 B\
    13440.110;34595 B13440.84;37732 B13440.111;37818 B13440.136;40732 B13440.112;40836 B13440.88;3\
    5378 B13440.113;35582 B13440.90;36323 B13440.114;36590 B13440.92;41693 B13440.115;41835 B13440\
    .94;42621 B13440.116;42787 B13440.96;41695 B13440.117;41837 B13440.98;42623 B13440.118;42789 B\
    13440.100;43167 B13440.119;43281 B13440.102;43424 B13440.120;43470 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11487 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-457249) 16777216, degreeTerms% "11487 1;11\
    491 -1;20861 -1;21301 -1;21336 -1;21478 -1;33832 -1;34196 -1;34251 -1;34594 -1;33833 -1;34\
    198 -1;34252 -1;34595 -1;40551 -1;40695 -1;40732 -1;40836 -1;35731 -1;36285 -1;36323 -1;36\
    590 -1;42335 -1;42562 -1;42621 -1;42787 -1;42337 -1;42564 -1;42623 -1;42789 -1;43368 -1;43\
    396 -1;43424 -1;43470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11491 B13440.72;20861 B13440.121;21301 B13440.75;21336 B13440.106;21478 B13440.76;33832 B13440\
    .122;34196 B13440.79;34251 B13440.108;34594 B13440.80;33833 B13440.123;34198 B13440.83;34252 B\
    13440.110;34595 B13440.84;40551 B13440.124;40695 B13440.87;40732 B13440.112;40836 B13440.88;35\
    731 B13440.125;36285 B13440.91;36323 B13440.114;36590 B13440.92;42335 B13440.126;42562 B13440.\
    95;42621 B13440.116;42787 B13440.96;42337 B13440.127;42564 B13440.99;42623 B13440.118;42789 B1\
    3440.100;43368 B13440.128;43396 B13440.103;43424 B13440.120;43470 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13472


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11487 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1436649) 67108864, degreeTerms% "11487 1;11\
    490 -1;28920 -1;29492 -1;29542 -1;30237 -1;33832 -1;34196 -1;34251 -1;34594 -1;37497 -1;37\
    698 -1;37732 -1;37818 -1;40551 -1;40695 -1;40732 -1;40836 -1;40380 -1;41639 -1;41693 -1;41\
    835 -1;42335 -1;42562 -1;42621 -1;42787 -1;43068 -1;43139 -1;43167 -1;43281 -1;43368 -1;43\
    396 -1;43424 -1;43470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11490 B13440.72;28920 B13440.130;29492 B13440.77;29542 B13440.107;30237 B13440.78;33832 B13440\
    .122;34196 B13440.79;34251 B13440.108;34594 B13440.80;37497 B13440.131;37698 B13440.85;37732 B\
    13440.111;37818 B13440.136;40551 B13440.124;40695 B13440.87;40732 B13440.112;40836 B13440.88;4\
    0380 B13440.132;41639 B13440.93;41693 B13440.115;41835 B13440.94;42335 B13440.126;42562 B13440\
    .95;42621 B13440.116;42787 B13440.96;43068 B13440.133;43139 B13440.101;43167 B13440.119;43281 \
    B13440.102;43368 B13440.128;43396 B13440.103;43424 B13440.120;43470 B13440.104"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11487 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-785745) 67108864, degreeTerms% "11487 1;11489 -\
    1;28931 -1;29504 -1;29549 -1;30239 -1;33833 -1;34198 -1;34252 -1;34595 -1;37497 -1;37698 -1;37\
    732 -1;37818 -1;40551 -1;40695 -1;40732 -1;40836 -1;40407 -1;41641 -1;41695 -1;41837 -1;42337 \
    -1;42564 -1;42623 -1;42789 -1;43068 -1;43139 -1;43167 -1;43281 -1;43368 -1;43396 -1;43424 -1;4\
    3470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11489 B13440.72;28931 B13440.137;29504 B13440.81;29549 B13440.109;30239 B13440.82;33833 B13440\
    .123;34198 B13440.83;34252 B13440.110;34595 B13440.84;37497 B13440.131;37698 B13440.85;37732 B\
    13440.111;37818 B13440.136;40551 B13440.124;40695 B13440.87;40732 B13440.112;40836 B13440.88;4\
    0407 B13440.135;41641 B13440.97;41695 B13440.117;41837 B13440.98;42337 B13440.127;42564 B13440\
    .99;42623 B13440.118;42789 B13440.100;43068 B13440.133;43139 B13440.101;43167 B13440.119;4328\
    1 B13440.102;43368 B13440.128;43396 B13440.103;43424 B13440.120;43470 B13440.104"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11487 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-883387) 67108864, degreeTerms% "11487 1;11488 -\
    1;35140 -1;35346 -1;35378 -1;35582 -1;35731 -1;36285 -1;36323 -1;36590 -1;40380 -1;41639 -1;41\
    693 -1;41835 -1;42335 -1;42562 -1;42621 -1;42787 -1;40407 -1;41641 -1;41695 -1;41837 -1;42337 \
    -1;42564 -1;42623 -1;42789 -1;43068 -1;43139 -1;43167 -1;43281 -1;43368 -1;43396 -1;43424 -1;4\
    3470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11488 B13440.72;35140 B13440.134;35346 B13440.89;35378 B13440.113;35582 B13440.90;35731 B13440\
    .125;36285 B13440.91;36323 B13440.114;36590 B13440.92;40380 B13440.132;41639 B13440.93;41693 B\
    13440.115;41835 B13440.94;42335 B13440.126;42562 B13440.95;42621 B13440.116;42787 B13440.96;40\
    407 B13440.135;41641 B13440.97;41695 B13440.117;41837 B13440.98;42337 B13440.127;42564 B13440.\
    99;42623 B13440.118;42789 B13440.100;43068 B13440.133;43139 B13440.101;43167 B13440.119;43281 \
    B13440.102;43368 B13440.128;43396 B13440.103;43424 B13440.120;43470 B13440.104"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11494 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-750537) 67108864, degreeTerms% "11494 1;11499 -\
    1;19804 -1;20759 -1;21302 -1;21479 -1;29506 -2;30240 -2;34199 -2;34596 -2;37711 -1;37819 -1;40\
    696 -1;40837 -1;35344 -1;35581 -1;36283 -1;36589 -1;41640 -2;41836 -2;42563 -2;42788 -2;43140 \
    -1;43282 -1;43397 -1;43471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11499 B13440.72;19804 B13440.73;20759 B13440.74;21302 B13440.75;21479 B13440.76;29506 B13440.7\
    7;30240 B13440.78;34199 B13440.79;34596 B13440.80;29506 B13440.81;30240 B13440.82;34199 B13440\
    .83;34596 B13440.84;37711 B13440.85;37819 B13440.86;40696 B13440.87;40837 B13440.88;35344 B134\
    40.89;35581 B13440.90;36283 B13440.91;36589 B13440.92;41640 B13440.93;41836 B13440.94;42563 B1\
    3440.95;42788 B13440.96;41640 B13440.97;41836 B13440.98;42563 B13440.99;42788 B13440.100;4314\
    0 B13440.101;43282 B13440.102;43397 B13440.103;43471 B13440.104"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11494 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-111047) 8388608, degreeTerms% "11494 1;1149\
    8 -1;19833 -1;20759 -1;21337 -1;21479 -1;29550 -2;30240 -2;34253 -2;34596 -2;37739 -1;3781\
    9 -1;40733 -1;40837 -1;35377 -1;35581 -1;36322 -1;36589 -1;41694 -2;41836 -2;42622 -2;4278\
    8 -2;43168 -1;43282 -1;43425 -1;43471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11498 B13440.72;19833 B13440.105;20759 B13440.74;21337 B13440.106;21479 B13440.76;29550 B13440\
    .107;30240 B13440.78;34253 B13440.108;34596 B13440.80;29550 B13440.109;30240 B13440.82;34253 B\
    13440.110;34596 B13440.84;37739 B13440.111;37819 B13440.86;40733 B13440.112;40837 B13440.88;35\
    377 B13440.113;35581 B13440.90;36322 B13440.114;36589 B13440.92;41694 B13440.115;41836 B13440.\
    94;42622 B13440.116;42788 B13440.96;41694 B13440.117;41836 B13440.98;42622 B13440.118;42788 B1\
    3440.100;43168 B13440.119;43282 B13440.102;43425 B13440.120;43471 B13440.104"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11494 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-31469) 2097152, degreeTerms% "11494 1;1149\
    7 -1;20862 -1;21302 -1;21337 -1;21479 -1;33834 -2;34199 -2;34253 -2;34596 -2;40552 -1;4069\
    6 -1;40733 -1;40837 -1;35730 -1;36283 -1;36322 -1;36589 -1;42336 -2;42563 -2;42622 -2;4278\
    8 -2;43369 -1;43397 -1;43425 -1;43471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11497 B13440.72;20862 B13440.121;21302 B13440.75;21337 B13440.106;21479 B13440.76;33834 B13440\
    .122;34199 B13440.79;34253 B13440.108;34596 B13440.80;33834 B13440.123;34199 B13440.83;34253 B\
    13440.110;34596 B13440.84;40552 B13440.124;40696 B13440.87;40733 B13440.112;40837 B13440.88;35\
    730 B13440.125;36283 B13440.91;36322 B13440.114;36589 B13440.92;42336 B13440.126;42563 B13440.\
    95;42622 B13440.116;42788 B13440.96;42336 B13440.127;42563 B13440.99;42622 B13440.118;42788 B1\
    3440.100;43369 B13440.128;43397 B13440.103;43425 B13440.120;43471 B13440.104"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11494 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-165621) 33554432, degreeTerms% "11494 1;11496 -\
    1;28932 -1;29506 -1;29550 -1;30240 -1;33834 -1;34199 -1;34253 -1;34596 -1;37503 -1;37711 -1;37\
    739 -1;37819 -1;40552 -1;40696 -1;40733 -1;40837 -1;40394 -1;41640 -1;41694 -1;41836 -1;42336 \
    -1;42563 -1;42622 -1;42788 -1;43069 -1;43140 -1;43168 -1;43282 -1;43369 -1;43397 -1;43425 -1;4\
    3471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11496 B13440.129;28932 B13440.130;29506 B13440.77;29550 B13440.107;30240 B13440.78;33834 B1344\
    0.122;34199 B13440.79;34253 B13440.108;34596 B13440.80;37503 B13440.131;37711 B13440.85;37739 \
    B13440.111;37819 B13440.86;40552 B13440.124;40696 B13440.87;40733 B13440.112;40837 B13440.88;4\
    0394 B13440.132;41640 B13440.93;41694 B13440.115;41836 B13440.94;42336 B13440.126;42563 B13440\
    .95;42622 B13440.116;42788 B13440.96;43069 B13440.133;43140 B13440.101;43168 B13440.119;43282 \
    B13440.102;43369 B13440.128;43397 B13440.103;43425 B13440.120;43471 B13440.104"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-165621) 33554432, degreeTerms% "11494 1;11496 -\
    1;28932 -1;29506 -1;29550 -1;30240 -1;33834 -1;34199 -1;34253 -1;34596 -1;37503 -1;37711 -1;37\
    739 -1;37819 -1;40552 -1;40696 -1;40733 -1;40837 -1;40394 -1;41640 -1;41694 -1;41836 -1;42336 \
    -1;42563 -1;42622 -1;42788 -1;43069 -1;43140 -1;43168 -1;43282 -1;43369 -1;43397 -1;43425 -1;4\
    3471 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11494 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-94491) 16777216, degreeTerms% "11494 1;1149\
    5 -1;35139 -1;35344 -1;35377 -1;35581 -1;35730 -1;36283 -1;36322 -1;36589 -1;40394 -2;4164\
    0 -2;41694 -2;41836 -2;42336 -2;42563 -2;42622 -2;42788 -2;43069 -1;43140 -1;43168 -1;4328\
    2 -1;43369 -1;43397 -1;43425 -1;43471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11495 B13440.72;35139 B13440.134;35344 B13440.89;35377 B13440.113;35581 B13440.90;35730 B13440\
    .125;36283 B13440.91;36322 B13440.114;36589 B13440.92;40394 B13440.132;41640 B13440.93;41694 B\
    13440.115;41836 B13440.94;42336 B13440.126;42563 B13440.95;42622 B13440.116;42788 B13440.96;40\
    394 B13440.135;41640 B13440.97;41694 B13440.117;41836 B13440.98;42336 B13440.127;42563 B13440.\
    99;42622 B13440.118;42788 B13440.100;43069 B13440.133;43140 B13440.101;43168 B13440.119;43282 \
    B13440.102;43369 B13440.128;43397 B13440.103;43425 B13440.120;43471 B13440.104"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11500 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (69365) 33554432, degreeTerms% "11500 1;1150\
    4 -1;19806 -1;20760 -1;21304 -1;21480 -1;29508 -2;30241 -2;34200 -2;34597 -2;37713 -1;3782\
    0 -1;40697 -1;40838 -1;35347 -1;35583 -1;36286 -1;36591 -1;41642 -2;41838 -2;42565 -2;4279\
    0 -2;43141 -1;43283 -1;43401 -1;43472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11504 B13440.138;19806 B13440.73;20760 B13440.74;21304 B13440.75;21480 B13440.76;29508 B13440.\
    77;30241 B13440.78;34200 B13440.79;34597 B13440.80;29508 B13440.81;30241 B13440.82;34200 B1344\
    0.83;34597 B13440.84;37713 B13440.85;37820 B13440.86;40697 B13440.87;40838 B13440.88;35347 B13\
    440.89;35583 B13440.90;36286 B13440.91;36591 B13440.92;41642 B13440.93;41838 B13440.94;42565 B\
    13440.95;42790 B13440.96;41642 B13440.97;41838 B13440.98;42565 B13440.99;42790 B13440.100;4314\
    1 B13440.101;43283 B13440.102;43401 B13440.103;43472 B13440.104"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (69365) 33554432, degreeTerms% "11500 1;1150\
    4 -1;19806 -1;20760 -1;21304 -1;21480 -1;29508 -2;30241 -2;34200 -2;34597 -2;37713 -1;3782\
    0 -1;40697 -1;40838 -1;35347 -1;35583 -1;36286 -1;36591 -1;41642 -2;41838 -2;42565 -2;4279\
    0 -2;43141 -1;43283 -1;43401 -1;43472 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11500 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-280447) 33554432, degreeTerms% "11500 1;11503 \
    -1;20858 -1;21304 -2;21480 -1;33835 -2;34200 -4;34597 -2;40553 -1;40697 -2;40838 -1;35727 -1;3\
    6286 -2;36591 -1;42338 -2;42565 -4;42790 -2;43370 -1;43401 -2;43472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11503 B13440.72;20858 B13440.121;21304 B13440.75;21304 B13440.106;21480 B13440.76;33835 B13440\
    .122;34200 B13440.79;34200 B13440.108;34597 B13440.80;33835 B13440.123;34200 B13440.83;34200 B\
    13440.110;34597 B13440.84;40553 B13440.124;40697 B13440.87;40697 B13440.112;40838 B13440.88;35\
    727 B13440.125;36286 B13440.91;36286 B13440.114;36591 B13440.92;42338 B13440.126;42565 B13440.\
    95;42565 B13440.116;42790 B13440.96;42338 B13440.127;42565 B13440.99;42565 B13440.118;42790 B1\
    3440.100;43370 B13440.128;43401 B13440.103;43401 B13440.120;43472 B13440.104"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11500 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (401137) 67108864, degreeTerms% "11500 1;11502 -\
    1;28933 -1;29508 -2;30241 -1;33835 -1;34200 -2;34597 -1;37504 -1;37713 -2;37820 -1;40553 -1;40\
    697 -2;40838 -1;40406 -1;41642 -2;41838 -1;42338 -1;42565 -2;42790 -1;43070 -1;43141 -2;43283 \
    -1;43370 -1;43401 -2;43472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11502 B13440.129;28933 B13440.130;29508 B13440.77;29508 B13440.107;30241 B13440.78;33835 B1344\
    0.122;34200 B13440.79;34200 B13440.108;34597 B13440.80;37504 B13440.131;37713 B13440.85;37713 \
    B13440.111;37820 B13440.86;40553 B13440.124;40697 B13440.87;40697 B13440.112;40838 B13440.88;4\
    0406 B13440.132;41642 B13440.93;41642 B13440.115;41838 B13440.94;42338 B13440.126;42565 B13440\
    .95;42565 B13440.116;42790 B13440.96;43070 B13440.133;43141 B13440.101;43141 B13440.119;43283 \
    B13440.102;43370 B13440.128;43401 B13440.103;43401 B13440.120;43472 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (401137) 67108864, degreeTerms% "11500 1;11502 -\
    1;28933 -1;29508 -2;30241 -1;33835 -1;34200 -2;34597 -1;37504 -1;37713 -2;37820 -1;40553 -1;40\
    697 -2;40838 -1;40406 -1;41642 -2;41838 -1;42338 -1;42565 -2;42790 -1;43070 -1;43141 -2;43283 \
    -1;43370 -1;43401 -2;43472 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11500 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-19829) 8388608, degreeTerms% "11500 1;1150\
    1 -1;35141 -1;35347 -2;35583 -1;35727 -1;36286 -2;36591 -1;40406 -2;41642 -4;41838 -2;4233\
    8 -2;42565 -4;42790 -2;43070 -1;43141 -2;43283 -1;43370 -1;43401 -2;43472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11501 B13440.72;35141 B13440.134;35347 B13440.89;35347 B13440.113;35583 B13440.90;35727 B13440\
    .125;36286 B13440.91;36286 B13440.114;36591 B13440.92;40406 B13440.132;41642 B13440.93;41642 B\
    13440.115;41838 B13440.94;42338 B13440.126;42565 B13440.95;42565 B13440.116;42790 B13440.96;40\
    406 B13440.135;41642 B13440.97;41642 B13440.117;41838 B13440.98;42338 B13440.127;42565 B13440.\
    99;42565 B13440.118;42790 B13440.100;43070 B13440.133;43141 B13440.101;43141 B13440.119;43283 \
    B13440.102;43370 B13440.128;43401 B13440.103;43401 B13440.120;43472 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11505 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-123927) 67108864, degreeTerms% "11505 1;11\
    511 -1;19807 -1;20761 -1;21307 -1;21481 -1;29507 -1;30242 -1;34201 -1;34598 -1;29509 -1;30\
    244 -1;34202 -1;34599 -1;37712 -1;37822 -1;40698 -1;40840 -1;35349 -1;35585 -1;36290 -1;36\
    594 -1;41643 -1;41840 -1;42566 -1;42792 -1;41645 -1;41842 -1;42568 -1;42794 -1;43142 -1;43\
    284 -1;43402 -1;43473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11511 B13440.72;19807 B13440.73;20761 B13440.74;21307 B13440.75;21481 B13440.76;29507 B13440.7\
    7;30242 B13440.78;34201 B13440.79;34598 B13440.80;29509 B13440.81;30244 B13440.82;34202 B13440\
    .83;34599 B13440.84;37712 B13440.85;37822 B13440.86;40698 B13440.87;40840 B13440.88;35349 B134\
    40.89;35585 B13440.90;36290 B13440.91;36594 B13440.92;41643 B13440.93;41840 B13440.94;42566 B1\
    3440.95;42792 B13440.96;41645 B13440.97;41842 B13440.98;42568 B13440.99;42794 B13440.100;4314\
    2 B13440.101;43284 B13440.102;43402 B13440.103;43473 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13488


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11505 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-12405) 67108864, degreeTerms% "11505 1;1151\
    0 -1;19814 -1;20761 -1;21313 -1;21481 -1;29497 -1;30242 -1;34212 -1;34598 -1;29518 -1;3024\
    4 -1;34233 -1;34599 -1;37703 -1;37822 -1;40715 -1;40840 -1;35369 -1;35585 -1;36311 -1;3659\
    4 -1;41665 -1;41840 -1;42590 -1;42792 -1;41684 -1;41842 -1;42611 -1;42794 -1;43150 -1;4328\
    4 -1;43411 -1;43473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11510 B13440.72;19814 B13440.105;20761 B13440.74;21313 B13440.106;21481 B13440.76;29497 B13440\
    .107;30242 B13440.78;34212 B13440.108;34598 B13440.80;29518 B13440.109;30244 B13440.82;34233 B\
    13440.110;34599 B13440.84;37703 B13440.111;37822 B13440.86;40715 B13440.112;40840 B13440.88;35\
    369 B13440.113;35585 B13440.90;36311 B13440.114;36594 B13440.92;41665 B13440.115;41840 B13440.\
    94;42590 B13440.116;42792 B13440.96;41684 B13440.117;41842 B13440.98;42611 B13440.118;42794 B1\
    3440.100;43150 B13440.119;43284 B13440.102;43411 B13440.120;43473 B13440.104"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11505 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-56485) 67108864, degreeTerms% "11505 1;1150\
    9 -1;20863 -1;21307 -1;21313 -1;21481 -1;33836 -1;34201 -1;34212 -1;34598 -1;33837 -1;3420\
    2 -1;34233 -1;34599 -1;40554 -1;40698 -1;40715 -1;40840 -1;35733 -1;36290 -1;36311 -1;3659\
    4 -1;42339 -1;42566 -1;42590 -1;42792 -1;42341 -1;42568 -1;42611 -1;42794 -1;43371 -1;4340\
    2 -1;43411 -1;43473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11509 B13440.72;20863 B13440.121;21307 B13440.75;21313 B13440.106;21481 B13440.76;33836 B13440\
    .122;34201 B13440.79;34212 B13440.108;34598 B13440.80;33837 B13440.123;34202 B13440.83;34233 B\
    13440.110;34599 B13440.84;40554 B13440.124;40698 B13440.87;40715 B13440.112;40840 B13440.88;35\
    733 B13440.125;36290 B13440.91;36311 B13440.114;36594 B13440.92;42339 B13440.126;42566 B13440.\
    95;42590 B13440.116;42792 B13440.96;42341 B13440.127;42568 B13440.99;42611 B13440.118;42794 B1\
    3440.100;43371 B13440.128;43402 B13440.103;43411 B13440.120;43473 B13440.104"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11505 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (49927) 8388608, degreeTerms% "11505 1;11508 \
    -1;28924 -1;29507 -1;29497 -1;30242 -1;33836 -1;34201 -1;34212 -1;34598 -1;37500 -1;37712 \
    -1;37703 -1;37822 -1;40554 -1;40698 -1;40715 -1;40840 -1;40381 -1;41643 -1;41665 -1;41840 \
    -1;42339 -1;42566 -1;42590 -1;42792 -1;43071 -1;43142 -1;43150 -1;43284 -1;43371 -1;43402 \
    -1;43411 -1;43473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11508 B13440.72;28924 B13440.139;29507 B13440.77;29497 B13440.107;30242 B13440.78;33836 B13440\
    .122;34201 B13440.79;34212 B13440.108;34598 B13440.80;37500 B13440.140;37712 B13440.85;37703 B\
    13440.111;37822 B13440.86;40554 B13440.124;40698 B13440.87;40715 B13440.112;40840 B13440.88;40\
    381 B13440.141;41643 B13440.93;41665 B13440.115;41840 B13440.94;42339 B13440.126;42566 B13440.\
    95;42590 B13440.116;42792 B13440.96;43071 B13440.133;43142 B13440.101;43150 B13440.119;43284 B\
    13440.102;43371 B13440.128;43402 B13440.103;43411 B13440.120;43473 B13440.104"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11505 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-128287) 67108864, degreeTerms% "11505 1;11507 -\
    1;28934 -1;29509 -1;29518 -1;30244 -1;33837 -1;34202 -1;34233 -1;34599 -1;37500 -1;37712 -1;37\
    703 -1;37822 -1;40554 -1;40698 -1;40715 -1;40840 -1;40408 -1;41645 -1;41684 -1;41842 -1;42341 \
    -1;42568 -1;42611 -1;42794 -1;43071 -1;43142 -1;43150 -1;43284 -1;43371 -1;43402 -1;43411 -1;4\
    3473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11507 B13440.72;28934 B13440.137;29509 B13440.81;29518 B13440.109;30244 B13440.82;33837 B13440\
    .123;34202 B13440.83;34233 B13440.110;34599 B13440.84;37500 B13440.140;37712 B13440.85;37703 B\
    13440.111;37822 B13440.86;40554 B13440.124;40698 B13440.87;40715 B13440.112;40840 B13440.88;40\
    408 B13440.135;41645 B13440.97;41684 B13440.117;41842 B13440.98;42341 B13440.127;42568 B13440.\
    99;42611 B13440.118;42794 B13440.100;43071 B13440.133;43142 B13440.101;43150 B13440.119;43284 \
    B13440.102;43371 B13440.128;43402 B13440.103;43411 B13440.120;43473 B13440.104"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11505 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-499315) 67108864, degreeTerms% "11505 1;11506 -\
    1;35143 -1;35349 -1;35369 -1;35585 -1;35733 -1;36290 -1;36311 -1;36594 -1;40381 -1;41643 -1;41\
    665 -1;41840 -1;42339 -1;42566 -1;42590 -1;42792 -1;40408 -1;41645 -1;41684 -1;41842 -1;42341 \
    -1;42568 -1;42611 -1;42794 -1;43071 -1;43142 -1;43150 -1;43284 -1;43371 -1;43402 -1;43411 -1;4\
    3473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11506 B13440.72;35143 B13440.134;35349 B13440.89;35369 B13440.113;35585 B13440.90;35733 B13440\
    .125;36290 B13440.91;36311 B13440.114;36594 B13440.92;40381 B13440.141;41643 B13440.93;41665 B\
    13440.115;41840 B13440.94;42339 B13440.126;42566 B13440.95;42590 B13440.116;42792 B13440.96;40\
    408 B13440.135;41645 B13440.97;41684 B13440.117;41842 B13440.98;42341 B13440.127;42568 B13440.\
    99;42611 B13440.118;42794 B13440.100;43071 B13440.133;43142 B13440.101;43150 B13440.119;43284 \
    B13440.102;43371 B13440.128;43402 B13440.103;43411 B13440.120;43473 B13440.104"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11512 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-546425) 33554432, degreeTerms% "11512 1;11517 -\
    1;19808 -1;20762 -1;21308 -1;21482 -1;29510 -2;30245 -2;34203 -2;34600 -2;37714 -1;37823 -1;40\
    699 -1;40841 -1;35348 -1;35584 -1;36289 -1;36593 -1;41644 -2;41841 -2;42567 -2;42793 -2;43143 \
    -1;43285 -1;43403 -1;43474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11517 B13440.72;19808 B13440.73;20762 B13440.74;21308 B13440.75;21482 B13440.76;29510 B13440.7\
    7;30245 B13440.78;34203 B13440.79;34600 B13440.80;29510 B13440.81;30245 B13440.82;34203 B13440\
    .83;34600 B13440.84;37714 B13440.85;37823 B13440.86;40699 B13440.87;40841 B13440.88;35348 B134\
    40.89;35584 B13440.90;36289 B13440.91;36593 B13440.92;41644 B13440.93;41841 B13440.94;42567 B1\
    3440.95;42793 B13440.96;41644 B13440.97;41841 B13440.98;42567 B13440.99;42793 B13440.100;4314\
    3 B13440.101;43285 B13440.102;43403 B13440.103;43474 B13440.104"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11512 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1746409) 67108864, degreeTerms% "11512 1;11516 \
    -1;19822 -1;20762 -1;21322 -1;21482 -1;29535 -2;30245 -2;34242 -2;34600 -2;37726 -1;37823 -1;4\
    0725 -1;40841 -1;35355 -1;35584 -1;36295 -1;36593 -1;41675 -2;41841 -2;42601 -2;42793 -2;4316\
    0 -1;43285 -1;43419 -1;43474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11516 B13440.72;19822 B13440.105;20762 B13440.74;21322 B13440.106;21482 B13440.76;29535 B13440\
    .107;30245 B13440.78;34242 B13440.108;34600 B13440.80;29535 B13440.109;30245 B13440.82;34242 B\
    13440.110;34600 B13440.84;37726 B13440.111;37823 B13440.86;40725 B13440.112;40841 B13440.88;35\
    355 B13440.113;35584 B13440.90;36295 B13440.114;36593 B13440.92;41675 B13440.115;41841 B13440.\
    94;42601 B13440.116;42793 B13440.96;41675 B13440.117;41841 B13440.98;42601 B13440.118;42793 B1\
    3440.100;43160 B13440.119;43285 B13440.102;43419 B13440.120;43474 B13440.104"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11512 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-552189) 67108864, degreeTerms% "11512 1;11515 -\
    1;20864 -1;21308 -1;21322 -1;21482 -1;33838 -2;34203 -2;34242 -2;34600 -2;40555 -1;40699 -1;40\
    725 -1;40841 -1;35732 -1;36289 -1;36295 -1;36593 -1;42340 -2;42567 -2;42601 -2;42793 -2;43372 \
    -1;43403 -1;43419 -1;43474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11515 B13440.72;20864 B13440.121;21308 B13440.75;21322 B13440.106;21482 B13440.76;33838 B13440\
    .122;34203 B13440.79;34242 B13440.108;34600 B13440.80;33838 B13440.123;34203 B13440.83;34242 B\
    13440.110;34600 B13440.84;40555 B13440.124;40699 B13440.87;40725 B13440.112;40841 B13440.88;35\
    732 B13440.125;36289 B13440.91;36295 B13440.114;36593 B13440.92;42340 B13440.126;42567 B13440.\
    95;42601 B13440.116;42793 B13440.96;42340 B13440.127;42567 B13440.99;42601 B13440.118;42793 B1\
    3440.100;43372 B13440.128;43403 B13440.103;43419 B13440.120;43474 B13440.104"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11512 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-306611) 33554432, degreeTerms% "11512 1;11514 -\
    1;28935 -1;29510 -1;29535 -1;30245 -1;33838 -1;34203 -1;34242 -1;34600 -1;37505 -1;37714 -1;37\
    726 -1;37823 -1;40555 -1;40699 -1;40725 -1;40841 -1;40395 -1;41644 -1;41675 -1;41841 -1;42340 \
    -1;42567 -1;42601 -1;42793 -1;43072 -1;43143 -1;43160 -1;43285 -1;43372 -1;43403 -1;43419 -1;4\
    3474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11514 B13440.129;28935 B13440.130;29510 B13440.77;29535 B13440.107;30245 B13440.78;33838 B1344\
    0.122;34203 B13440.79;34242 B13440.108;34600 B13440.80;37505 B13440.131;37714 B13440.85;37726 \
    B13440.111;37823 B13440.86;40555 B13440.124;40699 B13440.87;40725 B13440.112;40841 B13440.88;4\
    0395 B13440.141;41644 B13440.93;41675 B13440.115;41841 B13440.94;42340 B13440.126;42567 B13440\
    .95;42601 B13440.116;42793 B13440.96;43072 B13440.133;43143 B13440.101;43160 B13440.119;43285 \
    B13440.102;43372 B13440.128;43403 B13440.103;43419 B13440.120;43474 B13440.104"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-306611) 33554432, degreeTerms% "11512 1;11514 -\
    1;28935 -1;29510 -1;29535 -1;30245 -1;33838 -1;34203 -1;34242 -1;34600 -1;37505 -1;37714 -1;37\
    726 -1;37823 -1;40555 -1;40699 -1;40725 -1;40841 -1;40395 -1;41644 -1;41675 -1;41841 -1;42340 \
    -1;42567 -1;42601 -1;42793 -1;43072 -1;43143 -1;43160 -1;43285 -1;43372 -1;43403 -1;43419 -1;4\
    3474 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11512 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-335279) 33554432, degreeTerms% "11512 1;11513 \
    -1;35142 -1;35348 -1;35355 -1;35584 -1;35732 -1;36289 -1;36295 -1;36593 -1;40395 -2;41644 -2;4\
    1675 -2;41841 -2;42340 -2;42567 -2;42601 -2;42793 -2;43072 -1;43143 -1;43160 -1;43285 -1;4337\
    2 -1;43403 -1;43419 -1;43474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11513 B13440.72;35142 B13440.134;35348 B13440.89;35355 B13440.113;35584 B13440.90;35732 B13440\
    .125;36289 B13440.91;36295 B13440.114;36593 B13440.92;40395 B13440.141;41644 B13440.93;41675 B\
    13440.115;41841 B13440.94;42340 B13440.126;42567 B13440.95;42601 B13440.116;42793 B13440.96;40\
    395 B13440.142;41644 B13440.97;41675 B13440.117;41841 B13440.98;42340 B13440.127;42567 B13440.\
    99;42601 B13440.118;42793 B13440.100;43072 B13440.133;43143 B13440.101;43160 B13440.119;43285 \
    B13440.102;43372 B13440.128;43403 B13440.103;43419 B13440.120;43474 B13440.104"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11518 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-112415) 16777216, degreeTerms% "11518 1;11\
    524 -1;19809 -1;20763 -1;21305 -1;21483 -1;29511 -1;30246 -1;34204 -1;34601 -1;29513 -1;30\
    247 -1;34206 -1;34602 -1;37715 -1;37824 -1;40701 -1;40843 -1;35350 -1;35586 -1;36288 -1;36\
    596 -1;41646 -1;41843 -1;42570 -1;42796 -1;41647 -1;41844 -1;42571 -1;42797 -1;43146 -1;43\
    288 -1;43404 -1;43475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11524 B13440.72;19809 B13440.73;20763 B13440.74;21305 B13440.75;21483 B13440.76;29511 B13440.7\
    7;30246 B13440.78;34204 B13440.79;34601 B13440.80;29513 B13440.81;30247 B13440.82;34206 B13440\
    .83;34602 B13440.84;37715 B13440.85;37824 B13440.86;40701 B13440.87;40843 B13440.88;35350 B134\
    40.89;35586 B13440.90;36288 B13440.91;36596 B13440.92;41646 B13440.93;41843 B13440.94;42570 B1\
    3440.95;42796 B13440.96;41647 B13440.97;41844 B13440.98;42571 B13440.99;42797 B13440.100;4314\
    6 B13440.101;43288 B13440.102;43404 B13440.103;43475 B13440.104"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11518 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-571003) 67108864, degreeTerms% "11518 1;11\
    523 -1;19834 -1;20763 -1;21334 -1;21483 -1;29551 -1;30246 -1;34254 -1;34601 -1;29553 -1;30\
    247 -1;34256 -1;34602 -1;37740 -1;37824 -1;40735 -1;40843 -1;35379 -1;35586 -1;36321 -1;36\
    596 -1;41696 -1;41843 -1;42625 -1;42796 -1;41697 -1;41844 -1;42626 -1;42797 -1;43171 -1;43\
    288 -1;43426 -1;43475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11523 B13440.72;19834 B13440.105;20763 B13440.74;21334 B13440.106;21483 B13440.76;29551 B13440\
    .107;30246 B13440.78;34254 B13440.108;34601 B13440.80;29553 B13440.109;30247 B13440.82;34256 B\
    13440.110;34602 B13440.84;37740 B13440.111;37824 B13440.86;40735 B13440.112;40843 B13440.88;35\
    379 B13440.113;35586 B13440.90;36321 B13440.114;36596 B13440.92;41696 B13440.115;41843 B13440.\
    94;42625 B13440.116;42796 B13440.96;41697 B13440.117;41844 B13440.98;42626 B13440.118;42797 B1\
    3440.100;43171 B13440.119;43288 B13440.102;43426 B13440.120;43475 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11518 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-247547) 67108864, degreeTerms% "11518 1;11\
    522 -1;20859 -1;21305 -1;21334 -1;21483 -1;33839 -1;34204 -1;34254 -1;34601 -1;33841 -1;34\
    206 -1;34256 -1;34602 -1;40557 -1;40701 -1;40735 -1;40843 -1;35729 -1;36288 -1;36321 -1;36\
    596 -1;42343 -1;42570 -1;42625 -1;42796 -1;42344 -1;42571 -1;42626 -1;42797 -1;43373 -1;43\
    404 -1;43426 -1;43475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11522 B13440.72;20859 B13440.121;21305 B13440.75;21334 B13440.106;21483 B13440.76;33839 B13440\
    .122;34204 B13440.79;34254 B13440.108;34601 B13440.80;33841 B13440.123;34206 B13440.83;34256 B\
    13440.110;34602 B13440.84;40557 B13440.124;40701 B13440.87;40735 B13440.112;40843 B13440.88;35\
    729 B13440.125;36288 B13440.91;36321 B13440.114;36596 B13440.92;42343 B13440.126;42570 B13440.\
    95;42625 B13440.116;42796 B13440.96;42344 B13440.127;42571 B13440.99;42626 B13440.118;42797 B1\
    3440.100;43373 B13440.128;43404 B13440.103;43426 B13440.120;43475 B13440.104"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11518 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-655229) 67108864, degreeTerms% "11518 1;11\
    521 -1;28936 -1;29511 -1;29551 -1;30246 -1;33839 -1;34204 -1;34254 -1;34601 -1;37506 -1;37\
    715 -1;37740 -1;37824 -1;40557 -1;40701 -1;40735 -1;40843 -1;40371 -1;41646 -1;41696 -1;41\
    843 -1;42343 -1;42570 -1;42625 -1;42796 -1;43075 -1;43146 -1;43171 -1;43288 -1;43373 -1;43\
    404 -1;43426 -1;43475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11521 B13440.72;28936 B13440.130;29511 B13440.77;29551 B13440.107;30246 B13440.78;33839 B13440\
    .122;34204 B13440.79;34254 B13440.108;34601 B13440.80;37506 B13440.131;37715 B13440.85;37740 B\
    13440.111;37824 B13440.86;40557 B13440.124;40701 B13440.87;40735 B13440.112;40843 B13440.88;40\
    371 B13440.132;41646 B13440.93;41696 B13440.115;41843 B13440.94;42343 B13440.126;42570 B13440.\
    95;42625 B13440.116;42796 B13440.96;43075 B13440.133;43146 B13440.101;43171 B13440.119;43288 B\
    13440.102;43373 B13440.128;43404 B13440.103;43426 B13440.120;43475 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11518 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (95597) 16777216, degreeTerms% "11518 1;1152\
    0 -1;28938 -1;29513 -1;29553 -1;30247 -1;33841 -1;34206 -1;34256 -1;34602 -1;37506 -1;3771\
    5 -1;37740 -1;37824 -1;40557 -1;40701 -1;40735 -1;40843 -1;40403 -1;41647 -1;41697 -1;4184\
    4 -1;42344 -1;42571 -1;42626 -1;42797 -1;43075 -1;43146 -1;43171 -1;43288 -1;43373 -1;4340\
    4 -1;43426 -1;43475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11520 B13440.72;28938 B13440.137;29513 B13440.81;29553 B13440.109;30247 B13440.82;33841 B13440\
    .123;34206 B13440.83;34256 B13440.110;34602 B13440.84;37506 B13440.131;37715 B13440.85;37740 B\
    13440.111;37824 B13440.86;40557 B13440.124;40701 B13440.87;40735 B13440.112;40843 B13440.88;40\
    403 B13440.135;41647 B13440.97;41697 B13440.117;41844 B13440.98;42344 B13440.127;42571 B13440.\
    99;42626 B13440.118;42797 B13440.100;43075 B13440.133;43146 B13440.101;43171 B13440.119;43288 \
    B13440.102;43373 B13440.128;43404 B13440.103;43426 B13440.120;43475 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13488
end
end

/- ENReplay.Batches.Degree.B0211 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13504


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11518 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-13263) 1048576, degreeTerms% "11518 1;1151\
    9 -1;35144 -1;35350 -1;35379 -1;35586 -1;35729 -1;36288 -1;36321 -1;36596 -1;40371 -1;4164\
    6 -1;41696 -1;41843 -1;42343 -1;42570 -1;42625 -1;42796 -1;40403 -1;41647 -1;41697 -1;4184\
    4 -1;42344 -1;42571 -1;42626 -1;42797 -1;43075 -1;43146 -1;43171 -1;43288 -1;43373 -1;4340\
    4 -1;43426 -1;43475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11519 B13440.72;35144 B13440.134;35350 B13440.89;35379 B13440.113;35586 B13440.90;35729 B13440\
    .125;36288 B13440.91;36321 B13440.114;36596 B13440.92;40371 B13440.132;41646 B13440.93;41696 B\
    13440.115;41843 B13440.94;42343 B13440.126;42570 B13440.95;42625 B13440.116;42796 B13440.96;40\
    403 B13440.135;41647 B13440.97;41697 B13440.117;41844 B13440.98;42344 B13440.127;42571 B13440.\
    99;42626 B13440.118;42797 B13440.100;43075 B13440.133;43146 B13440.101;43171 B13440.119;43288 \
    B13440.102;43373 B13440.128;43404 B13440.103;43426 B13440.120;43475 B13440.104"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11525 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-180163) 33554432, degreeTerms% "11525 1;11531 -\
    1;19810 -1;20764 -1;21309 -1;21484 -1;29491 -1;30236 -1;34208 -1;34604 -1;29514 -1;30249 -1;34\
    231 -1;34616 -1;37696 -1;37816 -1;40712 -1;40845 -1;35367 -1;35596 -1;36309 -1;36614 -1;41662 \
    -1;41847 -1;42587 -1;42800 -1;41683 -1;41853 -1;42610 -1;42807 -1;43147 -1;43289 -1;43405 -1;4\
    3476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11531 B13440.72;19810 B13440.73;20764 B13440.74;21309 B13440.75;21484 B13440.76;29491 B13440.7\
    7;30236 B13440.143;34208 B13440.79;34604 B13440.80;29514 B13440.81;30249 B13440.144;34231 B134\
    40.83;34616 B13440.84;37696 B13440.85;37816 B13440.136;40712 B13440.87;40845 B13440.88;35367 B\
    13440.89;35596 B13440.90;36309 B13440.91;36614 B13440.92;41662 B13440.93;41847 B13440.94;4258\
    7 B13440.95;42800 B13440.96;41683 B13440.97;41853 B13440.145;42610 B13440.99;42807 B13440.146;\
    43147 B13440.101;43289 B13440.102;43405 B13440.103;43476 B13440.104"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11525 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-183769) 4194304, degreeTerms% "11525 1;1153\
    0 -1;19835 -1;20764 -1;21347 -1;21484 -1;29541 -1;30236 -1;34258 -1;34604 -1;29554 -1;3024\
    9 -1;34265 -1;34616 -1;37730 -1;37816 -1;40737 -1;40845 -1;35385 -1;35596 -1;36339 -1;3661\
    4 -1;41700 -1;41847 -1;42629 -1;42800 -1;41713 -1;41853 -1;42644 -1;42807 -1;43172 -1;4328\
    9 -1;43427 -1;43476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11530 B13440.72;19835 B13440.105;20764 B13440.74;21347 B13440.106;21484 B13440.76;29541 B13440\
    .107;30236 B13440.143;34258 B13440.108;34604 B13440.80;29554 B13440.109;30249 B13440.144;3426\
    5 B13440.110;34616 B13440.84;37730 B13440.111;37816 B13440.136;40737 B13440.112;40845 B13440.8\
    8;35385 B13440.113;35596 B13440.90;36339 B13440.114;36614 B13440.92;41700 B13440.115;41847 B13\
    440.94;42629 B13440.116;42800 B13440.96;41713 B13440.117;41853 B13440.145;42644 B13440.118;428\
    07 B13440.146;43172 B13440.119;43289 B13440.102;43427 B13440.120;43476 B13440.104"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11525 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1611205) 67108864, degreeTerms% "11525 1;11\
    529 -1;20874 -1;21309 -1;21347 -1;21484 -1;33843 -1;34208 -1;34258 -1;34604 -1;33853 -1;34\
    231 -1;34265 -1;34616 -1;40559 -1;40712 -1;40737 -1;40845 -1;35751 -1;36309 -1;36339 -1;36\
    614 -1;42347 -1;42587 -1;42629 -1;42800 -1;42367 -1;42610 -1;42644 -1;42807 -1;43374 -1;43\
    405 -1;43427 -1;43476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11529 B13440.72;20874 B13440.121;21309 B13440.75;21347 B13440.106;21484 B13440.76;33843 B13440\
    .122;34208 B13440.79;34258 B13440.108;34604 B13440.80;33853 B13440.123;34231 B13440.83;34265 B\
    13440.110;34616 B13440.84;40559 B13440.124;40712 B13440.87;40737 B13440.112;40845 B13440.88;35\
    751 B13440.125;36309 B13440.91;36339 B13440.114;36614 B13440.92;42347 B13440.126;42587 B13440.\
    95;42629 B13440.116;42800 B13440.96;42367 B13440.127;42610 B13440.99;42644 B13440.118;42807 B1\
    3440.146;43374 B13440.128;43405 B13440.103;43427 B13440.120;43476 B13440.104"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11525 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5609) 33554432, degreeTerms% "11525 1;1152\
    8 -1;28919 -1;29491 -1;29541 -1;30236 -1;33843 -1;34208 -1;34258 -1;34604 -1;37495 -1;3769\
    6 -1;37730 -1;37816 -1;40559 -1;40712 -1;40737 -1;40845 -1;40373 -1;41662 -1;41700 -1;4184\
    7 -1;42347 -1;42587 -1;42629 -1;42800 -1;43076 -1;43147 -1;43172 -1;43289 -1;43374 -1;4340\
    5 -1;43427 -1;43476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11528 B13440.72;28919 B13440.130;29491 B13440.77;29541 B13440.107;30236 B13440.143;33843 B1344\
    0.122;34208 B13440.79;34258 B13440.108;34604 B13440.80;37495 B13440.131;37696 B13440.85;37730 \
    B13440.111;37816 B13440.136;40559 B13440.124;40712 B13440.87;40737 B13440.112;40845 B13440.88;\
    40373 B13440.132;41662 B13440.93;41700 B13440.115;41847 B13440.94;42347 B13440.126;42587 B1344\
    0.95;42629 B13440.116;42800 B13440.96;43076 B13440.133;43147 B13440.101;43172 B13440.119;4328\
    9 B13440.102;43374 B13440.128;43405 B13440.103;43427 B13440.120;43476 B13440.104"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11525 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1472479) 67108864, degreeTerms% "11525 1;11\
    527 -1;28939 -1;29514 -1;29554 -1;30249 -1;33853 -1;34231 -1;34265 -1;34616 -1;37495 -1;37\
    696 -1;37730 -1;37816 -1;40559 -1;40712 -1;40737 -1;40845 -1;40409 -1;41683 -1;41713 -1;41\
    853 -1;42367 -1;42610 -1;42644 -1;42807 -1;43076 -1;43147 -1;43172 -1;43289 -1;43374 -1;43\
    405 -1;43427 -1;43476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11527 B13440.72;28939 B13440.137;29514 B13440.81;29554 B13440.109;30249 B13440.144;33853 B1344\
    0.123;34231 B13440.83;34265 B13440.110;34616 B13440.84;37495 B13440.131;37696 B13440.85;37730 \
    B13440.111;37816 B13440.136;40559 B13440.124;40712 B13440.87;40737 B13440.112;40845 B13440.88;\
    40409 B13440.135;41683 B13440.97;41713 B13440.117;41853 B13440.145;42367 B13440.127;42610 B134\
    40.99;42644 B13440.118;42807 B13440.146;43076 B13440.133;43147 B13440.101;43172 B13440.119;432\
    89 B13440.102;43374 B13440.128;43405 B13440.103;43427 B13440.120;43476 B13440.104"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11525 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-102089) 4194304, degreeTerms% "11525 1;1152\
    6 -1;35152 -1;35367 -1;35385 -1;35596 -1;35751 -1;36309 -1;36339 -1;36614 -1;40373 -1;4166\
    2 -1;41700 -1;41847 -1;42347 -1;42587 -1;42629 -1;42800 -1;40409 -1;41683 -1;41713 -1;4185\
    3 -1;42367 -1;42610 -1;42644 -1;42807 -1;43076 -1;43147 -1;43172 -1;43289 -1;43374 -1;4340\
    5 -1;43427 -1;43476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11526 B13440.72;35152 B13440.134;35367 B13440.89;35385 B13440.113;35596 B13440.90;35751 B13440\
    .125;36309 B13440.91;36339 B13440.114;36614 B13440.92;40373 B13440.132;41662 B13440.93;41700 B\
    13440.115;41847 B13440.94;42347 B13440.126;42587 B13440.95;42629 B13440.116;42800 B13440.96;40\
    409 B13440.135;41683 B13440.97;41713 B13440.117;41853 B13440.145;42367 B13440.127;42610 B13440\
    .99;42644 B13440.118;42807 B13440.146;43076 B13440.133;43147 B13440.101;43172 B13440.119;4328\
    9 B13440.102;43374 B13440.128;43405 B13440.103;43427 B13440.120;43476 B13440.104"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11532 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (174611) 4194304, degreeTerms% "11532 1;1153\
    7 -1;19811 -1;20765 -1;21310 -1;21485 -1;29493 -2;30238 -2;34210 -2;34606 -2;37697 -1;3781\
    7 -1;40713 -1;40846 -1;35368 -1;35597 -1;36310 -1;36615 -1;41664 -2;41848 -2;42589 -2;4280\
    1 -2;43148 -1;43290 -1;43406 -1;43477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11537 B13440.72;19811 B13440.73;20765 B13440.74;21310 B13440.75;21485 B13440.76;29493 B13\
      440.77;30238 B13440.143;34210 B13440.79;34606 B13440.80;29493 B13440.81;30238 B13440.144\
      \x3b34210 B13440.83;34606 B13440.84;37697 B13440.85;37817 B13440.136;40713 B13440.87;408\
      46 B13440.88;35368 B13440.89;35597 B13440.90;36310 B13440.91;36615 B13440.92;41664 B1344\
      0.93;41848 B13440.147;42589 B13440.95;42801 B13440.148;41664 B13440.97;41848 B13440.145;\
      42589 B13440.99;42801 B13440.146;43148 B13440.101;43290 B13440.102;43406 B13440.103;4347\
      7 B13440.104"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11532 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (230843) 33554432, degreeTerms% "11532 1;1153\
    6 -1;19836 -1;20765 -1;21348 -1;21485 -1;29543 -2;30238 -2;34259 -2;34606 -2;37731 -1;3781\
    7 -1;40738 -1;40846 -1;35386 -1;35597 -1;36340 -1;36615 -1;41702 -2;41848 -2;42631 -2;4280\
    1 -2;43173 -1;43290 -1;43428 -1;43477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11536 B13440.72;19836 B13440.105;20765 B13440.74;21348 B13440.106;21485 B13440.76;29543 B13440\
    .107;30238 B13440.143;34259 B13440.108;34606 B13440.80;29543 B13440.109;30238 B13440.144;3425\
    9 B13440.110;34606 B13440.84;37731 B13440.111;37817 B13440.136;40738 B13440.112;40846 B13440.8\
    8;35386 B13440.113;35597 B13440.90;36340 B13440.114;36615 B13440.92;41702 B13440.115;41848 B13\
    440.147;42631 B13440.116;42801 B13440.148;41702 B13440.117;41848 B13440.145;42631 B13440.118;4\
    2801 B13440.146;43173 B13440.119;43290 B13440.102;43428 B13440.120;43477 B13440.104"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11532 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1737) 67108864, degreeTerms% "11532 1;11535 \
    -1;20875 -1;21310 -1;21348 -1;21485 -1;33844 -2;34210 -2;34259 -2;34606 -2;40560 -1;40713 \
    -1;40738 -1;40846 -1;35752 -1;36310 -1;36340 -1;36615 -1;42349 -2;42589 -2;42631 -2;42801 \
    -2;43375 -1;43406 -1;43428 -1;43477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11535 B13440.72;20875 B13440.121;21310 B13440.75;21348 B13440.106;21485 B13440.76;33844 B13440\
    .122;34210 B13440.79;34259 B13440.108;34606 B13440.80;33844 B13440.123;34210 B13440.83;34259 B\
    13440.110;34606 B13440.84;40560 B13440.124;40713 B13440.87;40738 B13440.112;40846 B13440.88;35\
    752 B13440.125;36310 B13440.91;36340 B13440.114;36615 B13440.92;42349 B13440.126;42589 B13440.\
    95;42631 B13440.116;42801 B13440.148;42349 B13440.127;42589 B13440.99;42631 B13440.118;42801 B\
    13440.146;43375 B13440.128;43406 B13440.103;43428 B13440.120;43477 B13440.104"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11532 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (189935) 67108864, degreeTerms% "11532 1;11534 -\
    1;28921 -1;29493 -1;29543 -1;30238 -1;33844 -1;34210 -1;34259 -1;34606 -1;37496 -1;37697 -1;37\
    731 -1;37817 -1;40560 -1;40713 -1;40738 -1;40846 -1;40382 -1;41664 -1;41702 -1;41848 -1;42349 \
    -1;42589 -1;42631 -1;42801 -1;43077 -1;43148 -1;43173 -1;43290 -1;43375 -1;43406 -1;43428 -1;4\
    3477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11534 B13440.129;28921 B13440.130;29493 B13440.77;29543 B13440.107;30238 B13440.143;33844 B134\
    40.122;34210 B13440.79;34259 B13440.108;34606 B13440.80;37496 B13440.131;37697 B13440.85;3773\
    1 B13440.111;37817 B13440.136;40560 B13440.124;40713 B13440.87;40738 B13440.112;40846 B13440.8\
    8;40382 B13440.132;41664 B13440.93;41702 B13440.115;41848 B13440.147;42349 B13440.126;42589 B1\
    3440.95;42631 B13440.116;42801 B13440.148;43077 B13440.133;43148 B13440.101;43173 B13440.119;4\
    3290 B13440.102;43375 B13440.128;43406 B13440.103;43428 B13440.120;43477 B13440.104"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (189935) 67108864, degreeTerms% "11532 1;11534 -\
    1;28921 -1;29493 -1;29543 -1;30238 -1;33844 -1;34210 -1;34259 -1;34606 -1;37496 -1;37697 -1;37\
    731 -1;37817 -1;40560 -1;40713 -1;40738 -1;40846 -1;40382 -1;41664 -1;41702 -1;41848 -1;42349 \
    -1;42589 -1;42631 -1;42801 -1;43077 -1;43148 -1;43173 -1;43290 -1;43375 -1;43406 -1;43428 -1;4\
    3477 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11532 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-341269) 8388608, degreeTerms% "11532 1;11533 -\
    1;35153 -1;35368 -1;35386 -1;35597 -1;35752 -1;36310 -1;36340 -1;36615 -1;40382 -2;41664 -2;41\
    702 -2;41848 -2;42349 -2;42589 -2;42631 -2;42801 -2;43077 -1;43148 -1;43173 -1;43290 -1;43375 \
    -1;43406 -1;43428 -1;43477 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11533 B13440.72;35153 B13440.134;35368 B13440.89;35386 B13440.113;35597 B13440.90;35752 B13440\
    .125;36310 B13440.91;36340 B13440.114;36615 B13440.92;40382 B13440.132;41664 B13440.93;41702 B\
    13440.115;41848 B13440.147;42349 B13440.126;42589 B13440.95;42631 B13440.116;42801 B13440.148;\
    40382 B13440.135;41664 B13440.97;41702 B13440.117;41848 B13440.145;42349 B13440.127;42589 B134\
    40.99;42631 B13440.118;42801 B13440.146;43077 B13440.133;43148 B13440.101;43173 B13440.119;432\
    90 B13440.102;43375 B13440.128;43406 B13440.103;43428 B13440.120;43477 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11538 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (60283) 2097152, degreeTerms% "11538 1;1154\
    4 -1;19812 -1;20766 -1;21311 -1;21486 -1;29495 -1;30240 -1;34211 -1;34607 -1;29516 -1;3025\
    1 -1;34232 -1;34617 -1;37700 -1;37819 -1;40714 -1;40847 -1;35354 -1;35590 -1;36294 -1;3660\
    8 -1;41663 -1;41848 -1;42588 -1;42801 -1;41674 -1;41854 -1;42600 -1;42808 -1;43149 -1;4329\
    1 -1;43407 -1;43478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11544 B13440.72;19812 B13440.73;20766 B13440.74;21311 B13440.75;21486 B13440.76;29495 B13440.7\
    7;30240 B13440.143;34211 B13440.79;34607 B13440.80;29516 B13440.81;30251 B13440.144;34232 B134\
    40.83;34617 B13440.84;37700 B13440.85;37819 B13440.136;40714 B13440.87;40847 B13440.88;35354 B\
    13440.89;35590 B13440.90;36294 B13440.91;36608 B13440.92;41663 B13440.93;41848 B13440.94;4258\
    8 B13440.95;42801 B13440.96;41674 B13440.97;41854 B13440.98;42600 B13440.99;42808 B13440.100;4\
    3149 B13440.101;43291 B13440.102;43407 B13440.103;43478 B13440.104"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11538 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-5581) 4194304, degreeTerms% "11538 1;1154\
    3 -1;19837 -1;20766 -1;21349 -1;21486 -1;29544 -1;30240 -1;34260 -1;34607 -1;29555 -1;3025\
    1 -1;34266 -1;34617 -1;37733 -1;37819 -1;40739 -1;40847 -1;35382 -1;35590 -1;36337 -1;3660\
    8 -1;41701 -1;41848 -1;42630 -1;42801 -1;41708 -1;41854 -1;42638 -1;42808 -1;43174 -1;4329\
    1 -1;43429 -1;43478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11543 B13440.72;19837 B13440.105;20766 B13440.74;21349 B13440.106;21486 B13440.76;29544 B13440\
    .107;30240 B13440.143;34260 B13440.108;34607 B13440.80;29555 B13440.109;30251 B13440.144;3426\
    6 B13440.110;34617 B13440.84;37733 B13440.111;37819 B13440.136;40739 B13440.112;40847 B13440.8\
    8;35382 B13440.113;35590 B13440.90;36337 B13440.114;36608 B13440.92;41701 B13440.115;41848 B13\
    440.94;42630 B13440.116;42801 B13440.96;41708 B13440.117;41854 B13440.98;42638 B13440.118;4280\
    8 B13440.100;43174 B13440.119;43291 B13440.102;43429 B13440.120;43478 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11538 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-899433) 33554432, degreeTerms% "11538 1;11\
    542 -1;20876 -1;21311 -1;21349 -1;21486 -1;33845 -1;34211 -1;34260 -1;34607 -1;33854 -1;34\
    232 -1;34266 -1;34617 -1;40561 -1;40714 -1;40739 -1;40847 -1;35747 -1;36294 -1;36337 -1;36\
    608 -1;42348 -1;42588 -1;42630 -1;42801 -1;42359 -1;42600 -1;42638 -1;42808 -1;43376 -1;43\
    407 -1;43429 -1;43478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11542 B13440.72;20876 B13440.121;21311 B13440.75;21349 B13440.106;21486 B13440.76;33845 B13440\
    .122;34211 B13440.79;34260 B13440.108;34607 B13440.80;33854 B13440.123;34232 B13440.83;34266 B\
    13440.110;34617 B13440.84;40561 B13440.124;40714 B13440.87;40739 B13440.112;40847 B13440.88;35\
    747 B13440.125;36294 B13440.91;36337 B13440.114;36608 B13440.92;42348 B13440.126;42588 B13440.\
    95;42630 B13440.116;42801 B13440.96;42359 B13440.127;42600 B13440.99;42638 B13440.118;42808 B1\
    3440.100;43376 B13440.128;43407 B13440.103;43429 B13440.120;43478 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13520


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11538 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (108121) 67108864, degreeTerms% "11538 1;1154\
    1 -1;28922 -1;29495 -1;29544 -1;30240 -1;33845 -1;34211 -1;34260 -1;34607 -1;37498 -1;3770\
    0 -1;37733 -1;37819 -1;40561 -1;40714 -1;40739 -1;40847 -1;40376 -1;41663 -1;41701 -1;4184\
    8 -1;42348 -1;42588 -1;42630 -1;42801 -1;43078 -1;43149 -1;43174 -1;43291 -1;43376 -1;4340\
    7 -1;43429 -1;43478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11541 B13440.72;28922 B13440.130;29495 B13440.77;29544 B13440.107;30240 B13440.143;33845 B1344\
    0.122;34211 B13440.79;34260 B13440.108;34607 B13440.80;37498 B13440.131;37700 B13440.85;37733 \
    B13440.111;37819 B13440.136;40561 B13440.124;40714 B13440.87;40739 B13440.112;40847 B13440.88;\
    40376 B13440.132;41663 B13440.93;41701 B13440.115;41848 B13440.94;42348 B13440.126;42588 B1344\
    0.95;42630 B13440.116;42801 B13440.96;43078 B13440.133;43149 B13440.101;43174 B13440.119;4329\
    1 B13440.102;43376 B13440.128;43407 B13440.103;43429 B13440.120;43478 B13440.104"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11538 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (5299) 524288, degreeTerms% "11538 1;11540 -1;289\
    40 -1;29516 -1;29555 -1;30251 -1;33854 -1;34232 -1;34266 -1;34617 -1;37498 -1;37700 -1;37733 -\
    1;37819 -1;40561 -1;40714 -1;40739 -1;40847 -1;40396 -1;41674 -1;41708 -1;41854 -1;42359 -1;42\
    600 -1;42638 -1;42808 -1;43078 -1;43149 -1;43174 -1;43291 -1;43376 -1;43407 -1;43429 -1;43478 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11540 B13440.72;28940 B13440.137;29516 B13440.81;29555 B13440.109;30251 B13440.144;33854 B1344\
    0.123;34232 B13440.83;34266 B13440.110;34617 B13440.84;37498 B13440.131;37700 B13440.85;37733 \
    B13440.111;37819 B13440.136;40561 B13440.124;40714 B13440.87;40739 B13440.112;40847 B13440.88;\
    40396 B13440.135;41674 B13440.97;41708 B13440.117;41854 B13440.98;42359 B13440.127;42600 B1344\
    0.99;42638 B13440.118;42808 B13440.100;43078 B13440.133;43149 B13440.101;43174 B13440.119;4329\
    1 B13440.102;43376 B13440.128;43407 B13440.103;43429 B13440.120;43478 B13440.104"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11538 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1260453) 67108864, degreeTerms% "11538 1;11\
    539 -1;35147 -1;35354 -1;35382 -1;35590 -1;35747 -1;36294 -1;36337 -1;36608 -1;40376 -1;41\
    663 -1;41701 -1;41848 -1;42348 -1;42588 -1;42630 -1;42801 -1;40396 -1;41674 -1;41708 -1;41\
    854 -1;42359 -1;42600 -1;42638 -1;42808 -1;43078 -1;43149 -1;43174 -1;43291 -1;43376 -1;43\
    407 -1;43429 -1;43478 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11539 B13440.72;35147 B13440.134;35354 B13440.89;35382 B13440.113;35590 B13440.90;35747 B13440\
    .125;36294 B13440.91;36337 B13440.114;36608 B13440.92;40376 B13440.132;41663 B13440.93;41701 B\
    13440.115;41848 B13440.94;42348 B13440.126;42588 B13440.95;42630 B13440.116;42801 B13440.96;40\
    396 B13440.135;41674 B13440.97;41708 B13440.117;41854 B13440.98;42359 B13440.127;42600 B13440.\
    99;42638 B13440.118;42808 B13440.100;43078 B13440.133;43149 B13440.101;43174 B13440.119;43291 \
    B13440.102;43376 B13440.128;43407 B13440.103;43429 B13440.120;43478 B13440.104"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11545 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-243609) 67108864, degreeTerms% "11545 1;11550 -\
    1;19815 -1;20767 -1;21317 -1;21487 -1;29496 -1;30241 -1;34213 -1;34608 -1;29519 -1;30252 -1;34\
    235 -1;34618 -1;37701 -1;37820 -1;40716 -1;40848 -1;35371 -1;35598 -1;36316 -1;36616 -1;41666 \
    -1;41849 -1;42591 -1;42802 -1;41687 -1;41855 -1;42614 -1;42809 -1;43151 -1;43292 -1;43412 -1;4\
    3479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11550 B13440.138;19815 B13440.73;20767 B13440.74;21317 B13440.75;21487 B13440.76;29496 B13440.\
    77;30241 B13440.143;34213 B13440.79;34608 B13440.80;29519 B13440.81;30252 B13440.144;34235 B13\
    440.83;34618 B13440.84;37701 B13440.85;37820 B13440.136;40716 B13440.87;40848 B13440.88;35371 \
    B13440.89;35598 B13440.90;36316 B13440.91;36616 B13440.92;41666 B13440.93;41849 B13440.94;4259\
    1 B13440.95;42802 B13440.96;41687 B13440.97;41855 B13440.145;42614 B13440.99;42809 B13440.146;\
    43151 B13440.101;43292 B13440.102;43412 B13440.103;43479 B13440.104"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-243609) 67108864, degreeTerms% "11545 1;11550 -\
    1;19815 -1;20767 -1;21317 -1;21487 -1;29496 -1;30241 -1;34213 -1;34608 -1;29519 -1;30252 -1;34\
    235 -1;34618 -1;37701 -1;37820 -1;40716 -1;40848 -1;35371 -1;35598 -1;36316 -1;36616 -1;41666 \
    -1;41849 -1;42591 -1;42802 -1;41687 -1;41855 -1;42614 -1;42809 -1;43151 -1;43292 -1;43412 -1;4\
    3479 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11545 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (157055) 33554432, degreeTerms% "11545 1;1154\
    9 -1;20877 -1;21317 -2;21487 -1;33846 -1;34213 -2;34608 -1;33855 -1;34235 -2;34618 -1;4056\
    2 -1;40716 -2;40848 -1;35753 -1;36316 -2;36616 -1;42350 -1;42591 -2;42802 -1;42368 -1;4261\
    4 -2;42809 -1;43377 -1;43412 -2;43479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11549 B13440.72;20877 B13440.121;21317 B13440.75;21317 B13440.106;21487 B13440.76;33846 B13440\
    .122;34213 B13440.79;34213 B13440.108;34608 B13440.80;33855 B13440.123;34235 B13440.83;34235 B\
    13440.110;34618 B13440.84;40562 B13440.124;40716 B13440.87;40716 B13440.112;40848 B13440.88;35\
    753 B13440.125;36316 B13440.91;36316 B13440.114;36616 B13440.92;42350 B13440.126;42591 B13440.\
    95;42591 B13440.116;42802 B13440.96;42368 B13440.127;42614 B13440.99;42614 B13440.118;42809 B1\
    3440.146;43377 B13440.128;43412 B13440.103;43412 B13440.120;43479 B13440.104"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11545 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (745945) 33554432, degreeTerms% "11545 1;1154\
    8 -1;28923 -1;29496 -2;30241 -1;33846 -1;34213 -2;34608 -1;37496 -1;37701 -2;37820 -1;4056\
    2 -1;40716 -2;40848 -1;40374 -1;41666 -2;41849 -1;42350 -1;42591 -2;42802 -1;43077 -1;4315\
    1 -2;43292 -1;43377 -1;43412 -2;43479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11548 B13440.72;28923 B13440.130;29496 B13440.77;29496 B13440.107;30241 B13440.143;33846 B1344\
    0.122;34213 B13440.79;34213 B13440.108;34608 B13440.80;37496 B13440.149;37701 B13440.85;37701 \
    B13440.111;37820 B13440.136;40562 B13440.124;40716 B13440.87;40716 B13440.112;40848 B13440.88;\
    40374 B13440.132;41666 B13440.93;41666 B13440.115;41849 B13440.94;42350 B13440.126;42591 B1344\
    0.95;42591 B13440.116;42802 B13440.96;43077 B13440.150;43151 B13440.101;43151 B13440.119;4329\
    2 B13440.102;43377 B13440.128;43412 B13440.103;43412 B13440.120;43479 B13440.104"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11545 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (509325) 33554432, degreeTerms% "11545 1;1154\
    7 -1;28941 -1;29519 -2;30252 -1;33855 -1;34235 -2;34618 -1;37496 -1;37701 -2;37820 -1;4056\
    2 -1;40716 -2;40848 -1;40410 -1;41687 -2;41855 -1;42368 -1;42614 -2;42809 -1;43077 -1;4315\
    1 -2;43292 -1;43377 -1;43412 -2;43479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11547 B13440.72;28941 B13440.137;29519 B13440.81;29519 B13440.109;30252 B13440.144;33855 B1344\
    0.123;34235 B13440.83;34235 B13440.110;34618 B13440.84;37496 B13440.149;37701 B13440.85;37701 \
    B13440.111;37820 B13440.136;40562 B13440.124;40716 B13440.87;40716 B13440.112;40848 B13440.88;\
    40410 B13440.135;41687 B13440.97;41687 B13440.117;41855 B13440.145;42368 B13440.127;42614 B134\
    40.99;42614 B13440.118;42809 B13440.146;43077 B13440.150;43151 B13440.101;43151 B13440.119;432\
    92 B13440.102;43377 B13440.128;43412 B13440.103;43412 B13440.120;43479 B13440.104"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11545 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (569057) 33554432, degreeTerms% "11545 1;1154\
    6 -1;35154 -1;35371 -2;35598 -1;35753 -1;36316 -2;36616 -1;40374 -1;41666 -2;41849 -1;4235\
    0 -1;42591 -2;42802 -1;40410 -1;41687 -2;41855 -1;42368 -1;42614 -2;42809 -1;43077 -1;4315\
    1 -2;43292 -1;43377 -1;43412 -2;43479 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11546 B13440.72;35154 B13440.134;35371 B13440.89;35371 B13440.113;35598 B13440.90;35753 B13440\
    .125;36316 B13440.91;36316 B13440.114;36616 B13440.92;40374 B13440.132;41666 B13440.93;41666 B\
    13440.115;41849 B13440.94;42350 B13440.126;42591 B13440.95;42591 B13440.116;42802 B13440.96;40\
    410 B13440.135;41687 B13440.97;41687 B13440.117;41855 B13440.145;42368 B13440.127;42614 B13440\
    .99;42614 B13440.118;42809 B13440.146;43077 B13440.150;43151 B13440.101;43151 B13440.119;4329\
    2 B13440.102;43377 B13440.128;43412 B13440.103;43412 B13440.120;43479 B13440.104"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11551 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (970257) 67108864, degreeTerms% "11551 1;1155\
    5 -1;19816 -1;20768 -1;21318 -1;21488 -1;29498 -1;30243 -2;34214 -1;34610 -2;29517 -1;3423\
    4 -1;37702 -1;37821 -1;40717 -1;40849 -1;35372 -1;35599 -1;36317 -1;36617 -1;41668 -1;4185\
    0 -2;42593 -1;42803 -2;41685 -1;42612 -1;43152 -1;43293 -1;43413 -1;43480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11555 B13440.151;19816 B13440.73;20768 B13440.74;21318 B13440.75;21488 B13440.76;29498 B13440.\
    77;30243 B13440.143;34214 B13440.79;34610 B13440.80;29517 B13440.81;30243 B13440.152;34234 B13\
    440.83;34610 B13440.153;37702 B13440.85;37821 B13440.136;40717 B13440.87;40849 B13440.88;3537\
    2 B13440.89;35599 B13440.90;36317 B13440.91;36617 B13440.92;41668 B13440.93;41850 B13440.147;4\
    2593 B13440.95;42803 B13440.148;41685 B13440.97;41850 B13440.154;42612 B13440.99;42803 B13440.\
    155;43152 B13440.101;43293 B13440.102;43413 B13440.103;43480 B13440.104"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11551 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (970257) 67108864, degreeTerms% "11551 1;11555 -\
    1;19816 -1;20768 -1;21318 -1;21488 -1;29517 -1;30243 -2;34234 -1;34610 -2;29498 -1;34214 -1;37\
    702 -1;37821 -1;40717 -1;40849 -1;35372 -1;35599 -1;36317 -1;36617 -1;41685 -1;41850 -2;42612 \
    -1;42803 -2;41668 -1;42593 -1;43152 -1;43293 -1;43413 -1;43480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11555 B13440.151;19816 B13440.73;20768 B13440.74;21318 B13440.75;21488 B13440.76;29498 B13440.\
    77;30243 B13440.143;34214 B13440.79;34610 B13440.80;29517 B13440.81;30243 B13440.152;34234 B13\
    440.83;34610 B13440.153;37702 B13440.85;37821 B13440.136;40717 B13440.87;40849 B13440.88;3537\
    2 B13440.89;35599 B13440.90;36317 B13440.91;36617 B13440.92;41668 B13440.93;41850 B13440.147;4\
    2593 B13440.95;42803 B13440.148;41685 B13440.97;41850 B13440.154;42612 B13440.99;42803 B13440.\
    155;43152 B13440.101;43293 B13440.102;43413 B13440.103;43480 B13440.104"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11551 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-139553) 33554432, degreeTerms% "11551 1;11554 \
    -1;20878 -1;21318 -2;21488 -1;33847 -2;34214 -2;34234 -2;34610 -2;40563 -1;40717 -2;40849 -1;3\
    5754 -1;36317 -2;36617 -1;42352 -2;42593 -2;42612 -2;42803 -2;43378 -1;43413 -2;43480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11554 B13440.72;20878 B13440.121;21318 B13440.75;21318 B13440.156;21488 B13440.76;33847 B13440\
    .122;34214 B13440.79;34234 B13440.108;34610 B13440.80;33847 B13440.157;34234 B13440.83;34214 B\
    13440.110;34610 B13440.153;40563 B13440.124;40717 B13440.87;40717 B13440.158;40849 B13440.88;3\
    5754 B13440.125;36317 B13440.91;36317 B13440.159;36617 B13440.92;42352 B13440.126;42593 B13440\
    .95;42612 B13440.116;42803 B13440.148;42352 B13440.160;42612 B13440.99;42593 B13440.118;42803 \
    B13440.155;43378 B13440.128;43413 B13440.103;43413 B13440.161;43480 B13440.104"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11551 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (72893) 67108864, degreeTerms% "11551 1;1155\
    3 -1;28925 -1;29498 -1;29517 -1;30243 -1;33847 -1;34214 -1;34234 -1;34610 -1;37499 -1;3770\
    2 -2;37821 -1;40563 -1;40717 -2;40849 -1;40383 -1;41668 -1;41685 -1;41850 -1;42352 -1;4259\
    3 -1;42612 -1;42803 -1;43079 -1;43152 -2;43293 -1;43378 -1;43413 -2;43480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11553 B13440.151;28925 B13440.130;29498 B13440.77;29517 B13440.107;30243 B13440.143;33847 B134\
    40.122;34214 B13440.79;34234 B13440.108;34610 B13440.80;37499 B13440.131;37702 B13440.85;3770\
    2 B13440.162;37821 B13440.136;40563 B13440.124;40717 B13440.87;40717 B13440.158;40849 B13440.8\
    8;40383 B13440.132;41668 B13440.93;41685 B13440.115;41850 B13440.147;42352 B13440.126;42593 B1\
    3440.95;42612 B13440.116;42803 B13440.148;43079 B13440.133;43152 B13440.101;43152 B13440.163;4\
    3293 B13440.102;43378 B13440.128;43413 B13440.103;43413 B13440.161;43480 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11551 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (72893) 67108864, degreeTerms% "11551 1;1155\
    3 -1;28925 -1;29517 -1;29498 -1;30243 -1;33847 -1;34234 -1;34214 -1;34610 -1;37499 -1;3770\
    2 -2;37821 -1;40563 -1;40717 -2;40849 -1;40383 -1;41685 -1;41668 -1;41850 -1;42352 -1;4261\
    2 -1;42593 -1;42803 -1;43079 -1;43152 -2;43293 -1;43378 -1;43413 -2;43480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11553 B13440.151;28925 B13440.130;29498 B13440.77;29517 B13440.107;30243 B13440.143;33847 B134\
    40.122;34214 B13440.79;34234 B13440.108;34610 B13440.80;37499 B13440.131;37702 B13440.85;3770\
    2 B13440.162;37821 B13440.136;40563 B13440.124;40717 B13440.87;40717 B13440.158;40849 B13440.8\
    8;40383 B13440.132;41668 B13440.93;41685 B13440.115;41850 B13440.147;42352 B13440.126;42593 B1\
    3440.95;42612 B13440.116;42803 B13440.148;43079 B13440.133;43152 B13440.101;43152 B13440.163;4\
    3293 B13440.102;43378 B13440.128;43413 B13440.103;43413 B13440.161;43480 B13440.104"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11551 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3103807) 67108864, degreeTerms% "11551 1;1\
    1552 -1;35155 -1;35372 -2;35599 -1;35754 -1;36317 -2;36617 -1;40383 -2;41668 -2;41685 -2;4\
    1850 -2;42352 -2;42593 -2;42612 -2;42803 -2;43079 -1;43152 -2;43293 -1;43378 -1;43413 -2;4\
    3480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11552 B13440.72;35155 B13440.134;35372 B13440.89;35372 B13440.164;35599 B13440.90;35754 B13440\
    .125;36317 B13440.91;36317 B13440.159;36617 B13440.92;40383 B13440.132;41668 B13440.93;41685 B\
    13440.115;41850 B13440.147;42352 B13440.126;42593 B13440.95;42612 B13440.116;42803 B13440.148;\
    40383 B13440.142;41685 B13440.97;41668 B13440.117;41850 B13440.154;42352 B13440.160;42612 B134\
    40.99;42593 B13440.118;42803 B13440.155;43079 B13440.133;43152 B13440.101;43152 B13440.163;432\
    93 B13440.102;43378 B13440.128;43413 B13440.103;43413 B13440.161;43480 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11556 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (591423) 67108864, degreeTerms% "11556 1;11562 -\
    1;19817 -1;20769 -1;21319 -1;21489 -1;29499 -1;30245 -1;34215 -1;34611 -1;29520 -1;30254 -1;34\
    236 -1;34619 -1;37704 -1;37823 -1;40718 -1;40850 -1;35370 -1;35593 -1;36315 -1;36610 -1;41667 \
    -1;41850 -1;42592 -1;42803 -1;41686 -1;41856 -1;42613 -1;42810 -1;43153 -1;43294 -1;43414 -1;4\
    3481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11562 B13440.72;19817 B13440.73;20769 B13440.74;21319 B13440.75;21489 B13440.76;29499 B13\
      440.77;30245 B13440.143;34215 B13440.79;34611 B13440.80;29520 B13440.81;30254 B13440.144\
      \x3b34236 B13440.83;34619 B13440.84;37704 B13440.85;37823 B13440.136;40718 B13440.87;408\
      50 B13440.88;35370 B13440.89;35593 B13440.165;36315 B13440.91;36610 B13440.166;41667 B13\
      440.93;41850 B13440.94;42592 B13440.95;42803 B13440.96;41686 B13440.97;41856 B13440.145;\
      42613 B13440.99;42810 B13440.146;43153 B13440.101;43294 B13440.102;43414 B13440.103;4348\
      1 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13536


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11556 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (743735) 67108864, degreeTerms% "11556 1;1156\
    1 -1;19823 -1;20769 -1;21325 -1;21489 -1;29534 -1;30245 -1;34243 -1;34611 -1;29536 -1;3025\
    4 -1;34244 -1;34619 -1;37725 -1;37823 -1;40726 -1;40850 -1;35357 -1;35593 -1;36299 -1;3661\
    0 -1;41676 -1;41850 -1;42602 -1;42803 -1;41678 -1;41856 -1;42604 -1;42810 -1;43161 -1;4329\
    4 -1;43420 -1;43481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11561 B13440.72;19823 B13440.105;20769 B13440.74;21325 B13440.106;21489 B13440.76;29534 B13440\
    .107;30245 B13440.143;34243 B13440.108;34611 B13440.80;29536 B13440.109;30254 B13440.144;3424\
    4 B13440.110;34619 B13440.84;37725 B13440.111;37823 B13440.136;40726 B13440.112;40850 B13440.8\
    8;35357 B13440.113;35593 B13440.165;36299 B13440.114;36610 B13440.166;41676 B13440.115;41850 B\
    13440.94;42602 B13440.116;42803 B13440.96;41678 B13440.117;41856 B13440.145;42604 B13440.118;4\
    2810 B13440.146;43161 B13440.119;43294 B13440.102;43420 B13440.120;43481 B13440.104"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11556 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-262619) 16777216, degreeTerms% "11556 1;11560 -\
    1;20879 -1;21319 -1;21325 -1;21489 -1;33848 -1;34215 -1;34243 -1;34611 -1;33856 -1;34236 -1;34\
    244 -1;34619 -1;40564 -1;40718 -1;40726 -1;40850 -1;35749 -1;36315 -1;36299 -1;36610 -1;42351 \
    -1;42592 -1;42602 -1;42803 -1;42361 -1;42613 -1;42604 -1;42810 -1;43379 -1;43414 -1;43420 -1;4\
    3481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11560 B13440.72;20879 B13440.121;21319 B13440.75;21325 B13440.106;21489 B13440.76;33848 B13440\
    .122;34215 B13440.79;34243 B13440.108;34611 B13440.80;33856 B13440.123;34236 B13440.83;34244 B\
    13440.110;34619 B13440.84;40564 B13440.124;40718 B13440.87;40726 B13440.112;40850 B13440.88;35\
    749 B13440.167;36315 B13440.91;36299 B13440.114;36610 B13440.166;42351 B13440.126;42592 B13440\
    .95;42602 B13440.116;42803 B13440.96;42361 B13440.160;42613 B13440.99;42604 B13440.118;42810 B\
    13440.146;43379 B13440.128;43414 B13440.103;43420 B13440.120;43481 B13440.104"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11556 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-95003) 67108864, degreeTerms% "11556 1;1155\
    9 -1;28926 -1;29499 -1;29534 -1;30245 -1;33848 -1;34215 -1;34243 -1;34611 -1;37501 -1;3770\
    4 -1;37725 -1;37823 -1;40564 -1;40718 -1;40726 -1;40850 -1;40377 -1;41667 -1;41676 -1;4185\
    0 -1;42351 -1;42592 -1;42602 -1;42803 -1;43080 -1;43153 -1;43161 -1;43294 -1;43379 -1;4341\
    4 -1;43420 -1;43481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11559 B13440.72;28926 B13440.130;29499 B13440.77;29534 B13440.107;30245 B13440.143;33848 B1344\
    0.122;34215 B13440.79;34243 B13440.108;34611 B13440.80;37501 B13440.131;37704 B13440.85;37725 \
    B13440.111;37823 B13440.136;40564 B13440.124;40718 B13440.87;40726 B13440.112;40850 B13440.88;\
    40377 B13440.132;41667 B13440.93;41676 B13440.115;41850 B13440.94;42351 B13440.126;42592 B1344\
    0.95;42602 B13440.116;42803 B13440.96;43080 B13440.133;43153 B13440.101;43161 B13440.119;4329\
    4 B13440.102;43379 B13440.128;43414 B13440.103;43420 B13440.120;43481 B13440.104"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11556 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (280785) 67108864, degreeTerms% "11556 1;1155\
    8 -1;28942 -1;29520 -1;29536 -1;30254 -1;33856 -1;34236 -1;34244 -1;34619 -1;37501 -1;3770\
    4 -1;37725 -1;37823 -1;40564 -1;40718 -1;40726 -1;40850 -1;40397 -1;41686 -1;41678 -1;4185\
    6 -1;42361 -1;42613 -1;42604 -1;42810 -1;43080 -1;43153 -1;43161 -1;43294 -1;43379 -1;4341\
    4 -1;43420 -1;43481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11558 B13440.72;28942 B13440.137;29520 B13440.81;29536 B13440.109;30254 B13440.144;33856 B1344\
    0.123;34236 B13440.83;34244 B13440.110;34619 B13440.84;37501 B13440.131;37704 B13440.85;37725 \
    B13440.111;37823 B13440.136;40564 B13440.124;40718 B13440.87;40726 B13440.112;40850 B13440.88;\
    40397 B13440.142;41686 B13440.97;41678 B13440.117;41856 B13440.145;42361 B13440.160;42613 B134\
    40.99;42604 B13440.118;42810 B13440.146;43080 B13440.133;43153 B13440.101;43161 B13440.119;432\
    94 B13440.102;43379 B13440.128;43414 B13440.103;43420 B13440.120;43481 B13440.104"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11556 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (11933) 16777216, degreeTerms% "11556 1;1155\
    7 -1;35149 -1;35370 -1;35357 -1;35593 -1;35749 -1;36315 -1;36299 -1;36610 -1;40377 -1;4166\
    7 -1;41676 -1;41850 -1;42351 -1;42592 -1;42602 -1;42803 -1;40397 -1;41686 -1;41678 -1;4185\
    6 -1;42361 -1;42613 -1;42604 -1;42810 -1;43080 -1;43153 -1;43161 -1;43294 -1;43379 -1;4341\
    4 -1;43420 -1;43481 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11557 B13440.72;35149 B13440.168;35370 B13440.89;35357 B13440.113;35593 B13440.165;35749 \
      B13440.167;36315 B13440.91;36299 B13440.114;36610 B13440.166;40377 B13440.132;41667 B134\
      40.93;41676 B13440.115;41850 B13440.94;42351 B13440.126;42592 B13440.95;42602 B13440.116\
      \x3b42803 B13440.96;40397 B13440.142;41686 B13440.97;41678 B13440.117;41856 B13440.145;4\
      2361 B13440.160;42613 B13440.99;42604 B13440.118;42810 B13440.146;43080 B13440.133;4315\
      3 B13440.101;43161 B13440.119;43294 B13440.102;43379 B13440.128;43414 B13440.103;43420 B\
      13440.120;43481 B13440.104"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11563 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-883725) 67108864, degreeTerms% "11563 1;11569 -\
    1;19818 -1;20770 -1;21314 -1;21490 -1;29500 -1;30246 -1;34216 -1;34612 -1;29523 -1;30257 -1;34\
    239 -1;34621 -1;37705 -1;37824 -1;40720 -1;40852 -1;35373 -1;35600 -1;36313 -1;36619 -1;41669 \
    -1;41851 -1;42595 -1;42805 -1;41689 -1;41860 -1;42617 -1;42815 -1;43157 -1;43298 -1;43415 -1;4\
    3482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11569 B13440.72;19818 B13440.73;20770 B13440.74;21314 B13440.75;21490 B13440.76;29500 B13440.7\
    7;30246 B13440.143;34216 B13440.79;34612 B13440.80;29523 B13440.81;30257 B13440.144;34239 B134\
    40.83;34621 B13440.84;37705 B13440.85;37824 B13440.136;40720 B13440.87;40852 B13440.88;35373 B\
    13440.89;35600 B13440.90;36313 B13440.91;36619 B13440.92;41669 B13440.93;41851 B13440.94;4259\
    5 B13440.95;42805 B13440.96;41689 B13440.97;41860 B13440.145;42617 B13440.99;42815 B13440.146;\
    43157 B13440.101;43298 B13440.102;43415 B13440.103;43482 B13440.104"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11563 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (511157) 33554432, degreeTerms% "11563 1;1156\
    8 -1;19838 -1;20770 -1;21341 -1;21490 -1;29545 -1;30246 -1;34261 -1;34612 -1;29558 -1;3025\
    7 -1;34269 -1;34621 -1;37734 -1;37824 -1;40741 -1;40852 -1;35387 -1;35600 -1;36333 -1;3661\
    9 -1;41703 -1;41851 -1;42633 -1;42805 -1;41715 -1;41860 -1;42647 -1;42815 -1;43178 -1;4329\
    8 -1;43430 -1;43482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11568 B13440.72;19838 B13440.105;20770 B13440.74;21341 B13440.106;21490 B13440.76;29545 B13440\
    .107;30246 B13440.143;34261 B13440.108;34612 B13440.80;29558 B13440.109;30257 B13440.144;3426\
    9 B13440.110;34621 B13440.84;37734 B13440.111;37824 B13440.136;40741 B13440.112;40852 B13440.8\
    8;35387 B13440.113;35600 B13440.90;36333 B13440.114;36619 B13440.92;41703 B13440.115;41851 B13\
    440.94;42633 B13440.116;42805 B13440.96;41715 B13440.117;41860 B13440.145;42647 B13440.118;428\
    15 B13440.146;43178 B13440.119;43298 B13440.102;43430 B13440.120;43482 B13440.104"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11563 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-148349) 67108864, degreeTerms% "11563 1;11567 -\
    1;20868 -1;21314 -1;21341 -1;21490 -1;33849 -1;34216 -1;34261 -1;34612 -1;33859 -1;34239 -1;34\
    269 -1;34621 -1;40566 -1;40720 -1;40741 -1;40852 -1;35743 -1;36313 -1;36333 -1;36619 -1;42354 \
    -1;42595 -1;42633 -1;42805 -1;42371 -1;42617 -1;42647 -1;42815 -1;43380 -1;43415 -1;43430 -1;4\
    3482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11567 B13440.72;20868 B13440.121;21314 B13440.75;21341 B13440.106;21490 B13440.76;33849 B13440\
    .122;34216 B13440.79;34261 B13440.108;34612 B13440.80;33859 B13440.123;34239 B13440.83;34269 B\
    13440.110;34621 B13440.84;40566 B13440.124;40720 B13440.87;40741 B13440.112;40852 B13440.88;35\
    743 B13440.125;36313 B13440.91;36333 B13440.114;36619 B13440.92;42354 B13440.126;42595 B13440.\
    95;42633 B13440.116;42805 B13440.96;42371 B13440.127;42617 B13440.99;42647 B13440.118;42815 B1\
    3440.146;43380 B13440.128;43415 B13440.103;43430 B13440.120;43482 B13440.104"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11563 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1605231) 67108864, degreeTerms% "11563 1;11566 -\
    1;28927 -1;29500 -1;29545 -1;30246 -1;33849 -1;34216 -1;34261 -1;34612 -1;37497 -1;37705 -1;37\
    734 -1;37824 -1;40566 -1;40720 -1;40741 -1;40852 -1;40366 -1;41669 -1;41703 -1;41851 -1;42354 \
    -1;42595 -1;42633 -1;42805 -1;43068 -1;43157 -1;43178 -1;43298 -1;43380 -1;43415 -1;43430 -1;4\
    3482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11566 B13440.72;28927 B13440.130;29500 B13440.77;29545 B13440.107;30246 B13440.143;33849 B1344\
    0.122;34216 B13440.79;34261 B13440.108;34612 B13440.80;37497 B13440.149;37705 B13440.85;37734 \
    B13440.111;37824 B13440.136;40566 B13440.124;40720 B13440.87;40741 B13440.112;40852 B13440.88;\
    40366 B13440.132;41669 B13440.93;41703 B13440.115;41851 B13440.94;42354 B13440.126;42595 B1344\
    0.95;42633 B13440.116;42805 B13440.96;43068 B13440.150;43157 B13440.101;43178 B13440.119;4329\
    8 B13440.102;43380 B13440.128;43415 B13440.103;43430 B13440.120;43482 B13440.104"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11563 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1638881) 67108864, degreeTerms% "11563 1;11565 -\
    1;28945 -1;29523 -1;29558 -1;30257 -1;33859 -1;34239 -1;34269 -1;34621 -1;37497 -1;37705 -1;37\
    734 -1;37824 -1;40566 -1;40720 -1;40741 -1;40852 -1;40404 -1;41689 -1;41715 -1;41860 -1;42371 \
    -1;42617 -1;42647 -1;42815 -1;43068 -1;43157 -1;43178 -1;43298 -1;43380 -1;43415 -1;43430 -1;4\
    3482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11565 B13440.72;28945 B13440.137;29523 B13440.81;29558 B13440.109;30257 B13440.144;33859 B1344\
    0.123;34239 B13440.83;34269 B13440.110;34621 B13440.84;37497 B13440.149;37705 B13440.85;37734 \
    B13440.111;37824 B13440.136;40566 B13440.124;40720 B13440.87;40741 B13440.112;40852 B13440.88;\
    40404 B13440.135;41689 B13440.97;41715 B13440.117;41860 B13440.145;42371 B13440.127;42617 B134\
    40.99;42647 B13440.118;42815 B13440.146;43068 B13440.150;43157 B13440.101;43178 B13440.119;432\
    98 B13440.102;43380 B13440.128;43415 B13440.103;43430 B13440.120;43482 B13440.104"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11563 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-183287) 67108864, degreeTerms% "11563 1;11\
    564 -1;35156 -1;35373 -1;35387 -1;35600 -1;35743 -1;36313 -1;36333 -1;36619 -1;40366 -1;41\
    669 -1;41703 -1;41851 -1;42354 -1;42595 -1;42633 -1;42805 -1;40404 -1;41689 -1;41715 -1;41\
    860 -1;42371 -1;42617 -1;42647 -1;42815 -1;43068 -1;43157 -1;43178 -1;43298 -1;43380 -1;43\
    415 -1;43430 -1;43482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11564 B13440.72;35156 B13440.134;35373 B13440.89;35387 B13440.113;35600 B13440.90;35743 B13440\
    .125;36313 B13440.91;36333 B13440.114;36619 B13440.92;40366 B13440.132;41669 B13440.93;41703 B\
    13440.115;41851 B13440.94;42354 B13440.126;42595 B13440.95;42633 B13440.116;42805 B13440.96;40\
    404 B13440.135;41689 B13440.97;41715 B13440.117;41860 B13440.145;42371 B13440.127;42617 B13440\
    .99;42647 B13440.118;42815 B13440.146;43068 B13440.150;43157 B13440.101;43178 B13440.119;4329\
    8 B13440.102;43380 B13440.128;43415 B13440.103;43430 B13440.120;43482 B13440.104"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11570 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-68399) 67108864, degreeTerms% "11570 1;11576 -\
    1;19819 -1;20771 -1;21315 -1;21491 -1;29502 -1;30248 -1;34218 -1;34614 -1;29521 -1;30255 -1;34\
    237 -1;34620 -1;37707 -1;37825 -1;40721 -1;40853 -1;35374 -1;35601 -1;36314 -1;36620 -1;41670 \
    -1;41852 -1;42596 -1;42806 -1;41688 -1;41859 -1;42616 -1;42814 -1;43158 -1;43299 -1;43416 -1;4\
    3483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11576 B13440.72;19819 B13440.73;20771 B13440.74;21315 B13440.75;21491 B13440.76;29502 B13440.7\
    7;30248 B13440.143;34218 B13440.79;34614 B13440.80;29521 B13440.81;30255 B13440.144;34237 B134\
    40.83;34620 B13440.84;37707 B13440.85;37825 B13440.136;40721 B13440.87;40853 B13440.88;35374 B\
    13440.89;35601 B13440.90;36314 B13440.91;36620 B13440.92;41670 B13440.93;41852 B13440.94;4259\
    6 B13440.95;42806 B13440.96;41688 B13440.97;41859 B13440.145;42616 B13440.99;42814 B13440.146;\
    43158 B13440.101;43299 B13440.102;43416 B13440.103;43483 B13440.104"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11570 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-87573) 16777216, degreeTerms% "11570 1;11575 -\
    1;19839 -1;20771 -1;21342 -1;21491 -1;29547 -1;30248 -1;34263 -1;34614 -1;29556 -1;30255 -1;34\
    267 -1;34620 -1;37736 -1;37825 -1;40742 -1;40853 -1;35388 -1;35601 -1;36334 -1;36620 -1;41704 \
    -1;41852 -1;42634 -1;42806 -1;41714 -1;41859 -1;42646 -1;42814 -1;43179 -1;43299 -1;43431 -1;4\
    3483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11575 B13440.72;19839 B13440.105;20771 B13440.74;21342 B13440.156;21491 B13440.76;29547 B13440\
    .107;30248 B13440.143;34263 B13440.108;34614 B13440.80;29556 B13440.109;30255 B13440.144;3426\
    7 B13440.110;34620 B13440.84;37736 B13440.111;37825 B13440.136;40742 B13440.112;40853 B13440.8\
    8;35388 B13440.113;35601 B13440.90;36334 B13440.159;36620 B13440.92;41704 B13440.115;41852 B13\
    440.94;42634 B13440.116;42806 B13440.96;41714 B13440.117;41859 B13440.145;42646 B13440.118;428\
    14 B13440.146;43179 B13440.119;43299 B13440.102;43431 B13440.120;43483 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11570 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (829805) 33554432, degreeTerms% "11570 1;11574 -\
    1;20869 -1;21315 -1;21342 -1;21491 -1;33851 -1;34218 -1;34263 -1;34614 -1;33857 -1;34237 -1;34\
    267 -1;34620 -1;40567 -1;40721 -1;40742 -1;40853 -1;35744 -1;36314 -1;36334 -1;36620 -1;42355 \
    -1;42596 -1;42634 -1;42806 -1;42370 -1;42616 -1;42646 -1;42814 -1;43381 -1;43416 -1;43431 -1;4\
    3483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11574 B13440.72;20869 B13440.169;21315 B13440.75;21342 B13440.156;21491 B13440.76;33851 B13440\
    .122;34218 B13440.79;34263 B13440.108;34614 B13440.80;33857 B13440.123;34237 B13440.83;34267 B\
    13440.110;34620 B13440.84;40567 B13440.124;40721 B13440.87;40742 B13440.112;40853 B13440.88;35\
    744 B13440.170;36314 B13440.91;36334 B13440.159;36620 B13440.92;42355 B13440.126;42596 B13440.\
    95;42634 B13440.116;42806 B13440.96;42370 B13440.127;42616 B13440.99;42646 B13440.118;42814 B1\
    3440.146;43381 B13440.128;43416 B13440.103;43431 B13440.120;43483 B13440.104"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11570 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (143957) 8388608, degreeTerms% "11570 1;1157\
    3 -1;28929 -1;29502 -1;29547 -1;30248 -1;33851 -1;34218 -1;34263 -1;34614 -1;37500 -1;3770\
    7 -1;37736 -1;37825 -1;40567 -1;40721 -1;40742 -1;40853 -1;40379 -1;41670 -1;41704 -1;4185\
    2 -1;42355 -1;42596 -1;42634 -1;42806 -1;43071 -1;43158 -1;43179 -1;43299 -1;43381 -1;4341\
    6 -1;43431 -1;43483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11573 B13440.72;28929 B13440.130;29502 B13440.77;29547 B13440.107;30248 B13440.143;33851 B1344\
    0.122;34218 B13440.79;34263 B13440.108;34614 B13440.80;37500 B13440.149;37707 B13440.85;37736 \
    B13440.111;37825 B13440.136;40567 B13440.124;40721 B13440.87;40742 B13440.112;40853 B13440.88;\
    40379 B13440.132;41670 B13440.93;41704 B13440.115;41852 B13440.94;42355 B13440.126;42596 B1344\
    0.95;42634 B13440.116;42806 B13440.96;43071 B13440.171;43158 B13440.101;43179 B13440.119;4329\
    9 B13440.102;43381 B13440.128;43416 B13440.103;43431 B13440.120;43483 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11570 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (603987) 33554432, degreeTerms% "11570 1;11572 -\
    1;28943 -1;29521 -1;29556 -1;30255 -1;33857 -1;34237 -1;34267 -1;34620 -1;37500 -1;37707 -1;37\
    736 -1;37825 -1;40567 -1;40721 -1;40742 -1;40853 -1;40372 -1;41688 -1;41714 -1;41859 -1;42370 \
    -1;42616 -1;42646 -1;42814 -1;43071 -1;43158 -1;43179 -1;43299 -1;43381 -1;43416 -1;43431 -1;4\
    3483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11572 B13440.72;28943 B13440.137;29521 B13440.81;29556 B13440.109;30255 B13440.144;33857 B1344\
    0.123;34237 B13440.83;34267 B13440.110;34620 B13440.84;37500 B13440.149;37707 B13440.85;37736 \
    B13440.111;37825 B13440.136;40567 B13440.124;40721 B13440.87;40742 B13440.112;40853 B13440.88;\
    40372 B13440.135;41688 B13440.97;41714 B13440.117;41859 B13440.145;42370 B13440.127;42616 B134\
    40.99;42646 B13440.118;42814 B13440.146;43071 B13440.171;43158 B13440.101;43179 B13440.119;432\
    99 B13440.102;43381 B13440.128;43416 B13440.103;43431 B13440.120;43483 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13552


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11570 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1128001) 67108864, degreeTerms% "11570 1;11571 -\
    1;35157 -1;35374 -1;35388 -1;35601 -1;35744 -1;36314 -1;36334 -1;36620 -1;40379 -1;41670 -1;41\
    704 -1;41852 -1;42355 -1;42596 -1;42634 -1;42806 -1;40372 -1;41688 -1;41714 -1;41859 -1;42370 \
    -1;42616 -1;42646 -1;42814 -1;43071 -1;43158 -1;43179 -1;43299 -1;43381 -1;43416 -1;43431 -1;4\
    3483 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11571 B13440.72;35157 B13440.134;35374 B13440.89;35388 B13440.113;35601 B13440.90;35744 B13440\
    .170;36314 B13440.91;36334 B13440.159;36620 B13440.92;40379 B13440.132;41670 B13440.93;41704 B\
    13440.115;41852 B13440.94;42355 B13440.126;42596 B13440.95;42634 B13440.116;42806 B13440.96;40\
    372 B13440.135;41688 B13440.97;41714 B13440.117;41859 B13440.145;42370 B13440.127;42616 B13440\
    .99;42646 B13440.118;42814 B13440.146;43071 B13440.171;43158 B13440.101;43179 B13440.119;4329\
    9 B13440.102;43381 B13440.128;43416 B13440.103;43431 B13440.120;43483 B13440.104"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11577 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-322619) 16777216, degreeTerms% "11577 1;11582 -\
    1;19820 -1;20772 -1;21320 -1;21492 -1;29533 -2;30258 -2;34241 -2;34623 -2;37724 -1;37826 -1;40\
    724 -1;40854 -1;35352 -1;35588 -1;36292 -1;36607 -1;41673 -2;41853 -2;42599 -2;42807 -2;43159 \
    -1;43300 -1;43417 -1;43484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11582 B13440.72;19820 B13440.73;20772 B13440.74;21320 B13440.75;21492 B13440.76;29533 B13440.7\
    7;30258 B13440.78;34241 B13440.79;34623 B13440.80;29533 B13440.81;30258 B13440.82;34241 B13440\
    .83;34623 B13440.84;37724 B13440.85;37826 B13440.136;40724 B13440.87;40854 B13440.88;35352 B13\
    440.89;35588 B13440.90;36292 B13440.91;36607 B13440.92;41673 B13440.93;41853 B13440.94;42599 B\
    13440.95;42807 B13440.96;41673 B13440.97;41853 B13440.98;42599 B13440.99;42807 B13440.100;4315\
    9 B13440.101;43300 B13440.102;43417 B13440.103;43484 B13440.104"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11577 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1126207) 33554432, degreeTerms% "11577 1;11581 \
    -1;19840 -1;20772 -1;21350 -1;21492 -1;29559 -2;30258 -2;34271 -2;34623 -2;37742 -1;37826 -1;4\
    0745 -1;40854 -1;35381 -1;35588 -1;36336 -1;36607 -1;41707 -2;41853 -2;42637 -2;42807 -2;4318\
    0 -1;43300 -1;43432 -1;43484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11581 B13440.72;19840 B13440.105;20772 B13440.74;21350 B13440.106;21492 B13440.76;29559 B13440\
    .107;30258 B13440.78;34271 B13440.108;34623 B13440.80;29559 B13440.109;30258 B13440.82;34271 B\
    13440.110;34623 B13440.84;37742 B13440.111;37826 B13440.136;40745 B13440.112;40854 B13440.88;3\
    5381 B13440.113;35588 B13440.90;36336 B13440.114;36607 B13440.92;41707 B13440.115;41853 B13440\
    .94;42637 B13440.116;42807 B13440.96;41707 B13440.117;41853 B13440.98;42637 B13440.118;42807 B\
    13440.100;43180 B13440.119;43300 B13440.102;43432 B13440.120;43484 B13440.104"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11577 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3682195) 67108864, degreeTerms% "11577 1;11580 \
    -1;20880 -1;21320 -1;21350 -1;21492 -1;33861 -2;34241 -2;34271 -2;34623 -2;40570 -1;40724 -1;4\
    0745 -1;40854 -1;35746 -1;36292 -1;36336 -1;36607 -1;42358 -2;42599 -2;42637 -2;42807 -2;4338\
    2 -1;43417 -1;43432 -1;43484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11580 B13440.72;20880 B13440.121;21320 B13440.75;21350 B13440.106;21492 B13440.76;33861 B13440\
    .122;34241 B13440.79;34271 B13440.108;34623 B13440.80;33861 B13440.123;34241 B13440.83;34271 B\
    13440.110;34623 B13440.84;40570 B13440.124;40724 B13440.87;40745 B13440.112;40854 B13440.88;35\
    746 B13440.125;36292 B13440.91;36336 B13440.114;36607 B13440.92;42358 B13440.126;42599 B13440.\
    95;42637 B13440.116;42807 B13440.96;42358 B13440.127;42599 B13440.99;42637 B13440.118;42807 B1\
    3440.100;43382 B13440.128;43417 B13440.103;43432 B13440.120;43484 B13440.104"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11577 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3528863) 67108864, degreeTerms% "11577 1;11\
    579 -1;28946 -1;29533 -1;29559 -1;30258 -1;33861 -1;34241 -1;34271 -1;34623 -1;37508 -1;37\
    724 -1;37742 -1;37826 -1;40570 -1;40724 -1;40745 -1;40854 -1;40390 -1;41673 -1;41707 -1;41\
    853 -1;42358 -1;42599 -1;42637 -1;42807 -1;43082 -1;43159 -1;43180 -1;43300 -1;43382 -1;43\
    417 -1;43432 -1;43484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11579 B13440.129;28946 B13440.130;29533 B13440.77;29559 B13440.107;30258 B13440.78;33861 B1344\
    0.122;34241 B13440.79;34271 B13440.108;34623 B13440.80;37508 B13440.131;37724 B13440.85;37742 \
    B13440.111;37826 B13440.136;40570 B13440.124;40724 B13440.87;40745 B13440.112;40854 B13440.88;\
    40390 B13440.132;41673 B13440.93;41707 B13440.115;41853 B13440.94;42358 B13440.126;42599 B1344\
    0.95;42637 B13440.116;42807 B13440.96;43082 B13440.133;43159 B13440.101;43180 B13440.119;4330\
    0 B13440.102;43382 B13440.128;43417 B13440.103;43432 B13440.120;43484 B13440.104"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3528863) 67108864, degreeTerms% "11577 1;11\
    579 -1;28946 -1;29533 -1;29559 -1;30258 -1;33861 -1;34241 -1;34271 -1;34623 -1;37508 -1;37\
    724 -1;37742 -1;37826 -1;40570 -1;40724 -1;40745 -1;40854 -1;40390 -1;41673 -1;41707 -1;41\
    853 -1;42358 -1;42599 -1;42637 -1;42807 -1;43082 -1;43159 -1;43180 -1;43300 -1;43382 -1;43\
    417 -1;43432 -1;43484 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11577 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-369699) 16777216, degreeTerms% "11577 1;11578 -\
    1;35146 -1;35352 -1;35381 -1;35588 -1;35746 -1;36292 -1;36336 -1;36607 -1;40390 -2;41673 -2;41\
    707 -2;41853 -2;42358 -2;42599 -2;42637 -2;42807 -2;43082 -1;43159 -1;43180 -1;43300 -1;43382 \
    -1;43417 -1;43432 -1;43484 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11578 B13440.72;35146 B13440.134;35352 B13440.89;35381 B13440.113;35588 B13440.90;35746 B13440\
    .125;36292 B13440.91;36336 B13440.114;36607 B13440.92;40390 B13440.132;41673 B13440.93;41707 B\
    13440.115;41853 B13440.94;42358 B13440.126;42599 B13440.95;42637 B13440.116;42807 B13440.96;40\
    390 B13440.135;41673 B13440.97;41707 B13440.117;41853 B13440.98;42358 B13440.127;42599 B13440.\
    99;42637 B13440.118;42807 B13440.100;43082 B13440.133;43159 B13440.101;43180 B13440.119;43300 \
    B13440.102;43382 B13440.128;43417 B13440.103;43432 B13440.120;43484 B13440.104"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11583 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (633973) 67108864, degreeTerms% "11583 1;1158\
    7 -1;19824 -1;20774 -1;21326 -1;21493 -1;29537 -2;30259 -2;34245 -2;34624 -2;37727 -1;3782\
    7 -1;40727 -1;40855 -1;35356 -1;35591 -1;36298 -1;36609 -1;41677 -2;41855 -2;42603 -2;4280\
    9 -2;43162 -1;43301 -1;43421 -1;43485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11587 B13440.138;19824 B13440.73;20774 B13440.74;21326 B13440.75;21493 B13440.76;29537 B13440.\
    77;30259 B13440.78;34245 B13440.79;34624 B13440.80;29537 B13440.81;30259 B13440.82;34245 B1344\
    0.83;34624 B13440.84;37727 B13440.85;37827 B13440.136;40727 B13440.87;40855 B13440.88;35356 B1\
    3440.89;35591 B13440.90;36298 B13440.91;36609 B13440.92;41677 B13440.93;41855 B13440.94;42603 \
    B13440.95;42809 B13440.96;41677 B13440.97;41855 B13440.98;42603 B13440.99;42809 B13440.100;431\
    62 B13440.101;43301 B13440.102;43421 B13440.103;43485 B13440.104"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (633973) 67108864, degreeTerms% "11583 1;1158\
    7 -1;19824 -1;20774 -1;21326 -1;21493 -1;29537 -2;30259 -2;34245 -2;34624 -2;37727 -1;3782\
    7 -1;40727 -1;40855 -1;35356 -1;35591 -1;36298 -1;36609 -1;41677 -2;41855 -2;42603 -2;4280\
    9 -2;43162 -1;43301 -1;43421 -1;43485 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11583 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2402373) 67108864, degreeTerms% "11583 1;11586 \
    -1;20881 -1;21326 -2;21493 -1;33862 -2;34245 -4;34624 -2;40571 -1;40727 -2;40855 -1;35748 -1;3\
    6298 -2;36609 -1;42360 -2;42603 -4;42809 -2;43383 -1;43421 -2;43485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11586 B13440.72;20881 B13440.121;21326 B13440.75;21326 B13440.106;21493 B13440.76;33862 B13440\
    .122;34245 B13440.79;34245 B13440.108;34624 B13440.80;33862 B13440.123;34245 B13440.83;34245 B\
    13440.110;34624 B13440.84;40571 B13440.124;40727 B13440.87;40727 B13440.112;40855 B13440.88;35\
    748 B13440.125;36298 B13440.91;36298 B13440.114;36609 B13440.92;42360 B13440.126;42603 B13440.\
    95;42603 B13440.116;42809 B13440.96;42360 B13440.127;42603 B13440.99;42603 B13440.118;42809 B1\
    3440.100;43383 B13440.128;43421 B13440.103;43421 B13440.120;43485 B13440.104"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11583 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-728795) 33554432, degreeTerms% "11583 1;11585 \
    -1;28947 -1;29537 -2;30259 -1;33862 -1;34245 -2;34624 -1;37509 -1;37727 -2;37827 -1;40571 -1;4\
    0727 -2;40855 -1;40391 -1;41677 -2;41855 -1;42360 -1;42603 -2;42809 -1;43083 -1;43162 -2;4330\
    1 -1;43383 -1;43421 -2;43485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11585 B13440.129;28947 B13440.130;29537 B13440.77;29537 B13440.107;30259 B13440.78;33862 B1344\
    0.122;34245 B13440.79;34245 B13440.108;34624 B13440.80;37509 B13440.131;37727 B13440.85;37727 \
    B13440.111;37827 B13440.136;40571 B13440.124;40727 B13440.87;40727 B13440.112;40855 B13440.88;\
    40391 B13440.132;41677 B13440.93;41677 B13440.115;41855 B13440.94;42360 B13440.126;42603 B1344\
    0.95;42603 B13440.116;42809 B13440.96;43083 B13440.133;43162 B13440.101;43162 B13440.119;4330\
    1 B13440.102;43383 B13440.128;43421 B13440.103;43421 B13440.120;43485 B13440.104"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-728795) 33554432, degreeTerms% "11583 1;11585 \
    -1;28947 -1;29537 -2;30259 -1;33862 -1;34245 -2;34624 -1;37509 -1;37727 -2;37827 -1;40571 -1;4\
    0727 -2;40855 -1;40391 -1;41677 -2;41855 -1;42360 -1;42603 -2;42809 -1;43083 -1;43162 -2;4330\
    1 -1;43383 -1;43421 -2;43485 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11583 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-413111) 67108864, degreeTerms% "11583 1;11584 \
    -1;35148 -1;35356 -2;35591 -1;35748 -1;36298 -2;36609 -1;40391 -2;41677 -4;41855 -2;42360 -2;4\
    2603 -4;42809 -2;43083 -1;43162 -2;43301 -1;43383 -1;43421 -2;43485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11584 B13440.72;35148 B13440.134;35356 B13440.89;35356 B13440.113;35591 B13440.90;35748 B13440\
    .125;36298 B13440.91;36298 B13440.114;36609 B13440.92;40391 B13440.132;41677 B13440.93;41677 B\
    13440.115;41855 B13440.94;42360 B13440.126;42603 B13440.95;42603 B13440.116;42809 B13440.96;40\
    391 B13440.135;41677 B13440.97;41677 B13440.117;41855 B13440.98;42360 B13440.127;42603 B13440.\
    99;42603 B13440.118;42809 B13440.100;43083 B13440.133;43162 B13440.101;43162 B13440.119;43301 \
    B13440.102;43383 B13440.128;43421 B13440.103;43421 B13440.120;43485 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11588 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1665829) 33554432, degreeTerms% "11588 1;1\
    1594 -1;19825 -1;20776 -1;21323 -1;21494 -1;29538 -1;30260 -1;34246 -1;34625 -1;29540 -1;3\
    0261 -1;34248 -1;34626 -1;37728 -1;37828 -1;40729 -1;40857 -1;35358 -1;35594 -1;36297 -1;3\
    6612 -1;41679 -1;41857 -1;42606 -1;42812 -1;41680 -1;41858 -1;42607 -1;42813 -1;43165 -1;4\
    3304 -1;43422 -1;43486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11594 B13440.72;19825 B13440.73;20776 B13440.74;21323 B13440.75;21494 B13440.76;29538 B13440.7\
    7;30260 B13440.78;34246 B13440.79;34625 B13440.80;29540 B13440.81;30261 B13440.82;34248 B13440\
    .83;34626 B13440.84;37728 B13440.85;37828 B13440.136;40729 B13440.87;40857 B13440.88;35358 B13\
    440.89;35594 B13440.90;36297 B13440.91;36612 B13440.92;41679 B13440.93;41857 B13440.94;42606 B\
    13440.95;42812 B13440.96;41680 B13440.97;41858 B13440.98;42607 B13440.99;42813 B13440.100;4316\
    5 B13440.101;43304 B13440.102;43422 B13440.103;43486 B13440.104"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11588 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-41845) 1048576, degreeTerms% "11588 1;1159\
    3 -1;19841 -1;20776 -1;21343 -1;21494 -1;29560 -1;30260 -1;34272 -1;34625 -1;29562 -1;3026\
    1 -1;34274 -1;34626 -1;37743 -1;37828 -1;40747 -1;40857 -1;35383 -1;35594 -1;36332 -1;3661\
    2 -1;41709 -1;41857 -1;42640 -1;42812 -1;41710 -1;41858 -1;42641 -1;42813 -1;43183 -1;4330\
    4 -1;43433 -1;43486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11593 B13440.72;19841 B13440.105;20776 B13440.74;21343 B13440.106;21494 B13440.76;29560 B13440\
    .107;30260 B13440.78;34272 B13440.108;34625 B13440.80;29562 B13440.109;30261 B13440.82;34274 B\
    13440.110;34626 B13440.84;37743 B13440.111;37828 B13440.136;40747 B13440.112;40857 B13440.88;3\
    5383 B13440.113;35594 B13440.90;36332 B13440.114;36612 B13440.92;41709 B13440.115;41857 B13440\
    .94;42640 B13440.116;42812 B13440.96;41710 B13440.117;41858 B13440.98;42641 B13440.118;42813 B\
    13440.100;43183 B13440.119;43304 B13440.102;43433 B13440.120;43486 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11588 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1036769) 67108864, degreeTerms% "11588 1;1\
    1592 -1;20870 -1;21323 -1;21343 -1;21494 -1;33863 -1;34246 -1;34272 -1;34625 -1;33865 -1;3\
    4248 -1;34274 -1;34626 -1;40573 -1;40729 -1;40747 -1;40857 -1;35742 -1;36297 -1;36332 -1;3\
    6612 -1;42363 -1;42606 -1;42640 -1;42812 -1;42364 -1;42607 -1;42641 -1;42813 -1;43384 -1;4\
    3422 -1;43433 -1;43486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11592 B13440.72;20870 B13440.121;21323 B13440.75;21343 B13440.106;21494 B13440.76;33863 B13440\
    .122;34246 B13440.79;34272 B13440.108;34625 B13440.80;33865 B13440.123;34248 B13440.83;34274 B\
    13440.110;34626 B13440.84;40573 B13440.124;40729 B13440.87;40747 B13440.112;40857 B13440.88;35\
    742 B13440.125;36297 B13440.91;36332 B13440.114;36612 B13440.92;42363 B13440.126;42606 B13440.\
    95;42640 B13440.116;42812 B13440.96;42364 B13440.127;42607 B13440.99;42641 B13440.118;42813 B1\
    3440.100;43384 B13440.128;43422 B13440.103;43433 B13440.120;43486 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13552
end
end
end
