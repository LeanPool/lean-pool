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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows13248
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P067

public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P071

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0212 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13568


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11588 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-46123) 4194304, degreeTerms% "11588 1;1159\
    1 -1;28948 -1;29538 -1;29560 -1;30260 -1;33863 -1;34246 -1;34272 -1;34625 -1;37507 -1;3772\
    8 -1;37743 -1;37828 -1;40573 -1;40729 -1;40747 -1;40857 -1;40368 -1;41679 -1;41709 -1;4185\
    7 -1;42363 -1;42606 -1;42640 -1;42812 -1;43073 -1;43165 -1;43183 -1;43304 -1;43384 -1;4342\
    2 -1;43433 -1;43486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11591 B13440.72;28948 B13440.130;29538 B13440.77;29560 B13440.107;30260 B13440.78;33863 B13440\
    .122;34246 B13440.79;34272 B13440.108;34625 B13440.80;37507 B13440.149;37728 B13440.85;37743 B\
    13440.111;37828 B13440.136;40573 B13440.124;40729 B13440.87;40747 B13440.112;40857 B13440.88;4\
    0368 B13440.132;41679 B13440.93;41709 B13440.115;41857 B13440.94;42363 B13440.126;42606 B13440\
    .95;42640 B13440.116;42812 B13440.96;43073 B13440.150;43165 B13440.101;43183 B13440.119;43304 \
    B13440.102;43384 B13440.128;43422 B13440.103;43433 B13440.120;43486 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11588 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-459111) 33554432, degreeTerms% "11588 1;11590 -\
    1;28950 -1;29540 -1;29562 -1;30261 -1;33865 -1;34248 -1;34274 -1;34626 -1;37507 -1;37728 -1;37\
    743 -1;37828 -1;40573 -1;40729 -1;40747 -1;40857 -1;40393 -1;41680 -1;41710 -1;41858 -1;42364 \
    -1;42607 -1;42641 -1;42813 -1;43073 -1;43165 -1;43183 -1;43304 -1;43384 -1;43422 -1;43433 -1;4\
    3486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11590 B13440.72;28950 B13440.137;29540 B13440.81;29562 B13440.109;30261 B13440.82;33865 B13440\
    .123;34248 B13440.83;34274 B13440.110;34626 B13440.84;37507 B13440.149;37728 B13440.85;37743 B\
    13440.111;37828 B13440.136;40573 B13440.124;40729 B13440.87;40747 B13440.112;40857 B13440.88;4\
    0393 B13440.135;41680 B13440.97;41710 B13440.117;41858 B13440.98;42364 B13440.127;42607 B13440\
    .99;42641 B13440.118;42813 B13440.100;43073 B13440.150;43165 B13440.101;43183 B13440.119;4330\
    4 B13440.102;43384 B13440.128;43422 B13440.103;43433 B13440.120;43486 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11588 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1157835) 67108864, degreeTerms% "11588 1;11\
    589 -1;35150 -1;35358 -1;35383 -1;35594 -1;35742 -1;36297 -1;36332 -1;36612 -1;40368 -1;41\
    679 -1;41709 -1;41857 -1;42363 -1;42606 -1;42640 -1;42812 -1;40393 -1;41680 -1;41710 -1;41\
    858 -1;42364 -1;42607 -1;42641 -1;42813 -1;43073 -1;43165 -1;43183 -1;43304 -1;43384 -1;43\
    422 -1;43433 -1;43486 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11589 B13440.72;35150 B13440.134;35358 B13440.89;35383 B13440.113;35594 B13440.90;35742 B13440\
    .125;36297 B13440.91;36332 B13440.114;36612 B13440.92;40368 B13440.132;41679 B13440.93;41709 B\
    13440.115;41857 B13440.94;42363 B13440.126;42606 B13440.95;42640 B13440.116;42812 B13440.96;40\
    393 B13440.135;41680 B13440.97;41710 B13440.117;41858 B13440.98;42364 B13440.127;42607 B13440.\
    99;42641 B13440.118;42813 B13440.100;43073 B13440.150;43165 B13440.101;43183 B13440.119;43304 \
    B13440.102;43384 B13440.128;43422 B13440.103;43433 B13440.120;43486 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11595 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (251589) 67108864, degreeTerms% "11595 1;1160\
    0 -1;19842 -1;20777 -1;21338 -1;21495 -1;29563 -1;30262 -1;34276 -1;34628 -1;29568 -1;3026\
    4 -1;34283 -1;34632 -1;37745 -1;37829 -1;40752 -1;40860 -1;35390 -1;35603 -1;36330 -1;3662\
    5 -1;41718 -1;41861 -1;42655 -1;42819 -1;41722 -1;41865 -1;42659 -1;42823 -1;43191 -1;4331\
    2 -1;43434 -1;43487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11600 B13440.138;19842 B13440.73;20777 B13440.74;21338 B13440.75;21495 B13440.76;29563 B13440.\
    77;30262 B13440.78;34276 B13440.79;34628 B13440.80;29568 B13440.81;30264 B13440.82;34283 B1344\
    0.83;34632 B13440.84;37745 B13440.85;37829 B13440.136;40752 B13440.87;40860 B13440.88;35390 B1\
    3440.89;35603 B13440.90;36330 B13440.91;36625 B13440.92;41718 B13440.93;41861 B13440.94;42655 \
    B13440.95;42819 B13440.96;41722 B13440.97;41865 B13440.98;42659 B13440.99;42823 B13440.100;431\
    91 B13440.101;43312 B13440.102;43434 B13440.103;43487 B13440.104"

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
noncomputable def row4 : WeightedRow := ⟨mkRat (251589) 67108864, degreeTerms% "11595 1;1160\
    0 -1;19842 -1;20777 -1;21338 -1;21495 -1;29563 -1;30262 -1;34276 -1;34628 -1;29568 -1;3026\
    4 -1;34283 -1;34632 -1;37745 -1;37829 -1;40752 -1;40860 -1;35390 -1;35603 -1;36330 -1;3662\
    5 -1;41718 -1;41861 -1;42655 -1;42819 -1;41722 -1;41865 -1;42659 -1;42823 -1;43191 -1;4331\
    2 -1;43434 -1;43487 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11595 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (161405) 8388608, degreeTerms% "11595 1;1159\
    9 -1;20865 -1;21338 -2;21495 -1;33867 -1;34276 -2;34628 -1;33874 -1;34283 -2;34632 -1;4057\
    8 -1;40752 -2;40860 -1;35740 -1;36330 -2;36625 -1;42379 -1;42655 -2;42819 -1;42383 -1;4265\
    9 -2;42823 -1;43385 -1;43434 -2;43487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11599 B13440.72;20865 B13440.121;21338 B13440.75;21338 B13440.106;21495 B13440.76;33867 B13440\
    .122;34276 B13440.79;34276 B13440.108;34628 B13440.80;33874 B13440.123;34283 B13440.83;34283 B\
    13440.110;34632 B13440.84;40578 B13440.124;40752 B13440.87;40752 B13440.112;40860 B13440.88;35\
    740 B13440.125;36330 B13440.91;36330 B13440.114;36625 B13440.92;42379 B13440.126;42655 B13440.\
    95;42655 B13440.116;42819 B13440.96;42383 B13440.127;42659 B13440.99;42659 B13440.118;42823 B1\
    3440.100;43385 B13440.128;43434 B13440.103;43434 B13440.120;43487 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11595 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (25733) 2097152, degreeTerms% "11595 1;11598 \
    -1;28951 -1;29563 -2;30262 -1;33867 -1;34276 -2;34628 -1;37502 -1;37745 -2;37829 -1;40578 \
    -1;40752 -2;40860 -1;40365 -1;41718 -2;41861 -1;42379 -1;42655 -2;42819 -1;43067 -1;43191 \
    -2;43312 -1;43385 -1;43434 -2;43487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11598 B13440.72;28951 B13440.130;29563 B13440.77;29563 B13440.107;30262 B13440.78;33867 B13440\
    .122;34276 B13440.79;34276 B13440.108;34628 B13440.80;37502 B13440.149;37745 B13440.85;37745 B\
    13440.111;37829 B13440.136;40578 B13440.124;40752 B13440.87;40752 B13440.112;40860 B13440.88;4\
    0365 B13440.132;41718 B13440.93;41718 B13440.115;41861 B13440.94;42379 B13440.126;42655 B13440\
    .95;42655 B13440.116;42819 B13440.96;43067 B13440.150;43191 B13440.101;43191 B13440.119;43312 \
    B13440.102;43385 B13440.128;43434 B13440.103;43434 B13440.120;43487 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11595 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (455595) 33554432, degreeTerms% "11595 1;1159\
    7 -1;28956 -1;29568 -2;30264 -1;33874 -1;34283 -2;34632 -1;37502 -1;37745 -2;37829 -1;4057\
    8 -1;40752 -2;40860 -1;40402 -1;41722 -2;41865 -1;42383 -1;42659 -2;42823 -1;43067 -1;4319\
    1 -2;43312 -1;43385 -1;43434 -2;43487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11597 B13440.72;28956 B13440.137;29568 B13440.81;29568 B13440.109;30264 B13440.82;33874 B13440\
    .123;34283 B13440.83;34283 B13440.110;34632 B13440.84;37502 B13440.149;37745 B13440.85;37745 B\
    13440.111;37829 B13440.136;40578 B13440.124;40752 B13440.87;40752 B13440.112;40860 B13440.88;4\
    0402 B13440.135;41722 B13440.97;41722 B13440.117;41865 B13440.98;42383 B13440.127;42659 B13440\
    .99;42659 B13440.118;42823 B13440.100;43067 B13440.150;43191 B13440.101;43191 B13440.119;4331\
    2 B13440.102;43385 B13440.128;43434 B13440.103;43434 B13440.120;43487 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11595 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (643713) 67108864, degreeTerms% "11595 1;1159\
    6 -1;35159 -1;35390 -2;35603 -1;35740 -1;36330 -2;36625 -1;40365 -1;41718 -2;41861 -1;4237\
    9 -1;42655 -2;42819 -1;40402 -1;41722 -2;41865 -1;42383 -1;42659 -2;42823 -1;43067 -1;4319\
    1 -2;43312 -1;43385 -1;43434 -2;43487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11596 B13440.72;35159 B13440.134;35390 B13440.89;35390 B13440.113;35603 B13440.90;35740 B13440\
    .125;36330 B13440.91;36330 B13440.114;36625 B13440.92;40365 B13440.132;41718 B13440.93;41718 B\
    13440.115;41861 B13440.94;42379 B13440.126;42655 B13440.95;42655 B13440.116;42819 B13440.96;40\
    402 B13440.135;41722 B13440.97;41722 B13440.117;41865 B13440.98;42383 B13440.127;42659 B13440.\
    99;42659 B13440.118;42823 B13440.100;43067 B13440.150;43191 B13440.101;43191 B13440.119;43312 \
    B13440.102;43385 B13440.128;43434 B13440.103;43434 B13440.120;43487 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11601 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-818273) 67108864, degreeTerms% "11601 1;11605 -\
    1;19843 -1;20778 -1;21339 -1;21496 -1;29565 -2;30263 -2;34278 -2;34630 -2;37747 -1;37830 -1;40\
    753 -1;40861 -1;35391 -1;35604 -1;36331 -1;36626 -1;41719 -2;41862 -2;42656 -2;42820 -2;43192 \
    -1;43313 -1;43435 -1;43488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11605 B13440.138;19843 B13440.73;20778 B13440.74;21339 B13440.75;21496 B13440.76;29565 B13440.\
    77;30263 B13440.78;34278 B13440.79;34630 B13440.80;29565 B13440.81;30263 B13440.82;34278 B1344\
    0.83;34630 B13440.84;37747 B13440.85;37830 B13440.86;40753 B13440.87;40861 B13440.88;35391 B13\
    440.89;35604 B13440.90;36331 B13440.91;36626 B13440.92;41719 B13440.93;41862 B13440.94;42656 B\
    13440.95;42820 B13440.96;41719 B13440.97;41862 B13440.98;42656 B13440.99;42820 B13440.100;4319\
    2 B13440.101;43313 B13440.102;43435 B13440.103;43488 B13440.104"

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
noncomputable def row10 : WeightedRow := ⟨mkRat (-818273) 67108864, degreeTerms% "11601 1;11605 \
    -1;19843 -1;20778 -1;21339 -1;21496 -1;29565 -2;30263 -2;34278 -2;34630 -2;37747 -1;37830 -1;4\
    0753 -1;40861 -1;35391 -1;35604 -1;36331 -1;36626 -1;41719 -2;41862 -2;42656 -2;42820 -2;4319\
    2 -1;43313 -1;43435 -1;43488 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11601 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1029) 524288, degreeTerms% "11601 1;11604 -1;2\
    0866 -1;21339 -2;21496 -1;33869 -2;34278 -4;34630 -2;40579 -1;40753 -2;40861 -1;35741 -1;3633\
    1 -2;36626 -1;42380 -2;42656 -4;42820 -2;43386 -1;43435 -2;43488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11604 B13440.72;20866 B13440.121;21339 B13440.75;21339 B13440.106;21496 B13440.76;33869 B13440\
    .122;34278 B13440.79;34278 B13440.108;34630 B13440.80;33869 B13440.123;34278 B13440.83;34278 B\
    13440.110;34630 B13440.84;40579 B13440.124;40753 B13440.87;40753 B13440.112;40861 B13440.88;35\
    741 B13440.125;36331 B13440.91;36331 B13440.114;36626 B13440.92;42380 B13440.126;42656 B13440.\
    95;42656 B13440.116;42820 B13440.96;42380 B13440.127;42656 B13440.99;42656 B13440.118;42820 B1\
    3440.100;43386 B13440.128;43435 B13440.103;43435 B13440.120;43488 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11601 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-36599) 67108864, degreeTerms% "11601 1;11603 -\
    1;28953 -1;29565 -2;30263 -1;33869 -1;34278 -2;34630 -1;37504 -1;37747 -2;37830 -1;40579 -1;40\
    753 -2;40861 -1;40370 -1;41719 -2;41862 -1;42380 -1;42656 -2;42820 -1;43070 -1;43192 -2;43313 \
    -1;43386 -1;43435 -2;43488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11603 B13440.129;28953 B13440.130;29565 B13440.77;29565 B13440.107;30263 B13440.78;33869 B1344\
    0.122;34278 B13440.79;34278 B13440.108;34630 B13440.80;37504 B13440.149;37747 B13440.85;37747 \
    B13440.111;37830 B13440.86;40579 B13440.124;40753 B13440.87;40753 B13440.112;40861 B13440.88;4\
    0370 B13440.132;41719 B13440.93;41719 B13440.115;41862 B13440.94;42380 B13440.126;42656 B13440\
    .95;42656 B13440.116;42820 B13440.96;43070 B13440.150;43192 B13440.101;43192 B13440.119;43313 \
    B13440.102;43386 B13440.128;43435 B13440.103;43435 B13440.120;43488 B13440.104"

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
noncomputable def row13 : WeightedRow := ⟨mkRat (-36599) 67108864, degreeTerms% "11601 1;11603 -\
    1;28953 -1;29565 -2;30263 -1;33869 -1;34278 -2;34630 -1;37504 -1;37747 -2;37830 -1;40579 -1;40\
    753 -2;40861 -1;40370 -1;41719 -2;41862 -1;42380 -1;42656 -2;42820 -1;43070 -1;43192 -2;43313 \
    -1;43386 -1;43435 -2;43488 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11601 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-227457) 67108864, degreeTerms% "11601 1;11602 \
    -1;35160 -1;35391 -2;35604 -1;35741 -1;36331 -2;36626 -1;40370 -2;41719 -4;41862 -2;42380 -2;4\
    2656 -4;42820 -2;43070 -1;43192 -2;43313 -1;43386 -1;43435 -2;43488 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11602 B13440.72;35160 B13440.134;35391 B13440.89;35391 B13440.113;35604 B13440.90;35741 B13440\
    .125;36331 B13440.91;36331 B13440.114;36626 B13440.92;40370 B13440.132;41719 B13440.93;41719 B\
    13440.115;41862 B13440.94;42380 B13440.126;42656 B13440.95;42656 B13440.116;42820 B13440.96;40\
    370 B13440.135;41719 B13440.97;41719 B13440.117;41862 B13440.98;42380 B13440.127;42656 B13440.\
    99;42656 B13440.118;42820 B13440.100;43070 B13440.150;43192 B13440.101;43192 B13440.119;43313 \
    B13440.102;43386 B13440.128;43435 B13440.103;43435 B13440.120;43488 B13440.104"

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
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11606 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-589105) 33554432, degreeTerms% "11606 1;11610 \
    -1;19844 -1;20779 -1;21351 -1;21497 -1;29569 -2;30266 -2;34286 -2;34635 -2;37751 -1;37832 -1;4\
    0758 -1;40864 -1;35394 -1;35607 -1;36343 -1;36629 -1;41728 -2;41867 -2;42665 -2;42825 -2;4319\
    3 -1;43314 -1;43436 -1;43489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11610 B13440.172;19844 B13440.173;20779 B13440.174;21351 B13440.175;21497 B13440.176;29569 B13\
    440.177;30266 B13440.178;34286 B13440.179;34635 B13440.180;29569 B13440.181;30266 B13440.182;3\
    4286 B13440.183;34635 B13440.184;37751 B13440.185;37832 B13440.186;40758 B13440.187;40864 B134\
    40.188;35394 B13440.189;35607 B13440.190;36343 B13440.191;36629 B13440.192;41728 B13440.193;41\
    867 B13440.194;42665 B13440.195;42825 B13440.196;41728 B13440.197;41867 B13440.198;42665 B1344\
    0.199;42825 B13440.200;43193 B13440.201;43314 B13440.202;43436 B13440.203;43489 B13440.204"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13584


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11606 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-589105) 33554432, degreeTerms% "11606 1;11610 -\
    1;19844 -1;20779 -1;21351 -1;21497 -1;29569 -2;30266 -2;34286 -2;34635 -2;37751 -1;37832 -1;40\
    758 -1;40864 -1;35394 -1;35607 -1;36343 -1;36629 -1;41728 -2;41867 -2;42665 -2;42825 -2;43193 \
    -1;43314 -1;43436 -1;43489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11610 B13440.172;19844 B13440.173;20779 B13440.174;21351 B13440.175;21497 B13440.176;29569 B13\
    440.177;30266 B13440.178;34286 B13440.179;34635 B13440.180;29569 B13440.181;30266 B13440.182;3\
    4286 B13440.183;34635 B13440.184;37751 B13440.185;37832 B13440.186;40758 B13440.187;40864 B134\
    40.188;35394 B13440.189;35607 B13440.190;36343 B13440.191;36629 B13440.192;41728 B13440.193;41\
    867 B13440.194;42665 B13440.195;42825 B13440.196;41728 B13440.197;41867 B13440.198;42665 B1344\
    0.199;42825 B13440.200;43193 B13440.201;43314 B13440.202;43436 B13440.203;43489 B13440.204"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11606 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-841421) 33554432, degreeTerms% "11606 1;11609 -\
    1;21015 -1;21351 -2;21497 -1;33877 -2;34286 -4;34635 -2;40584 -1;40758 -2;40864 -1;35983 -1;36\
    343 -2;36629 -1;42389 -2;42665 -4;42825 -2;43387 -1;43436 -2;43489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11609 B13440.205;21015 B13440.206;21351 B13440.175;21351 B13440.207;21497 B13440.176;33877 B13\
    440.208;34286 B13440.179;34286 B13440.209;34635 B13440.180;33877 B13440.210;34286 B13440.183;3\
    4286 B13440.211;34635 B13440.184;40584 B13440.212;40758 B13440.187;40758 B13440.213;40864 B134\
    40.188;35983 B13440.214;36343 B13440.191;36343 B13440.215;36629 B13440.192;42389 B13440.216;42\
    665 B13440.195;42665 B13440.217;42825 B13440.196;42389 B13440.218;42665 B13440.199;42665 B1344\
    0.219;42825 B13440.200;43387 B13440.220;43436 B13440.203;43436 B13440.221;43489 B13440.204"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11606 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1181953) 67108864, degreeTerms% "11606 1;11608 \
    -1;28957 -1;29569 -2;30266 -1;33877 -1;34286 -2;34635 -1;37511 -1;37751 -2;37832 -1;40584 -1;4\
    0758 -2;40864 -1;41491 -1;41728 -2;41867 -1;42389 -1;42665 -2;42825 -1;43087 -1;43193 -2;4331\
    4 -1;43387 -1;43436 -2;43489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11608 B13440.222;28957 B13440.223;29569 B13440.177;29569 B13440.224;30266 B13440.178;33877 B13\
    440.208;34286 B13440.179;34286 B13440.209;34635 B13440.180;37511 B13440.225;37751 B13440.185;3\
    7751 B13440.226;37832 B13440.186;40584 B13440.212;40758 B13440.187;40758 B13440.213;40864 B134\
    40.188;41491 B13440.227;41728 B13440.193;41728 B13440.228;41867 B13440.194;42389 B13440.216;42\
    665 B13440.195;42665 B13440.217;42825 B13440.196;43087 B13440.229;43193 B13440.201;43193 B1344\
    0.230;43314 B13440.202;43387 B13440.220;43436 B13440.203;43436 B13440.221;43489 B13440.204"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1181953) 67108864, degreeTerms% "11606 1;11608 \
    -1;28957 -1;29569 -2;30266 -1;33877 -1;34286 -2;34635 -1;37511 -1;37751 -2;37832 -1;40584 -1;4\
    0758 -2;40864 -1;41491 -1;41728 -2;41867 -1;42389 -1;42665 -2;42825 -1;43087 -1;43193 -2;4331\
    4 -1;43387 -1;43436 -2;43489 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11606 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-149991) 8388608, degreeTerms% "11606 1;1160\
    7 -1;35163 -1;35394 -2;35607 -1;35983 -1;36343 -2;36629 -1;41491 -2;41728 -4;41867 -2;4238\
    9 -2;42665 -4;42825 -2;43087 -1;43193 -2;43314 -1;43387 -1;43436 -2;43489 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11607 B13440.205;35163 B13440.231;35394 B13440.189;35394 B13440.232;35607 B13440.190;35983 B13\
    440.214;36343 B13440.191;36343 B13440.215;36629 B13440.192;41491 B13440.227;41728 B13440.193;4\
    1728 B13440.228;41867 B13440.194;42389 B13440.216;42665 B13440.195;42665 B13440.217;42825 B134\
    40.196;41491 B13440.233;41728 B13440.197;41728 B13440.234;41867 B13440.198;42389 B13440.218;42\
    665 B13440.199;42665 B13440.219;42825 B13440.200;43087 B13440.229;43193 B13440.201;43193 B1344\
    0.230;43314 B13440.202;43387 B13440.220;43436 B13440.203;43436 B13440.221;43489 B13440.204"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11611 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-428229) 16777216, degreeTerms% "11611 1;11616 -\
    1;19845 -1;20780 -1;21352 -1;21498 -1;29571 -2;30267 -2;34287 -2;34636 -2;37753 -1;37833 -1;40\
    759 -1;40865 -1;35395 -1;35608 -1;36344 -1;36630 -1;41729 -2;41868 -2;42666 -2;42826 -2;43195 \
    -1;43316 -1;43438 -1;43491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11616 B13440.205;19845 B13440.173;20780 B13440.174;21352 B13440.175;21498 B13440.176;29571 B13\
    440.177;30267 B13440.178;34287 B13440.179;34636 B13440.180;29571 B13440.181;30267 B13440.182;3\
    4287 B13440.183;34636 B13440.184;37753 B13440.185;37833 B13440.235;40759 B13440.187;40865 B134\
    40.188;35395 B13440.189;35608 B13440.190;36344 B13440.191;36630 B13440.192;41729 B13440.193;41\
    868 B13440.194;42666 B13440.195;42826 B13440.196;41729 B13440.197;41868 B13440.198;42666 B1344\
    0.199;42826 B13440.200;43195 B13440.201;43316 B13440.202;43438 B13440.203;43491 B13440.204"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11611 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1469809) 67108864, degreeTerms% "11611 1;11615 \
    -1;19849 -1;20780 -1;21356 -1;21498 -1;29576 -2;30267 -2;34292 -2;34636 -2;37757 -1;37833 -1;4\
    0763 -1;40865 -1;35399 -1;35608 -1;36348 -1;36630 -1;41734 -2;41868 -2;42671 -2;42826 -2;4319\
    8 -1;43316 -1;43441 -1;43491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11615 B13440.205;19849 B13440.236;20780 B13440.174;21356 B13440.207;21498 B13440.176;29576 B13\
    440.224;30267 B13440.178;34292 B13440.209;34636 B13440.180;29576 B13440.237;30267 B13440.182;3\
    4292 B13440.211;34636 B13440.184;37757 B13440.226;37833 B13440.235;40763 B13440.213;40865 B134\
    40.188;35399 B13440.232;35608 B13440.190;36348 B13440.215;36630 B13440.192;41734 B13440.228;41\
    868 B13440.194;42671 B13440.217;42826 B13440.196;41734 B13440.234;41868 B13440.198;42671 B1344\
    0.219;42826 B13440.200;43198 B13440.230;43316 B13440.202;43441 B13440.221;43491 B13440.204"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11611 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1844873) 67108864, degreeTerms% "11611 1;11614 \
    -1;20999 -1;21352 -1;21356 -1;21498 -1;33878 -2;34287 -2;34292 -2;34636 -2;40585 -1;40759 -1;4\
    0763 -1;40865 -1;35964 -1;36344 -1;36348 -1;36630 -1;42390 -2;42666 -2;42671 -2;42826 -2;4338\
    8 -1;43438 -1;43441 -1;43491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11614 B13440.205;20999 B13440.206;21352 B13440.175;21356 B13440.207;21498 B13440.176;33878 B13\
    440.208;34287 B13440.179;34292 B13440.209;34636 B13440.180;33878 B13440.210;34287 B13440.183;3\
    4292 B13440.211;34636 B13440.184;40585 B13440.212;40759 B13440.187;40763 B13440.213;40865 B134\
    40.188;35964 B13440.214;36344 B13440.191;36348 B13440.215;36630 B13440.192;42390 B13440.216;42\
    666 B13440.195;42671 B13440.217;42826 B13440.196;42390 B13440.218;42666 B13440.199;42671 B1344\
    0.219;42826 B13440.200;43388 B13440.220;43438 B13440.203;43441 B13440.221;43491 B13440.204"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11611 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1565459) 67108864, degreeTerms% "11611 1;11\
    613 -1;28959 -1;29571 -1;29576 -1;30267 -1;33878 -1;34287 -1;34292 -1;34636 -1;37513 -1;37\
    753 -1;37757 -1;37833 -1;40585 -1;40759 -1;40763 -1;40865 -1;41492 -1;41729 -1;41734 -1;41\
    868 -1;42390 -1;42666 -1;42671 -1;42826 -1;43088 -1;43195 -1;43198 -1;43316 -1;43388 -1;43\
    438 -1;43441 -1;43491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11613 B13440.222;28959 B13440.223;29571 B13440.177;29576 B13440.224;30267 B13440.178;33878 B13\
    440.208;34287 B13440.179;34292 B13440.209;34636 B13440.180;37513 B13440.225;37753 B13440.185;3\
    7757 B13440.226;37833 B13440.235;40585 B13440.212;40759 B13440.187;40763 B13440.213;40865 B134\
    40.188;41492 B13440.227;41729 B13440.193;41734 B13440.228;41868 B13440.194;42390 B13440.216;42\
    666 B13440.195;42671 B13440.217;42826 B13440.196;43088 B13440.229;43195 B13440.201;43198 B1344\
    0.230;43316 B13440.202;43388 B13440.220;43438 B13440.203;43441 B13440.221;43491 B13440.204"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1565459) 67108864, degreeTerms% "11611 1;11\
    613 -1;28959 -1;29571 -1;29576 -1;30267 -1;33878 -1;34287 -1;34292 -1;34636 -1;37513 -1;37\
    753 -1;37757 -1;37833 -1;40585 -1;40759 -1;40763 -1;40865 -1;41492 -1;41729 -1;41734 -1;41\
    868 -1;42390 -1;42666 -1;42671 -1;42826 -1;43088 -1;43195 -1;43198 -1;43316 -1;43388 -1;43\
    438 -1;43441 -1;43491 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11611 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-425805) 16777216, degreeTerms% "11611 1;11612 \
    -1;35164 -1;35395 -1;35399 -1;35608 -1;35964 -1;36344 -1;36348 -1;36630 -1;41492 -2;41729 -2;4\
    1734 -2;41868 -2;42390 -2;42666 -2;42671 -2;42826 -2;43088 -1;43195 -1;43198 -1;43316 -1;4338\
    8 -1;43438 -1;43441 -1;43491 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11612 B13440.205;35164 B13440.231;35395 B13440.189;35399 B13440.232;35608 B13440.190;35964 B13\
    440.214;36344 B13440.191;36348 B13440.215;36630 B13440.192;41492 B13440.227;41729 B13440.193;4\
    1734 B13440.228;41868 B13440.194;42390 B13440.216;42666 B13440.195;42671 B13440.217;42826 B134\
    40.196;41492 B13440.233;41729 B13440.197;41734 B13440.234;41868 B13440.198;42390 B13440.218;42\
    666 B13440.199;42671 B13440.219;42826 B13440.200;43088 B13440.229;43195 B13440.201;43198 B1344\
    0.230;43316 B13440.202;43388 B13440.220;43438 B13440.203;43441 B13440.221;43491 B13440.204"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11617 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-578507) 67108864, degreeTerms% "11617 1;11\
    623 -1;19846 -1;20781 -1;21353 -1;21499 -1;29570 -1;30267 -1;34288 -1;34637 -1;29572 -1;30\
    268 -1;34290 -1;34638 -1;37752 -1;37833 -1;40761 -1;40866 -1;35398 -1;35610 -1;36347 -1;36\
    633 -1;41731 -1;41869 -1;42668 -1;42827 -1;41733 -1;41870 -1;42670 -1;42828 -1;43196 -1;43\
    317 -1;43439 -1;43492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11623 B13440.205;19846 B13440.173;20781 B13440.174;21353 B13440.175;21499 B13440.176;29570 B13\
    440.177;30267 B13440.238;34288 B13440.179;34637 B13440.180;29572 B13440.181;30268 B13440.239;3\
    4290 B13440.183;34638 B13440.184;37752 B13440.185;37833 B13440.186;40761 B13440.187;40866 B134\
    40.188;35398 B13440.189;35610 B13440.190;36347 B13440.191;36633 B13440.192;41731 B13440.193;41\
    869 B13440.194;42668 B13440.195;42827 B13440.196;41733 B13440.197;41870 B13440.240;42670 B1344\
    0.199;42828 B13440.241;43196 B13440.201;43317 B13440.202;43439 B13440.203;43492 B13440.204"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11617 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-438273) 67108864, degreeTerms% "11617 1;11\
    622 -1;19850 -1;20781 -1;21357 -1;21499 -1;29575 -1;30267 -1;34293 -1;34637 -1;29577 -1;30\
    268 -1;34294 -1;34638 -1;37756 -1;37833 -1;40764 -1;40866 -1;35401 -1;35610 -1;36350 -1;36\
    633 -1;41735 -1;41869 -1;42672 -1;42827 -1;41737 -1;41870 -1;42674 -1;42828 -1;43199 -1;43\
    317 -1;43442 -1;43492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11622 B13440.205;19850 B13440.236;20781 B13440.174;21357 B13440.207;21499 B13440.176;29575 B13\
    440.224;30267 B13440.238;34293 B13440.209;34637 B13440.180;29577 B13440.237;30268 B13440.239;3\
    4294 B13440.211;34638 B13440.184;37756 B13440.226;37833 B13440.186;40764 B13440.213;40866 B134\
    40.188;35401 B13440.232;35610 B13440.190;36350 B13440.215;36633 B13440.192;41735 B13440.228;41\
    869 B13440.194;42672 B13440.217;42827 B13440.196;41737 B13440.234;41870 B13440.240;42674 B1344\
    0.219;42828 B13440.241;43199 B13440.230;43317 B13440.202;43442 B13440.221;43492 B13440.204"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11617 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-860995) 67108864, degreeTerms% "11617 1;11\
    621 -1;21016 -1;21353 -1;21357 -1;21499 -1;33879 -1;34288 -1;34293 -1;34637 -1;33880 -1;34\
    290 -1;34294 -1;34638 -1;40586 -1;40761 -1;40764 -1;40866 -1;35985 -1;36347 -1;36350 -1;36\
    633 -1;42391 -1;42668 -1;42672 -1;42827 -1;42393 -1;42670 -1;42674 -1;42828 -1;43389 -1;43\
    439 -1;43442 -1;43492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11621 B13440.205;21016 B13440.206;21353 B13440.175;21357 B13440.207;21499 B13440.176;33879 B13\
    440.208;34288 B13440.179;34293 B13440.209;34637 B13440.180;33880 B13440.210;34290 B13440.183;3\
    4294 B13440.211;34638 B13440.184;40586 B13440.212;40761 B13440.187;40764 B13440.213;40866 B134\
    40.188;35985 B13440.214;36347 B13440.191;36350 B13440.215;36633 B13440.192;42391 B13440.216;42\
    668 B13440.195;42672 B13440.217;42827 B13440.196;42393 B13440.218;42670 B13440.199;42674 B1344\
    0.219;42828 B13440.241;43389 B13440.220;43439 B13440.203;43442 B13440.221;43492 B13440.204"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11617 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-743933) 67108864, degreeTerms% "11617 1;11\
    620 -1;28958 -1;29570 -1;29575 -1;30267 -1;33879 -1;34288 -1;34293 -1;34637 -1;37512 -1;37\
    752 -1;37756 -1;37833 -1;40586 -1;40761 -1;40764 -1;40866 -1;41493 -1;41731 -1;41735 -1;41\
    869 -1;42391 -1;42668 -1;42672 -1;42827 -1;43089 -1;43196 -1;43199 -1;43317 -1;43389 -1;43\
    439 -1;43442 -1;43492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11620 B13440.205;28958 B13440.223;29570 B13440.177;29575 B13440.224;30267 B13440.238;33879 B13\
    440.208;34288 B13440.179;34293 B13440.209;34637 B13440.180;37512 B13440.225;37752 B13440.185;3\
    7756 B13440.226;37833 B13440.186;40586 B13440.212;40761 B13440.187;40764 B13440.213;40866 B134\
    40.188;41493 B13440.227;41731 B13440.193;41735 B13440.228;41869 B13440.194;42391 B13440.216;42\
    668 B13440.195;42672 B13440.217;42827 B13440.196;43089 B13440.229;43196 B13440.201;43199 B1344\
    0.230;43317 B13440.202;43389 B13440.220;43439 B13440.203;43442 B13440.221;43492 B13440.204"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11617 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-416983) 33554432, degreeTerms% "11617 1;11\
    619 -1;28960 -1;29572 -1;29577 -1;30268 -1;33880 -1;34290 -1;34294 -1;34638 -1;37512 -1;37\
    752 -1;37756 -1;37833 -1;40586 -1;40761 -1;40764 -1;40866 -1;41495 -1;41733 -1;41737 -1;41\
    870 -1;42393 -1;42670 -1;42674 -1;42828 -1;43089 -1;43196 -1;43199 -1;43317 -1;43389 -1;43\
    439 -1;43442 -1;43492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11619 B13440.205;28960 B13440.242;29572 B13440.181;29577 B13440.237;30268 B13440.239;33880 B13\
    440.210;34290 B13440.183;34294 B13440.211;34638 B13440.184;37512 B13440.225;37752 B13440.185;3\
    7756 B13440.226;37833 B13440.186;40586 B13440.212;40761 B13440.187;40764 B13440.213;40866 B134\
    40.188;41495 B13440.233;41733 B13440.197;41737 B13440.234;41870 B13440.240;42393 B13440.218;42\
    670 B13440.199;42674 B13440.219;42828 B13440.241;43089 B13440.229;43196 B13440.201;43199 B1344\
    0.230;43317 B13440.202;43389 B13440.220;43439 B13440.203;43442 B13440.221;43492 B13440.204"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13600


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11617 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-826277) 67108864, degreeTerms% "11617 1;11618 -\
    1;35166 -1;35398 -1;35401 -1;35610 -1;35985 -1;36347 -1;36350 -1;36633 -1;41493 -1;41731 -1;41\
    735 -1;41869 -1;42391 -1;42668 -1;42672 -1;42827 -1;41495 -1;41733 -1;41737 -1;41870 -1;42393 \
    -1;42670 -1;42674 -1;42828 -1;43089 -1;43196 -1;43199 -1;43317 -1;43389 -1;43439 -1;43442 -1;4\
    3492 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11618 B13440.205;35166 B13440.231;35398 B13440.189;35401 B13440.232;35610 B13440.190;35985 B13\
    440.214;36347 B13440.191;36350 B13440.215;36633 B13440.192;41493 B13440.227;41731 B13440.193;4\
    1735 B13440.228;41869 B13440.194;42391 B13440.216;42668 B13440.195;42672 B13440.217;42827 B134\
    40.196;41495 B13440.233;41733 B13440.197;41737 B13440.234;41870 B13440.240;42393 B13440.218;42\
    670 B13440.199;42674 B13440.219;42828 B13440.241;43089 B13440.229;43196 B13440.201;43199 B1344\
    0.230;43317 B13440.202;43389 B13440.220;43439 B13440.203;43442 B13440.221;43492 B13440.204"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11624 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-530735) 67108864, degreeTerms% "11624 1;11629 -\
    1;19847 -1;20782 -1;21355 -1;21500 -1;29574 -2;30269 -2;34291 -2;34639 -2;37755 -1;37834 -1;40\
    762 -1;40867 -1;35396 -1;35609 -1;36346 -1;36632 -1;41732 -2;41870 -2;42669 -2;42828 -2;43197 \
    -1;43318 -1;43440 -1;43493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11629 B13440.205;19847 B13440.173;20782 B13440.174;21355 B13440.175;21500 B13440.176;29574 B13\
    440.177;30269 B13440.178;34291 B13440.179;34639 B13440.180;29574 B13440.181;30269 B13440.182;3\
    4291 B13440.183;34639 B13440.184;37755 B13440.185;37834 B13440.186;40762 B13440.187;40867 B134\
    40.188;35396 B13440.189;35609 B13440.190;36346 B13440.191;36632 B13440.192;41732 B13440.193;41\
    870 B13440.194;42669 B13440.195;42828 B13440.196;41732 B13440.197;41870 B13440.198;42669 B1344\
    0.199;42828 B13440.200;43197 B13440.201;43318 B13440.202;43440 B13440.203;43493 B13440.204"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11624 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-620565) 67108864, degreeTerms% "11624 1;11628 -\
    1;19851 -1;20782 -1;21358 -1;21500 -1;29578 -2;30269 -2;34295 -2;34639 -2;37758 -1;37834 -1;40\
    765 -1;40867 -1;35400 -1;35609 -1;36349 -1;36632 -1;41736 -2;41870 -2;42673 -2;42828 -2;43200 \
    -1;43318 -1;43443 -1;43493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11628 B13440.205;19851 B13440.236;20782 B13440.174;21358 B13440.207;21500 B13440.176;29578 B13\
    440.224;30269 B13440.178;34295 B13440.209;34639 B13440.180;29578 B13440.237;30269 B13440.182;3\
    4295 B13440.211;34639 B13440.184;37758 B13440.226;37834 B13440.186;40765 B13440.213;40867 B134\
    40.188;35400 B13440.232;35609 B13440.190;36349 B13440.215;36632 B13440.192;41736 B13440.228;41\
    870 B13440.194;42673 B13440.217;42828 B13440.196;41736 B13440.234;41870 B13440.198;42673 B1344\
    0.219;42828 B13440.200;43200 B13440.230;43318 B13440.202;43443 B13440.221;43493 B13440.204"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11624 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-851043) 67108864, degreeTerms% "11624 1;11627 -\
    1;21017 -1;21355 -1;21358 -1;21500 -1;33881 -2;34291 -2;34295 -2;34639 -2;40587 -1;40762 -1;40\
    765 -1;40867 -1;35984 -1;36346 -1;36349 -1;36632 -1;42392 -2;42669 -2;42673 -2;42828 -2;43390 \
    -1;43440 -1;43443 -1;43493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11627 B13440.205;21017 B13440.206;21355 B13440.175;21358 B13440.207;21500 B13440.176;33881 B13\
    440.208;34291 B13440.179;34295 B13440.209;34639 B13440.180;33881 B13440.210;34291 B13440.183;3\
    4295 B13440.211;34639 B13440.184;40587 B13440.212;40762 B13440.187;40765 B13440.213;40867 B134\
    40.188;35984 B13440.214;36346 B13440.191;36349 B13440.215;36632 B13440.192;42392 B13440.216;42\
    669 B13440.195;42673 B13440.217;42828 B13440.196;42392 B13440.218;42669 B13440.199;42673 B1344\
    0.219;42828 B13440.200;43390 B13440.220;43440 B13440.203;43443 B13440.221;43493 B13440.204"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11624 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-72039) 16777216, degreeTerms% "11624 1;1162\
    6 -1;28961 -1;29574 -1;29578 -1;30269 -1;33881 -1;34291 -1;34295 -1;34639 -1;37514 -1;3775\
    5 -1;37758 -1;37834 -1;40587 -1;40762 -1;40765 -1;40867 -1;41494 -1;41732 -1;41736 -1;4187\
    0 -1;42392 -1;42669 -1;42673 -1;42828 -1;43090 -1;43197 -1;43200 -1;43318 -1;43390 -1;4344\
    0 -1;43443 -1;43493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11626 B13440.222;28961 B13440.223;29574 B13440.177;29578 B13440.224;30269 B13440.178;33881 B13\
    440.208;34291 B13440.179;34295 B13440.209;34639 B13440.180;37514 B13440.225;37755 B13440.185;3\
    7758 B13440.226;37834 B13440.186;40587 B13440.212;40762 B13440.187;40765 B13440.213;40867 B134\
    40.188;41494 B13440.227;41732 B13440.193;41736 B13440.228;41870 B13440.194;42392 B13440.216;42\
    669 B13440.195;42673 B13440.217;42828 B13440.196;43090 B13440.229;43197 B13440.201;43200 B1344\
    0.230;43318 B13440.202;43390 B13440.220;43440 B13440.203;43443 B13440.221;43493 B13440.204"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-72039) 16777216, degreeTerms% "11624 1;1162\
    6 -1;28961 -1;29574 -1;29578 -1;30269 -1;33881 -1;34291 -1;34295 -1;34639 -1;37514 -1;3775\
    5 -1;37758 -1;37834 -1;40587 -1;40762 -1;40765 -1;40867 -1;41494 -1;41732 -1;41736 -1;4187\
    0 -1;42392 -1;42669 -1;42673 -1;42828 -1;43090 -1;43197 -1;43200 -1;43318 -1;43390 -1;4344\
    0 -1;43443 -1;43493 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11624 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-629633) 67108864, degreeTerms% "11624 1;11625 -\
    1;35165 -1;35396 -1;35400 -1;35609 -1;35984 -1;36346 -1;36349 -1;36632 -1;41494 -2;41732 -2;41\
    736 -2;41870 -2;42392 -2;42669 -2;42673 -2;42828 -2;43090 -1;43197 -1;43200 -1;43318 -1;43390 \
    -1;43440 -1;43443 -1;43493 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11625 B13440.205;35165 B13440.231;35396 B13440.189;35400 B13440.232;35609 B13440.190;35984 B13\
    440.214;36346 B13440.191;36349 B13440.215;36632 B13440.192;41494 B13440.227;41732 B13440.193;4\
    1736 B13440.228;41870 B13440.194;42392 B13440.216;42669 B13440.195;42673 B13440.217;42828 B134\
    40.196;41494 B13440.233;41732 B13440.197;41736 B13440.234;41870 B13440.198;42392 B13440.218;42\
    669 B13440.199;42673 B13440.219;42828 B13440.200;43090 B13440.229;43197 B13440.201;43200 B1344\
    0.230;43318 B13440.202;43390 B13440.220;43440 B13440.203;43443 B13440.221;43493 B13440.204"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11630 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-159457) 16777216, degreeTerms% "11630 1;11635 -\
    1;19852 -1;20783 -1;21359 -1;21501 -1;29579 -1;30270 -1;34296 -1;34640 -1;29581 -1;30271 -1;34\
    298 -1;34641 -1;37759 -1;37835 -1;40767 -1;40869 -1;35402 -1;35611 -1;36352 -1;36635 -1;41738 \
    -1;41871 -1;42676 -1;42830 -1;41739 -1;41872 -1;42677 -1;42831 -1;43203 -1;43321 -1;43447 -1;4\
    3497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11635 B13440.172;19852 B13440.173;20783 B13440.174;21359 B13440.175;21501 B13440.176;29579 B13\
    440.177;30270 B13440.178;34296 B13440.179;34640 B13440.180;29581 B13440.181;30271 B13440.182;3\
    4298 B13440.183;34641 B13440.184;37759 B13440.185;37835 B13440.186;40767 B13440.187;40869 B134\
    40.188;35402 B13440.189;35611 B13440.190;36352 B13440.191;36635 B13440.192;41738 B13440.193;41\
    871 B13440.194;42676 B13440.195;42830 B13440.196;41739 B13440.197;41872 B13440.198;42677 B1344\
    0.199;42831 B13440.200;43203 B13440.201;43321 B13440.202;43447 B13440.203;43497 B13440.204"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-159457) 16777216, degreeTerms% "11630 1;11635 -\
    1;19852 -1;20783 -1;21359 -1;21501 -1;29579 -1;30270 -1;34296 -1;34640 -1;29581 -1;30271 -1;34\
    298 -1;34641 -1;37759 -1;37835 -1;40767 -1;40869 -1;35402 -1;35611 -1;36352 -1;36635 -1;41738 \
    -1;41871 -1;42676 -1;42830 -1;41739 -1;41872 -1;42677 -1;42831 -1;43203 -1;43321 -1;43447 -1;4\
    3497 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11630 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-6947) 2097152, degreeTerms% "11630 1;11634 \
    -1;21007 -1;21359 -2;21501 -1;33882 -1;34296 -2;34640 -1;33884 -1;34298 -2;34641 -1;40589 \
    -1;40767 -2;40869 -1;35978 -1;36352 -2;36635 -1;42395 -1;42676 -2;42830 -1;42396 -1;42677 \
    -2;42831 -1;43394 -1;43447 -2;43497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11634 B13440.205;21007 B13440.206;21359 B13440.175;21359 B13440.207;21501 B13440.176;33882 B13\
    440.208;34296 B13440.179;34296 B13440.209;34640 B13440.180;33884 B13440.210;34298 B13440.183;3\
    4298 B13440.211;34641 B13440.184;40589 B13440.212;40767 B13440.187;40767 B13440.213;40869 B134\
    40.188;35978 B13440.214;36352 B13440.191;36352 B13440.215;36635 B13440.192;42395 B13440.216;42\
    676 B13440.195;42676 B13440.217;42830 B13440.196;42396 B13440.218;42677 B13440.199;42677 B1344\
    0.219;42831 B13440.200;43394 B13440.220;43447 B13440.203;43447 B13440.221;43497 B13440.204"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11630 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-875555) 67108864, degreeTerms% "11630 1;11633 \
    -1;28962 -1;29579 -2;30270 -1;33882 -1;34296 -2;34640 -1;37515 -1;37759 -2;37835 -1;40589 -1;4\
    0767 -2;40869 -1;41496 -1;41738 -2;41871 -1;42395 -1;42676 -2;42830 -1;43093 -1;43203 -2;4332\
    1 -1;43394 -1;43447 -2;43497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11633 B13440.205;28962 B13440.223;29579 B13440.177;29579 B13440.224;30270 B13440.178;33882 B13\
    440.208;34296 B13440.179;34296 B13440.209;34640 B13440.180;37515 B13440.225;37759 B13440.185;3\
    7759 B13440.226;37835 B13440.186;40589 B13440.212;40767 B13440.187;40767 B13440.213;40869 B134\
    40.188;41496 B13440.227;41738 B13440.193;41738 B13440.228;41871 B13440.194;42395 B13440.216;42\
    676 B13440.195;42676 B13440.217;42830 B13440.196;43093 B13440.229;43203 B13440.201;43203 B1344\
    0.230;43321 B13440.202;43394 B13440.220;43447 B13440.203;43447 B13440.221;43497 B13440.204"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11630 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-392617) 67108864, degreeTerms% "11630 1;11632 \
    -1;28964 -1;29581 -2;30271 -1;33884 -1;34298 -2;34641 -1;37515 -1;37759 -2;37835 -1;40589 -1;4\
    0767 -2;40869 -1;41497 -1;41739 -2;41872 -1;42396 -1;42677 -2;42831 -1;43093 -1;43203 -2;4332\
    1 -1;43394 -1;43447 -2;43497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11632 B13440.205;28964 B13440.242;29581 B13440.181;29581 B13440.237;30271 B13440.182;33884 B13\
    440.210;34298 B13440.183;34298 B13440.211;34641 B13440.184;37515 B13440.225;37759 B13440.185;3\
    7759 B13440.226;37835 B13440.186;40589 B13440.212;40767 B13440.187;40767 B13440.213;40869 B134\
    40.188;41497 B13440.233;41739 B13440.197;41739 B13440.234;41872 B13440.198;42396 B13440.218;42\
    677 B13440.199;42677 B13440.219;42831 B13440.200;43093 B13440.229;43203 B13440.201;43203 B1344\
    0.230;43321 B13440.202;43394 B13440.220;43447 B13440.203;43447 B13440.221;43497 B13440.204"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11630 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-366023) 67108864, degreeTerms% "11630 1;11631 \
    -1;35167 -1;35402 -2;35611 -1;35978 -1;36352 -2;36635 -1;41496 -1;41738 -2;41871 -1;42395 -1;4\
    2676 -2;42830 -1;41497 -1;41739 -2;41872 -1;42396 -1;42677 -2;42831 -1;43093 -1;43203 -2;4332\
    1 -1;43394 -1;43447 -2;43497 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11631 B13440.205;35167 B13440.231;35402 B13440.189;35402 B13440.232;35611 B13440.190;35978 B13\
    440.214;36352 B13440.191;36352 B13440.215;36635 B13440.192;41496 B13440.227;41738 B13440.193;4\
    1738 B13440.228;41871 B13440.194;42395 B13440.216;42676 B13440.195;42676 B13440.217;42830 B134\
    40.196;41497 B13440.233;41739 B13440.197;41739 B13440.234;41872 B13440.198;42396 B13440.218;42\
    677 B13440.199;42677 B13440.219;42831 B13440.200;43093 B13440.229;43203 B13440.201;43203 B1344\
    0.230;43321 B13440.202;43394 B13440.220;43447 B13440.203;43447 B13440.221;43497 B13440.204"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11636 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-879597) 33554432, degreeTerms% "11636 1;11641 \
    -1;19853 -1;20784 -1;21351 -1;21502 -1;29594 -2;30272 -2;34300 -2;34643 -2;37774 -1;37836 -1;4\
    0769 -1;40870 -1;35404 -1;35613 -1;36343 -1;36637 -1;41742 -2;41873 -2;42680 -2;42832 -2;4321\
    4 -1;43333 -1;43448 -1;43498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11641 B13440.205;19853 B13440.173;20784 B13440.174;21351 B13440.243;21502 B13440.176;29594 B13\
    440.177;30272 B13440.178;34300 B13440.179;34643 B13440.180;29594 B13440.181;30272 B13440.182;3\
    4300 B13440.183;34643 B13440.184;37774 B13440.185;37836 B13440.235;40769 B13440.187;40870 B134\
    40.188;35404 B13440.189;35613 B13440.190;36343 B13440.244;36637 B13440.192;41742 B13440.193;41\
    873 B13440.194;42680 B13440.195;42832 B13440.196;41742 B13440.197;41873 B13440.198;42680 B1344\
    0.199;42832 B13440.200;43214 B13440.201;43333 B13440.202;43448 B13440.203;43498 B13440.204"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11636 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-966681) 33554432, degreeTerms% "11636 1;11640 \
    -1;19882 -1;20784 -1;21375 -1;21502 -1;29639 -2;30272 -2;34355 -2;34643 -2;37803 -1;37836 -1;4\
    0807 -1;40870 -1;35437 -1;35613 -1;36370 -1;36637 -1;41797 -2;41873 -2;42740 -2;42832 -2;4324\
    2 -1;43333 -1;43469 -1;43498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11640 B13440.205;19882 B13440.236;20784 B13440.174;21375 B13440.207;21502 B13440.176;29639 B13\
    440.224;30272 B13440.178;34355 B13440.209;34643 B13440.180;29639 B13440.237;30272 B13440.182;3\
    4355 B13440.211;34643 B13440.184;37803 B13440.226;37836 B13440.235;40807 B13440.213;40870 B134\
    40.188;35437 B13440.232;35613 B13440.190;36370 B13440.215;36637 B13440.192;41797 B13440.228;41\
    873 B13440.194;42740 B13440.217;42832 B13440.196;41797 B13440.234;41873 B13440.198;42740 B1344\
    0.219;42832 B13440.200;43242 B13440.230;43333 B13440.202;43469 B13440.221;43498 B13440.204"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11636 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1496001) 67108864, degreeTerms% "11636 1;1\
    1639 -1;20995 -1;21351 -1;21375 -1;21502 -1;33886 -2;34300 -2;34355 -2;34643 -2;40591 -1;4\
    0769 -1;40807 -1;40870 -1;35960 -1;36343 -1;36370 -1;36637 -1;42399 -2;42680 -2;42740 -2;4\
    2832 -2;43395 -1;43448 -1;43469 -1;43498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11639 B13440.205;20995 B13440.206;21351 B13440.243;21375 B13440.207;21502 B13440.176;33886 B13\
    440.208;34300 B13440.179;34355 B13440.209;34643 B13440.180;33886 B13440.210;34300 B13440.183;3\
    4355 B13440.211;34643 B13440.184;40591 B13440.212;40769 B13440.187;40807 B13440.213;40870 B134\
    40.188;35960 B13440.214;36343 B13440.244;36370 B13440.215;36637 B13440.192;42399 B13440.216;42\
    680 B13440.195;42740 B13440.217;42832 B13440.196;42399 B13440.218;42680 B13440.199;42740 B1344\
    0.219;42832 B13440.200;43395 B13440.220;43448 B13440.203;43469 B13440.221;43498 B13440.204"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13616


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11636 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1342765) 67108864, degreeTerms% "11636 1;11\
    638 -1;28976 -1;29594 -1;29639 -1;30272 -1;33886 -1;34300 -1;34355 -1;34643 -1;37529 -1;37\
    774 -1;37803 -1;37836 -1;40591 -1;40769 -1;40807 -1;40870 -1;41500 -1;41742 -1;41797 -1;41\
    873 -1;42399 -1;42680 -1;42740 -1;42832 -1;43094 -1;43214 -1;43242 -1;43333 -1;43395 -1;43\
    448 -1;43469 -1;43498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11638 B13440.222;28976 B13440.223;29594 B13440.177;29639 B13440.224;30272 B13440.178;33886 B13\
    440.208;34300 B13440.179;34355 B13440.209;34643 B13440.180;37529 B13440.225;37774 B13440.185;3\
    7803 B13440.226;37836 B13440.235;40591 B13440.212;40769 B13440.187;40807 B13440.213;40870 B134\
    40.188;41500 B13440.227;41742 B13440.193;41797 B13440.228;41873 B13440.194;42399 B13440.216;42\
    680 B13440.195;42740 B13440.217;42832 B13440.196;43094 B13440.229;43214 B13440.201;43242 B1344\
    0.230;43333 B13440.202;43395 B13440.220;43448 B13440.203;43469 B13440.221;43498 B13440.204"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1342765) 67108864, degreeTerms% "11636 1;11\
    638 -1;28976 -1;29594 -1;29639 -1;30272 -1;33886 -1;34300 -1;34355 -1;34643 -1;37529 -1;37\
    774 -1;37803 -1;37836 -1;40591 -1;40769 -1;40807 -1;40870 -1;41500 -1;41742 -1;41797 -1;41\
    873 -1;42399 -1;42680 -1;42740 -1;42832 -1;43094 -1;43214 -1;43242 -1;43333 -1;43395 -1;43\
    448 -1;43469 -1;43498 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11636 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-750873) 33554432, degreeTerms% "11636 1;11637 -\
    1;35169 -1;35404 -1;35437 -1;35613 -1;35960 -1;36343 -1;36370 -1;36637 -1;41500 -2;41742 -2;41\
    797 -2;41873 -2;42399 -2;42680 -2;42740 -2;42832 -2;43094 -1;43214 -1;43242 -1;43333 -1;43395 \
    -1;43448 -1;43469 -1;43498 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11637 B13440.205;35169 B13440.231;35404 B13440.189;35437 B13440.232;35613 B13440.190;35960 B13\
    440.214;36343 B13440.244;36370 B13440.215;36637 B13440.192;41500 B13440.227;41742 B13440.193;4\
    1797 B13440.228;41873 B13440.194;42399 B13440.216;42680 B13440.195;42740 B13440.217;42832 B134\
    40.196;41500 B13440.233;41742 B13440.197;41797 B13440.234;41873 B13440.198;42399 B13440.218;42\
    680 B13440.199;42740 B13440.219;42832 B13440.200;43094 B13440.229;43214 B13440.201;43242 B1344\
    0.230;43333 B13440.202;43395 B13440.220;43448 B13440.203;43469 B13440.221;43498 B13440.204"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11642 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1311255) 67108864, degreeTerms% "11642 1;11\
    648 -1;19854 -1;20785 -1;21353 -1;21503 -1;29583 -1;30273 -1;34301 -1;34644 -1;29595 -1;30\
    275 -1;34303 -1;34645 -1;37763 -1;37838 -1;40771 -1;40872 -1;35407 -1;35615 -1;36347 -1;36\
    640 -1;41744 -1;41875 -1;42682 -1;42834 -1;41746 -1;41877 -1;42684 -1;42836 -1;43215 -1;43\
    334 -1;43449 -1;43499 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11648 B13440.205;19854 B13440.173;20785 B13440.174;21353 B13440.243;21503 B13440.176;29583 B13\
    440.177;30273 B13440.178;34301 B13440.179;34644 B13440.180;29595 B13440.181;30275 B13440.182;3\
    4303 B13440.183;34645 B13440.184;37763 B13440.185;37838 B13440.186;40771 B13440.187;40872 B134\
    40.188;35407 B13440.189;35615 B13440.190;36347 B13440.244;36640 B13440.192;41744 B13440.193;41\
    875 B13440.194;42682 B13440.195;42834 B13440.196;41746 B13440.197;41877 B13440.198;42684 B1344\
    0.199;42836 B13440.200;43215 B13440.201;43334 B13440.202;43449 B13440.203;43499 B13440.204"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11642 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1069249) 67108864, degreeTerms% "11642 1;11\
    647 -1;19883 -1;20785 -1;21376 -1;21503 -1;29633 -1;30273 -1;34356 -1;34644 -1;29640 -1;30\
    275 -1;34357 -1;34645 -1;37797 -1;37838 -1;40808 -1;40872 -1;35439 -1;35615 -1;36372 -1;36\
    640 -1;41798 -1;41875 -1;42741 -1;42834 -1;41800 -1;41877 -1;42743 -1;42836 -1;43243 -1;43\
    334 -1;43470 -1;43499 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11647 B13440.205;19883 B13440.236;20785 B13440.174;21376 B13440.207;21503 B13440.176;29633 B13\
    440.224;30273 B13440.178;34356 B13440.209;34644 B13440.180;29640 B13440.237;30275 B13440.182;3\
    4357 B13440.211;34645 B13440.184;37797 B13440.226;37838 B13440.186;40808 B13440.213;40872 B134\
    40.188;35439 B13440.232;35615 B13440.190;36372 B13440.215;36640 B13440.192;41798 B13440.228;41\
    875 B13440.194;42741 B13440.217;42834 B13440.196;41800 B13440.234;41877 B13440.198;42743 B1344\
    0.219;42836 B13440.200;43243 B13440.230;43334 B13440.202;43470 B13440.221;43499 B13440.204"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11642 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1127181) 67108864, degreeTerms% "11642 1;11\
    646 -1;21000 -1;21353 -1;21376 -1;21503 -1;33887 -1;34301 -1;34356 -1;34644 -1;33888 -1;34\
    303 -1;34357 -1;34645 -1;40592 -1;40771 -1;40808 -1;40872 -1;35966 -1;36347 -1;36372 -1;36\
    640 -1;42400 -1;42682 -1;42741 -1;42834 -1;42402 -1;42684 -1;42743 -1;42836 -1;43396 -1;43\
    449 -1;43470 -1;43499 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11646 B13440.205;21000 B13440.206;21353 B13440.243;21376 B13440.207;21503 B13440.176;33887 B13\
    440.208;34301 B13440.179;34356 B13440.209;34644 B13440.180;33888 B13440.210;34303 B13440.183;3\
    4357 B13440.211;34645 B13440.184;40592 B13440.212;40771 B13440.187;40808 B13440.213;40872 B134\
    40.188;35966 B13440.214;36347 B13440.244;36372 B13440.215;36640 B13440.192;42400 B13440.216;42\
    682 B13440.195;42741 B13440.217;42834 B13440.196;42402 B13440.218;42684 B13440.199;42743 B1344\
    0.219;42836 B13440.200;43396 B13440.220;43449 B13440.203;43470 B13440.221;43499 B13440.204"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11642 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1362609) 67108864, degreeTerms% "11642 1;11\
    645 -1;28966 -1;29583 -1;29633 -1;30273 -1;33887 -1;34301 -1;34356 -1;34644 -1;37519 -1;37\
    763 -1;37797 -1;37838 -1;40592 -1;40771 -1;40808 -1;40872 -1;41501 -1;41744 -1;41798 -1;41\
    875 -1;42400 -1;42682 -1;42741 -1;42834 -1;43095 -1;43215 -1;43243 -1;43334 -1;43396 -1;43\
    449 -1;43470 -1;43499 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11645 B13440.205;28966 B13440.223;29583 B13440.177;29633 B13440.224;30273 B13440.178;33887 B13\
    440.208;34301 B13440.179;34356 B13440.209;34644 B13440.180;37519 B13440.225;37763 B13440.185;3\
    7797 B13440.226;37838 B13440.186;40592 B13440.212;40771 B13440.187;40808 B13440.213;40872 B134\
    40.188;41501 B13440.227;41744 B13440.193;41798 B13440.228;41875 B13440.194;42400 B13440.216;42\
    682 B13440.195;42741 B13440.217;42834 B13440.196;43095 B13440.229;43215 B13440.201;43243 B1344\
    0.230;43334 B13440.202;43396 B13440.220;43449 B13440.203;43470 B13440.221;43499 B13440.204"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11642 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-993245) 67108864, degreeTerms% "11642 1;11644 -\
    1;28977 -1;29595 -1;29640 -1;30275 -1;33888 -1;34303 -1;34357 -1;34645 -1;37519 -1;37763 -1;37\
    797 -1;37838 -1;40592 -1;40771 -1;40808 -1;40872 -1;41503 -1;41746 -1;41800 -1;41877 -1;42402 \
    -1;42684 -1;42743 -1;42836 -1;43095 -1;43215 -1;43243 -1;43334 -1;43396 -1;43449 -1;43470 -1;4\
    3499 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11644 B13440.205;28977 B13440.242;29595 B13440.181;29640 B13440.237;30275 B13440.182;33888 B13\
    440.210;34303 B13440.183;34357 B13440.211;34645 B13440.184;37519 B13440.225;37763 B13440.185;3\
    7797 B13440.226;37838 B13440.186;40592 B13440.212;40771 B13440.187;40808 B13440.213;40872 B134\
    40.188;41503 B13440.233;41746 B13440.197;41800 B13440.234;41877 B13440.198;42402 B13440.218;42\
    684 B13440.199;42743 B13440.219;42836 B13440.200;43095 B13440.229;43215 B13440.201;43243 B1344\
    0.230;43334 B13440.202;43396 B13440.220;43449 B13440.203;43470 B13440.221;43499 B13440.204"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11642 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-826691) 67108864, degreeTerms% "11642 1;11643 -\
    1;35171 -1;35407 -1;35439 -1;35615 -1;35966 -1;36347 -1;36372 -1;36640 -1;41501 -1;41744 -1;41\
    798 -1;41875 -1;42400 -1;42682 -1;42741 -1;42834 -1;41503 -1;41746 -1;41800 -1;41877 -1;42402 \
    -1;42684 -1;42743 -1;42836 -1;43095 -1;43215 -1;43243 -1;43334 -1;43396 -1;43449 -1;43470 -1;4\
    3499 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11643 B13440.205;35171 B13440.231;35407 B13440.189;35439 B13440.232;35615 B13440.190;35966 B13\
    440.214;36347 B13440.244;36372 B13440.215;36640 B13440.192;41501 B13440.227;41744 B13440.193;4\
    1798 B13440.228;41875 B13440.194;42400 B13440.216;42682 B13440.195;42741 B13440.217;42834 B134\
    40.196;41503 B13440.233;41746 B13440.197;41800 B13440.234;41877 B13440.198;42402 B13440.218;42\
    684 B13440.199;42743 B13440.219;42836 B13440.200;43095 B13440.229;43215 B13440.201;43243 B1344\
    0.230;43334 B13440.202;43396 B13440.220;43449 B13440.203;43470 B13440.221;43499 B13440.204"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11649 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1113247) 67108864, degreeTerms% "11649 1;11654 \
    -1;19855 -1;20786 -1;21354 -1;21504 -1;29597 -2;30276 -2;34304 -2;34646 -2;37776 -1;37839 -1;4\
    0772 -1;40873 -1;35405 -1;35614 -1;36345 -1;36639 -1;41745 -2;41876 -2;42683 -2;42835 -2;4321\
    6 -1;43335 -1;43450 -1;43500 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11654 B13440.205;19855 B13440.173;20786 B13440.174;21354 B13440.243;21504 B13440.176;29597 B13\
    440.177;30276 B13440.178;34304 B13440.179;34646 B13440.180;29597 B13440.181;30276 B13440.182;3\
    4304 B13440.183;34646 B13440.184;37776 B13440.185;37839 B13440.235;40772 B13440.187;40873 B134\
    40.188;35405 B13440.189;35614 B13440.190;36345 B13440.244;36639 B13440.192;41745 B13440.193;41\
    876 B13440.194;42683 B13440.195;42835 B13440.196;41745 B13440.197;41876 B13440.198;42683 B1344\
    0.199;42835 B13440.200;43216 B13440.201;43335 B13440.202;43450 B13440.203;43500 B13440.204"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11649 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-591935) 67108864, degreeTerms% "11649 1;11653 \
    -1;19884 -1;20786 -1;21377 -1;21504 -1;29641 -2;30276 -2;34358 -2;34646 -2;37804 -1;37839 -1;4\
    0809 -1;40873 -1;35438 -1;35614 -1;36371 -1;36639 -1;41799 -2;41876 -2;42742 -2;42835 -2;4324\
    4 -1;43335 -1;43471 -1;43500 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11653 B13440.205;19884 B13440.236;20786 B13440.174;21377 B13440.207;21504 B13440.176;29641 B13\
    440.224;30276 B13440.178;34358 B13440.209;34646 B13440.180;29641 B13440.237;30276 B13440.182;3\
    4358 B13440.211;34646 B13440.184;37804 B13440.226;37839 B13440.235;40809 B13440.213;40873 B134\
    40.188;35438 B13440.232;35614 B13440.190;36371 B13440.215;36639 B13440.192;41799 B13440.228;41\
    876 B13440.194;42742 B13440.217;42835 B13440.196;41799 B13440.234;41876 B13440.198;42742 B1344\
    0.219;42835 B13440.200;43244 B13440.230;43335 B13440.202;43471 B13440.221;43500 B13440.204"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11649 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-847229) 67108864, degreeTerms% "11649 1;11652 \
    -1;21001 -1;21354 -1;21377 -1;21504 -1;33889 -2;34304 -2;34358 -2;34646 -2;40593 -1;40772 -1;4\
    0809 -1;40873 -1;35965 -1;36345 -1;36371 -1;36639 -1;42401 -2;42683 -2;42742 -2;42835 -2;4339\
    7 -1;43450 -1;43471 -1;43500 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11652 B13440.205;21001 B13440.206;21354 B13440.243;21377 B13440.207;21504 B13440.176;33889 B13\
    440.208;34304 B13440.179;34358 B13440.209;34646 B13440.180;33889 B13440.210;34304 B13440.183;3\
    4358 B13440.211;34646 B13440.184;40593 B13440.212;40772 B13440.187;40809 B13440.213;40873 B134\
    40.188;35965 B13440.214;36345 B13440.244;36371 B13440.215;36639 B13440.192;42401 B13440.216;42\
    683 B13440.195;42742 B13440.217;42835 B13440.196;42401 B13440.218;42683 B13440.199;42742 B1344\
    0.219;42835 B13440.200;43397 B13440.220;43450 B13440.203;43471 B13440.221;43500 B13440.204"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11649 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-645775) 67108864, degreeTerms% "11649 1;11\
    651 -1;28978 -1;29597 -1;29641 -1;30276 -1;33889 -1;34304 -1;34358 -1;34646 -1;37530 -1;37\
    776 -1;37804 -1;37839 -1;40593 -1;40772 -1;40809 -1;40873 -1;41502 -1;41745 -1;41799 -1;41\
    876 -1;42401 -1;42683 -1;42742 -1;42835 -1;43096 -1;43216 -1;43244 -1;43335 -1;43397 -1;43\
    450 -1;43471 -1;43500 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11651 B13440.222;28978 B13440.223;29597 B13440.177;29641 B13440.224;30276 B13440.178;33889 B13\
    440.208;34304 B13440.179;34358 B13440.209;34646 B13440.180;37530 B13440.225;37776 B13440.185;3\
    7804 B13440.226;37839 B13440.235;40593 B13440.212;40772 B13440.187;40809 B13440.213;40873 B134\
    40.188;41502 B13440.227;41745 B13440.193;41799 B13440.228;41876 B13440.194;42401 B13440.216;42\
    683 B13440.195;42742 B13440.217;42835 B13440.196;43096 B13440.229;43216 B13440.201;43244 B1344\
    0.230;43335 B13440.202;43397 B13440.220;43450 B13440.203;43471 B13440.221;43500 B13440.204"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-645775) 67108864, degreeTerms% "11649 1;11\
    651 -1;28978 -1;29597 -1;29641 -1;30276 -1;33889 -1;34304 -1;34358 -1;34646 -1;37530 -1;37\
    776 -1;37804 -1;37839 -1;40593 -1;40772 -1;40809 -1;40873 -1;41502 -1;41745 -1;41799 -1;41\
    876 -1;42401 -1;42683 -1;42742 -1;42835 -1;43096 -1;43216 -1;43244 -1;43335 -1;43397 -1;43\
    450 -1;43471 -1;43500 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11649 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-266559) 67108864, degreeTerms% "11649 1;11650 \
    -1;35170 -1;35405 -1;35438 -1;35614 -1;35965 -1;36345 -1;36371 -1;36639 -1;41502 -2;41745 -2;4\
    1799 -2;41876 -2;42401 -2;42683 -2;42742 -2;42835 -2;43096 -1;43216 -1;43244 -1;43335 -1;4339\
    7 -1;43450 -1;43471 -1;43500 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11650 B13440.205;35170 B13440.231;35405 B13440.189;35438 B13440.232;35614 B13440.190;35965 B13\
    440.214;36345 B13440.244;36371 B13440.215;36639 B13440.192;41502 B13440.227;41745 B13440.193;4\
    1799 B13440.228;41876 B13440.194;42401 B13440.216;42683 B13440.195;42742 B13440.217;42835 B134\
    40.196;41502 B13440.233;41745 B13440.197;41799 B13440.234;41876 B13440.198;42401 B13440.218;42\
    683 B13440.199;42742 B13440.219;42835 B13440.200;43096 B13440.229;43216 B13440.201;43244 B1344\
    0.230;43335 B13440.202;43397 B13440.220;43450 B13440.203;43471 B13440.221;43500 B13440.204"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11655 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (180889) 67108864, degreeTerms% "11655 1;11659 -\
    1;19857 -1;20787 -1;21356 -1;21505 -1;29599 -2;30277 -2;34305 -2;34647 -2;37778 -1;37840 -1;40\
    773 -1;40874 -1;35408 -1;35616 -1;36348 -1;36641 -1;41747 -2;41878 -2;42685 -2;42837 -2;43217 \
    -1;43336 -1;43451 -1;43501 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11659 B13440.172;19857 B13440.173;20787 B13440.174;21356 B13440.243;21505 B13440.176;29599 B13\
    440.177;30277 B13440.178;34305 B13440.179;34647 B13440.180;29599 B13440.181;30277 B13440.182;3\
    4305 B13440.183;34647 B13440.184;37778 B13440.185;37840 B13440.235;40773 B13440.187;40874 B134\
    40.188;35408 B13440.189;35616 B13440.190;36348 B13440.244;36641 B13440.192;41747 B13440.193;41\
    878 B13440.194;42685 B13440.195;42837 B13440.196;41747 B13440.197;41878 B13440.198;42685 B1344\
    0.199;42837 B13440.200;43217 B13440.201;43336 B13440.202;43451 B13440.203;43501 B13440.204"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13616
end
end

/- ENReplay.Batches.Degree.B0213 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13632


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11655 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (180889) 67108864, degreeTerms% "11655 1;1165\
    9 -1;19857 -1;20787 -1;21356 -1;21505 -1;29599 -2;30277 -2;34305 -2;34647 -2;37778 -1;3784\
    0 -1;40773 -1;40874 -1;35408 -1;35616 -1;36348 -1;36641 -1;41747 -2;41878 -2;42685 -2;4283\
    7 -2;43217 -1;43336 -1;43451 -1;43501 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11659 B13632.0;19857 B13632.1;20787 B13632.2;21356 B13632.3;21505 B13632.4;29599 B13632.5;3027\
    7 B13632.6;34305 B13632.7;34647 B13632.8;29599 B13632.9;30277 B13632.10;34305 B13632.11;34647 \
    B13632.12;37778 B13632.13;37840 B13632.14;40773 B13632.15;40874 B13632.16;35408 B13632.17;3561\
    6 B13632.18;36348 B13632.19;36641 B13632.20;41747 B13632.21;41878 B13632.22;42685 B13632.23;42\
    837 B13632.24;41747 B13632.25;41878 B13632.26;42685 B13632.27;42837 B13632.28;43217 B13632.29;\
    43336 B13632.30;43451 B13632.31;43501 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11655 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-122721) 16777216, degreeTerms% "11655 1;11658 -\
    1;20996 -1;21356 -2;21505 -1;33890 -2;34305 -4;34647 -2;40594 -1;40773 -2;40874 -1;35961 -1;36\
    348 -2;36641 -1;42403 -2;42685 -4;42837 -2;43398 -1;43451 -2;43501 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11658 B13632.33;20996 B13632.34;21356 B13632.3;21356 B13632.35;21505 B13632.4;33890 B13632.36;\
    34305 B13632.7;34305 B13632.37;34647 B13632.8;33890 B13632.38;34305 B13632.11;34305 B13632.39;\
    34647 B13632.12;40594 B13632.40;40773 B13632.15;40773 B13632.41;40874 B13632.16;35961 B13632.4\
    2;36348 B13632.19;36348 B13632.43;36641 B13632.20;42403 B13632.44;42685 B13632.23;42685 B13632\
    .45;42837 B13632.24;42403 B13632.46;42685 B13632.27;42685 B13632.47;42837 B13632.28;43398 B136\
    32.48;43451 B13632.31;43451 B13632.49;43501 B13632.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11655 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2009) 67108864, degreeTerms% "11655 1;1165\
    7 -1;28979 -1;29599 -2;30277 -1;33890 -1;34305 -2;34647 -1;37531 -1;37778 -2;37840 -1;4059\
    4 -1;40773 -2;40874 -1;41504 -1;41747 -2;41878 -1;42403 -1;42685 -2;42837 -1;43097 -1;4321\
    7 -2;43336 -1;43398 -1;43451 -2;43501 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11657 B13632.50;28979 B13632.51;29599 B13632.5;29599 B13632.52;30277 B13632.6;33890 B13632.36;\
    34305 B13632.7;34305 B13632.37;34647 B13632.8;37531 B13632.53;37778 B13632.13;37778 B13632.54;\
    37840 B13632.14;40594 B13632.40;40773 B13632.15;40773 B13632.41;40874 B13632.16;41504 B13632.5\
    5;41747 B13632.21;41747 B13632.56;41878 B13632.22;42403 B13632.44;42685 B13632.23;42685 B13632\
    .45;42837 B13632.24;43097 B13632.57;43217 B13632.29;43217 B13632.58;43336 B13632.30;43398 B136\
    32.48;43451 B13632.31;43451 B13632.49;43501 B13632.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2009) 67108864, degreeTerms% "11655 1;1165\
    7 -1;28979 -1;29599 -2;30277 -1;33890 -1;34305 -2;34647 -1;37531 -1;37778 -2;37840 -1;4059\
    4 -1;40773 -2;40874 -1;41504 -1;41747 -2;41878 -1;42403 -1;42685 -2;42837 -1;43097 -1;4321\
    7 -2;43336 -1;43398 -1;43451 -2;43501 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11655 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-9747) 524288, degreeTerms% "11655 1;11656 -1;35\
    172 -1;35408 -2;35616 -1;35961 -1;36348 -2;36641 -1;41504 -2;41747 -4;41878 -2;42403 -2;42685 \
    -4;42837 -2;43097 -1;43217 -2;43336 -1;43398 -1;43451 -2;43501 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11656 B13632.33;35172 B13632.59;35408 B13632.17;35408 B13632.60;35616 B13632.18;35961 B13632.4\
    2;36348 B13632.19;36348 B13632.43;36641 B13632.20;41504 B13632.55;41747 B13632.21;41747 B13632\
    .56;41878 B13632.22;42403 B13632.44;42685 B13632.23;42685 B13632.45;42837 B13632.24;41504 B136\
    32.61;41747 B13632.25;41747 B13632.62;41878 B13632.26;42403 B13632.46;42685 B13632.27;42685 B1\
    3632.47;42837 B13632.28;43097 B13632.57;43217 B13632.29;43217 B13632.58;43336 B13632.30;43398 \
    B13632.48;43451 B13632.31;43451 B13632.49;43501 B13632.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11660 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-543667) 67108864, degreeTerms% "11660 1;11666 -\
    1;19858 -1;20788 -1;21359 -1;21506 -1;29598 -1;30278 -1;34306 -1;34648 -1;29600 -1;30280 -1;34\
    307 -1;34649 -1;37777 -1;37842 -1;40774 -1;40876 -1;35410 -1;35618 -1;36352 -1;36644 -1;41748 \
    -1;41880 -1;42686 -1;42839 -1;41750 -1;41882 -1;42688 -1;42841 -1;43218 -1;43337 -1;43452 -1;4\
    3502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11666 B13632.33;19858 B13632.1;20788 B13632.2;21359 B13632.3;21506 B13632.4;29598 B13632.5;302\
    78 B13632.6;34306 B13632.7;34648 B13632.8;29600 B13632.9;30280 B13632.10;34307 B13632.11;3464\
    9 B13632.12;37777 B13632.13;37842 B13632.14;40774 B13632.15;40876 B13632.16;35410 B13632.17;35\
    618 B13632.18;36352 B13632.19;36644 B13632.20;41748 B13632.21;41880 B13632.22;42686 B13632.23;\
    42839 B13632.24;41750 B13632.25;41882 B13632.26;42688 B13632.27;42841 B13632.28;43218 B13632.2\
    9;43337 B13632.30;43452 B13632.31;43502 B13632.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11660 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-483621) 67108864, degreeTerms% "11660 1;11665 -\
    1;19865 -1;20788 -1;21364 -1;21506 -1;29588 -1;30278 -1;34317 -1;34648 -1;29609 -1;30280 -1;34\
    338 -1;34649 -1;37768 -1;37842 -1;40791 -1;40876 -1;35430 -1;35618 -1;36365 -1;36644 -1;41770 \
    -1;41880 -1;42710 -1;42839 -1;41789 -1;41882 -1;42731 -1;42841 -1;43226 -1;43337 -1;43458 -1;4\
    3502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11665 B13632.33;19865 B13632.63;20788 B13632.2;21364 B13632.64;21506 B13632.4;29588 B13632.52;\
    30278 B13632.6;34317 B13632.37;34648 B13632.8;29609 B13632.65;30280 B13632.10;34338 B13632.39;\
    34649 B13632.12;37768 B13632.54;37842 B13632.14;40791 B13632.41;40876 B13632.16;35430 B13632.6\
    0;35618 B13632.18;36365 B13632.66;36644 B13632.20;41770 B13632.56;41880 B13632.22;42710 B13632\
    .45;42839 B13632.24;41789 B13632.62;41882 B13632.26;42731 B13632.47;42841 B13632.28;43226 B136\
    32.58;43337 B13632.30;43458 B13632.49;43502 B13632.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11660 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-107097) 16777216, degreeTerms% "11660 1;11664 -\
    1;21002 -1;21359 -1;21364 -1;21506 -1;33891 -1;34306 -1;34317 -1;34648 -1;33892 -1;34307 -1;34\
    338 -1;34649 -1;40595 -1;40774 -1;40791 -1;40876 -1;35968 -1;36352 -1;36365 -1;36644 -1;42404 \
    -1;42686 -1;42710 -1;42839 -1;42406 -1;42688 -1;42731 -1;42841 -1;43399 -1;43452 -1;43458 -1;4\
    3502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11664 B13632.33;21002 B13632.34;21359 B13632.3;21364 B13632.64;21506 B13632.4;33891 B13632.36;\
    34306 B13632.7;34317 B13632.37;34648 B13632.8;33892 B13632.38;34307 B13632.11;34338 B13632.39;\
    34649 B13632.12;40595 B13632.40;40774 B13632.15;40791 B13632.41;40876 B13632.16;35968 B13632.4\
    2;36352 B13632.19;36365 B13632.66;36644 B13632.20;42404 B13632.44;42686 B13632.23;42710 B13632\
    .45;42839 B13632.24;42406 B13632.46;42688 B13632.27;42731 B13632.47;42841 B13632.28;43399 B136\
    32.48;43452 B13632.31;43458 B13632.49;43502 B13632.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11660 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-444155) 67108864, degreeTerms% "11660 1;11663 -\
    1;28970 -1;29598 -1;29588 -1;30278 -1;33891 -1;34306 -1;34317 -1;34648 -1;37523 -1;37777 -1;37\
    768 -1;37842 -1;40595 -1;40774 -1;40791 -1;40876 -1;41505 -1;41748 -1;41770 -1;41880 -1;42404 \
    -1;42686 -1;42710 -1;42839 -1;43098 -1;43218 -1;43226 -1;43337 -1;43399 -1;43452 -1;43458 -1;4\
    3502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11663 B13632.33;28970 B13632.67;29598 B13632.5;29588 B13632.52;30278 B13632.6;33891 B13632.36;\
    34306 B13632.7;34317 B13632.37;34648 B13632.8;37523 B13632.68;37777 B13632.13;37768 B13632.54;\
    37842 B13632.14;40595 B13632.40;40774 B13632.15;40791 B13632.41;40876 B13632.16;41505 B13632.5\
    5;41748 B13632.21;41770 B13632.56;41880 B13632.22;42404 B13632.44;42686 B13632.23;42710 B13632\
    .45;42839 B13632.24;43098 B13632.57;43218 B13632.29;43226 B13632.58;43337 B13632.30;43399 B136\
    32.48;43452 B13632.31;43458 B13632.49;43502 B13632.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11660 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1005037) 67108864, degreeTerms% "11660 1;11\
    662 -1;28980 -1;29600 -1;29609 -1;30280 -1;33892 -1;34307 -1;34338 -1;34649 -1;37523 -1;37\
    777 -1;37768 -1;37842 -1;40595 -1;40774 -1;40791 -1;40876 -1;41507 -1;41750 -1;41789 -1;41\
    882 -1;42406 -1;42688 -1;42731 -1;42841 -1;43098 -1;43218 -1;43226 -1;43337 -1;43399 -1;43\
    452 -1;43458 -1;43502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11662 B13632.33;28980 B13632.69;29600 B13632.9;29609 B13632.65;30280 B13632.10;33892 B136\
      32.38;34307 B13632.11;34338 B13632.39;34649 B13632.12;37523 B13632.68;37777 B13632.13;37\
      768 B13632.54;37842 B13632.14;40595 B13632.40;40774 B13632.15;40791 B13632.41;40876 B136\
      32.16;41507 B13632.61;41750 B13632.25;41789 B13632.62;41882 B13632.26;42406 B13632.46;42\
      688 B13632.27;42731 B13632.47;42841 B13632.28;43098 B13632.57;43218 B13632.29;43226 B136\
      32.58;43337 B13632.30;43399 B13632.48;43452 B13632.31;43458 B13632.49;43502 B13632.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11660 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-367231) 16777216, degreeTerms% "11660 1;11\
    661 -1;35174 -1;35410 -1;35430 -1;35618 -1;35968 -1;36352 -1;36365 -1;36644 -1;41505 -1;41\
    748 -1;41770 -1;41880 -1;42404 -1;42686 -1;42710 -1;42839 -1;41507 -1;41750 -1;41789 -1;41\
    882 -1;42406 -1;42688 -1;42731 -1;42841 -1;43098 -1;43218 -1;43226 -1;43337 -1;43399 -1;43\
    452 -1;43458 -1;43502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11661 B13632.33;35174 B13632.59;35410 B13632.17;35430 B13632.60;35618 B13632.18;35968 B13632.4\
    2;36352 B13632.19;36365 B13632.66;36644 B13632.20;41505 B13632.55;41748 B13632.21;41770 B13632\
    .56;41880 B13632.22;42404 B13632.44;42686 B13632.23;42710 B13632.45;42839 B13632.24;41507 B136\
    32.61;41750 B13632.25;41789 B13632.62;41882 B13632.26;42406 B13632.46;42688 B13632.27;42731 B1\
    3632.47;42841 B13632.28;43098 B13632.57;43218 B13632.29;43226 B13632.58;43337 B13632.30;43399 \
    B13632.48;43452 B13632.31;43458 B13632.49;43502 B13632.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11667 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1183639) 67108864, degreeTerms% "11667 1;1\
    1672 -1;19859 -1;20789 -1;21360 -1;21507 -1;29601 -2;30281 -2;34308 -2;34650 -2;37779 -1;3\
    7843 -1;40775 -1;40877 -1;35409 -1;35617 -1;36351 -1;36643 -1;41749 -2;41881 -2;42687 -2;4\
    2840 -2;43219 -1;43338 -1;43453 -1;43503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11672 B13632.33;19859 B13632.1;20789 B13632.2;21360 B13632.3;21507 B13632.4;29601 B13632.5;302\
    81 B13632.6;34308 B13632.7;34650 B13632.8;29601 B13632.9;30281 B13632.10;34308 B13632.11;3465\
    0 B13632.12;37779 B13632.13;37843 B13632.14;40775 B13632.15;40877 B13632.16;35409 B13632.17;35\
    617 B13632.18;36351 B13632.19;36643 B13632.20;41749 B13632.21;41881 B13632.22;42687 B13632.23;\
    42840 B13632.24;41749 B13632.25;41881 B13632.26;42687 B13632.27;42840 B13632.28;43219 B13632.2\
    9;43338 B13632.30;43453 B13632.31;43503 B13632.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11667 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-654823) 67108864, degreeTerms% "11667 1;11671 \
    -1;19873 -1;20789 -1;21370 -1;21507 -1;29626 -2;30281 -2;34347 -2;34650 -2;37791 -1;37843 -1;4\
    0801 -1;40877 -1;35416 -1;35617 -1;36357 -1;36643 -1;41780 -2;41881 -2;42721 -2;42840 -2;4323\
    6 -1;43338 -1;43465 -1;43503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11671 B13632.33;19873 B13632.63;20789 B13632.2;21370 B13632.35;21507 B13632.4;29626 B13632.52;\
    30281 B13632.6;34347 B13632.37;34650 B13632.8;29626 B13632.65;30281 B13632.10;34347 B13632.39;\
    34650 B13632.12;37791 B13632.54;37843 B13632.14;40801 B13632.41;40877 B13632.16;35416 B13632.6\
    0;35617 B13632.18;36357 B13632.43;36643 B13632.20;41780 B13632.56;41881 B13632.22;42721 B13632\
    .45;42840 B13632.24;41780 B13632.62;41881 B13632.26;42721 B13632.47;42840 B13632.28;43236 B136\
    32.58;43338 B13632.30;43465 B13632.49;43503 B13632.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11667 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-75129) 4194304, degreeTerms% "11667 1;1167\
    0 -1;21003 -1;21360 -1;21370 -1;21507 -1;33893 -2;34308 -2;34347 -2;34650 -2;40596 -1;4077\
    5 -1;40801 -1;40877 -1;35967 -1;36351 -1;36357 -1;36643 -1;42405 -2;42687 -2;42721 -2;4284\
    0 -2;43400 -1;43453 -1;43465 -1;43503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11670 B13632.33;21003 B13632.34;21360 B13632.3;21370 B13632.35;21507 B13632.4;33893 B13632.36;\
    34308 B13632.7;34347 B13632.37;34650 B13632.8;33893 B13632.38;34308 B13632.11;34347 B13632.39;\
    34650 B13632.12;40596 B13632.40;40775 B13632.15;40801 B13632.41;40877 B13632.16;35967 B13632.4\
    2;36351 B13632.19;36357 B13632.43;36643 B13632.20;42405 B13632.44;42687 B13632.23;42721 B13632\
    .45;42840 B13632.24;42405 B13632.46;42687 B13632.27;42721 B13632.47;42840 B13632.28;43400 B136\
    32.48;43453 B13632.31;43465 B13632.49;43503 B13632.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11667 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-93783) 8388608, degreeTerms% "11667 1;1166\
    9 -1;28981 -1;29601 -1;29626 -1;30281 -1;33893 -1;34308 -1;34347 -1;34650 -1;37532 -1;3777\
    9 -1;37791 -1;37843 -1;40596 -1;40775 -1;40801 -1;40877 -1;41506 -1;41749 -1;41780 -1;4188\
    1 -1;42405 -1;42687 -1;42721 -1;42840 -1;43099 -1;43219 -1;43236 -1;43338 -1;43400 -1;4345\
    3 -1;43465 -1;43503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11669 B13632.50;28981 B13632.51;29601 B13632.5;29626 B13632.52;30281 B13632.6;33893 B13632.36;\
    34308 B13632.7;34347 B13632.37;34650 B13632.8;37532 B13632.53;37779 B13632.13;37791 B13632.54;\
    37843 B13632.14;40596 B13632.40;40775 B13632.15;40801 B13632.41;40877 B13632.16;41506 B13632.5\
    5;41749 B13632.21;41780 B13632.56;41881 B13632.22;42405 B13632.44;42687 B13632.23;42721 B13632\
    .45;42840 B13632.24;43099 B13632.57;43219 B13632.29;43236 B13632.58;43338 B13632.30;43400 B136\
    32.48;43453 B13632.31;43465 B13632.49;43503 B13632.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-93783) 8388608, degreeTerms% "11667 1;1166\
    9 -1;28981 -1;29601 -1;29626 -1;30281 -1;33893 -1;34308 -1;34347 -1;34650 -1;37532 -1;3777\
    9 -1;37791 -1;37843 -1;40596 -1;40775 -1;40801 -1;40877 -1;41506 -1;41749 -1;41780 -1;4188\
    1 -1;42405 -1;42687 -1;42721 -1;42840 -1;43099 -1;43219 -1;43236 -1;43338 -1;43400 -1;4345\
    3 -1;43465 -1;43503 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13648


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11667 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-223515) 67108864, degreeTerms% "11667 1;11668 -\
    1;35173 -1;35409 -1;35416 -1;35617 -1;35967 -1;36351 -1;36357 -1;36643 -1;41506 -2;41749 -2;41\
    780 -2;41881 -2;42405 -2;42687 -2;42721 -2;42840 -2;43099 -1;43219 -1;43236 -1;43338 -1;43400 \
    -1;43453 -1;43465 -1;43503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11668 B13632.33;35173 B13632.59;35409 B13632.17;35416 B13632.60;35617 B13632.18;35967 B13632.4\
    2;36351 B13632.19;36357 B13632.43;36643 B13632.20;41506 B13632.55;41749 B13632.21;41780 B13632\
    .56;41881 B13632.22;42405 B13632.44;42687 B13632.23;42721 B13632.45;42840 B13632.24;41506 B136\
    32.61;41749 B13632.25;41780 B13632.62;41881 B13632.26;42405 B13632.46;42687 B13632.27;42721 B1\
    3632.47;42840 B13632.28;43099 B13632.57;43219 B13632.29;43236 B13632.58;43338 B13632.30;43400 \
    B13632.48;43453 B13632.31;43465 B13632.49;43503 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11673 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-518179) 33554432, degreeTerms% "11673 1;11679 -\
    1;19860 -1;20790 -1;21357 -1;21508 -1;29602 -1;30282 -1;34309 -1;34651 -1;29604 -1;30283 -1;34\
    311 -1;34652 -1;37780 -1;37844 -1;40777 -1;40879 -1;35411 -1;35619 -1;36350 -1;36646 -1;41751 \
    -1;41883 -1;42690 -1;42843 -1;41752 -1;41884 -1;42691 -1;42844 -1;43222 -1;43341 -1;43454 -1;4\
    3504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11679 B13632.33;19860 B13632.1;20790 B13632.2;21357 B13632.3;21508 B13632.4;29602 B13632.5;302\
    82 B13632.6;34309 B13632.7;34651 B13632.8;29604 B13632.9;30283 B13632.10;34311 B13632.11;3465\
    2 B13632.12;37780 B13632.13;37844 B13632.14;40777 B13632.15;40879 B13632.16;35411 B13632.17;35\
    619 B13632.18;36350 B13632.19;36646 B13632.20;41751 B13632.21;41883 B13632.22;42690 B13632.23;\
    42843 B13632.24;41752 B13632.25;41884 B13632.26;42691 B13632.27;42844 B13632.28;43222 B13632.2\
    9;43341 B13632.30;43454 B13632.31;43504 B13632.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11673 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-525501) 33554432, degreeTerms% "11673 1;11678 -\
    1;19885 -1;20790 -1;21376 -1;21508 -1;29642 -1;30282 -1;34359 -1;34651 -1;29644 -1;30283 -1;34\
    361 -1;34652 -1;37805 -1;37844 -1;40811 -1;40879 -1;35440 -1;35619 -1;36372 -1;36646 -1;41801 \
    -1;41883 -1;42745 -1;42843 -1;41802 -1;41884 -1;42746 -1;42844 -1;43247 -1;43341 -1;43475 -1;4\
    3504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11678 B13632.33;19885 B13632.63;20790 B13632.2;21376 B13632.35;21508 B13632.4;29642 B13632.52;\
    30282 B13632.6;34359 B13632.37;34651 B13632.8;29644 B13632.65;30283 B13632.10;34361 B13632.39;\
    34652 B13632.12;37805 B13632.54;37844 B13632.14;40811 B13632.41;40879 B13632.16;35440 B13632.6\
    0;35619 B13632.18;36372 B13632.43;36646 B13632.20;41801 B13632.56;41883 B13632.22;42745 B13632\
    .45;42843 B13632.24;41802 B13632.62;41884 B13632.26;42746 B13632.47;42844 B13632.28;43247 B136\
    32.58;43341 B13632.30;43475 B13632.49;43504 B13632.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11673 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-494335) 33554432, degreeTerms% "11673 1;11677 -\
    1;20997 -1;21357 -1;21376 -1;21508 -1;33894 -1;34309 -1;34359 -1;34651 -1;33896 -1;34311 -1;34\
    361 -1;34652 -1;40598 -1;40777 -1;40811 -1;40879 -1;35963 -1;36350 -1;36372 -1;36646 -1;42408 \
    -1;42690 -1;42745 -1;42843 -1;42409 -1;42691 -1;42746 -1;42844 -1;43404 -1;43454 -1;43475 -1;4\
    3504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11677 B13632.33;20997 B13632.34;21357 B13632.3;21376 B13632.35;21508 B13632.4;33894 B13632.36;\
    34309 B13632.7;34359 B13632.37;34651 B13632.8;33896 B13632.38;34311 B13632.11;34361 B13632.39;\
    34652 B13632.12;40598 B13632.40;40777 B13632.15;40811 B13632.41;40879 B13632.16;35963 B13632.4\
    2;36350 B13632.19;36372 B13632.43;36646 B13632.20;42408 B13632.44;42690 B13632.23;42745 B13632\
    .45;42843 B13632.24;42409 B13632.46;42691 B13632.27;42746 B13632.47;42844 B13632.28;43404 B136\
    32.48;43454 B13632.31;43475 B13632.49;43504 B13632.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11673 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-873085) 67108864, degreeTerms% "11673 1;11676 -\
    1;28982 -1;29602 -1;29642 -1;30282 -1;33894 -1;34309 -1;34359 -1;34651 -1;37533 -1;37780 -1;37\
    805 -1;37844 -1;40598 -1;40777 -1;40811 -1;40879 -1;41508 -1;41751 -1;41801 -1;41883 -1;42408 \
    -1;42690 -1;42745 -1;42843 -1;43102 -1;43222 -1;43247 -1;43341 -1;43404 -1;43454 -1;43475 -1;4\
    3504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11676 B13632.33;28982 B13632.51;29602 B13632.5;29642 B13632.52;30282 B13632.6;33894 B13632.36;\
    34309 B13632.7;34359 B13632.37;34651 B13632.8;37533 B13632.53;37780 B13632.13;37805 B13632.54;\
    37844 B13632.14;40598 B13632.40;40777 B13632.15;40811 B13632.41;40879 B13632.16;41508 B13632.5\
    5;41751 B13632.21;41801 B13632.56;41883 B13632.22;42408 B13632.44;42690 B13632.23;42745 B13632\
    .45;42843 B13632.24;43102 B13632.57;43222 B13632.29;43247 B13632.58;43341 B13632.30;43404 B136\
    32.48;43454 B13632.31;43475 B13632.49;43504 B13632.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11673 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-149755) 8388608, degreeTerms% "11673 1;1167\
    5 -1;28984 -1;29604 -1;29644 -1;30283 -1;33896 -1;34311 -1;34361 -1;34652 -1;37533 -1;3778\
    0 -1;37805 -1;37844 -1;40598 -1;40777 -1;40811 -1;40879 -1;41509 -1;41752 -1;41802 -1;4188\
    4 -1;42409 -1;42691 -1;42746 -1;42844 -1;43102 -1;43222 -1;43247 -1;43341 -1;43404 -1;4345\
    4 -1;43475 -1;43504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11675 B13632.33;28984 B13632.69;29604 B13632.9;29644 B13632.65;30283 B13632.10;33896 B136\
      32.38;34311 B13632.11;34361 B13632.39;34652 B13632.12;37533 B13632.53;37780 B13632.13;37\
      805 B13632.54;37844 B13632.14;40598 B13632.40;40777 B13632.15;40811 B13632.41;40879 B136\
      32.16;41509 B13632.61;41752 B13632.25;41802 B13632.62;41884 B13632.26;42409 B13632.46;42\
      691 B13632.27;42746 B13632.47;42844 B13632.28;43102 B13632.57;43222 B13632.29;43247 B136\
      32.58;43341 B13632.30;43404 B13632.48;43454 B13632.31;43475 B13632.49;43504 B13632.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11673 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-414765) 16777216, degreeTerms% "11673 1;11674 -\
    1;35175 -1;35411 -1;35440 -1;35619 -1;35963 -1;36350 -1;36372 -1;36646 -1;41508 -1;41751 -1;41\
    801 -1;41883 -1;42408 -1;42690 -1;42745 -1;42843 -1;41509 -1;41752 -1;41802 -1;41884 -1;42409 \
    -1;42691 -1;42746 -1;42844 -1;43102 -1;43222 -1;43247 -1;43341 -1;43404 -1;43454 -1;43475 -1;4\
    3504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11674 B13632.33;35175 B13632.59;35411 B13632.17;35440 B13632.60;35619 B13632.18;35963 B13632.4\
    2;36350 B13632.19;36372 B13632.43;36646 B13632.20;41508 B13632.55;41751 B13632.21;41801 B13632\
    .56;41883 B13632.22;42408 B13632.44;42690 B13632.23;42745 B13632.45;42843 B13632.24;41509 B136\
    32.61;41752 B13632.25;41802 B13632.62;41884 B13632.26;42409 B13632.46;42691 B13632.27;42746 B1\
    3632.47;42844 B13632.28;43102 B13632.57;43222 B13632.29;43247 B13632.58;43341 B13632.30;43404 \
    B13632.48;43454 B13632.31;43475 B13632.49;43504 B13632.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11680 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1836667) 67108864, degreeTerms% "11680 1;11\
    686 -1;19861 -1;20791 -1;21361 -1;21509 -1;29582 -1;30272 -1;34313 -1;34654 -1;29605 -1;30\
    285 -1;34336 -1;34666 -1;37761 -1;37836 -1;40788 -1;40881 -1;35428 -1;35629 -1;36363 -1;36\
    664 -1;41767 -1;41887 -1;42707 -1;42847 -1;41788 -1;41893 -1;42730 -1;42854 -1;43223 -1;43\
    342 -1;43455 -1;43505 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11686 B13632.33;19861 B13632.1;20791 B13632.2;21361 B13632.70;21509 B13632.4;29582 B13632\
      .5;30272 B13632.71;34313 B13632.7;34654 B13632.8;29605 B13632.9;30285 B13632.72;34336 B1\
      3632.11;34666 B13632.12;37761 B13632.13;37836 B13632.73;40788 B13632.15;40881 B13632.16;\
      35428 B13632.17;35629 B13632.18;36363 B13632.74;36664 B13632.20;41767 B13632.21;41887 B1\
      3632.22;42707 B13632.23;42847 B13632.24;41788 B13632.25;41893 B13632.75;42730 B13632.27;\
      42854 B13632.76;43223 B13632.29;43342 B13632.30;43455 B13632.31;43505 B13632.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11680 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1667833) 67108864, degreeTerms% "11680 1;11\
    685 -1;19886 -1;20791 -1;21378 -1;21509 -1;29632 -1;30272 -1;34363 -1;34654 -1;29645 -1;30\
    285 -1;34370 -1;34666 -1;37795 -1;37836 -1;40813 -1;40881 -1;35446 -1;35629 -1;36379 -1;36\
    664 -1;41805 -1;41887 -1;42749 -1;42847 -1;41818 -1;41893 -1;42764 -1;42854 -1;43248 -1;43\
    342 -1;43476 -1;43505 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11685 B13632.33;19886 B13632.63;20791 B13632.2;21378 B13632.64;21509 B13632.4;29632 B1363\
      2.52;30272 B13632.71;34363 B13632.37;34654 B13632.8;29645 B13632.65;30285 B13632.72;3437\
      0 B13632.39;34666 B13632.12;37795 B13632.54;37836 B13632.73;40813 B13632.41;40881 B13632\
      .16;35446 B13632.60;35629 B13632.18;36379 B13632.66;36664 B13632.20;41805 B13632.56;4188\
      7 B13632.22;42749 B13632.45;42847 B13632.24;41818 B13632.62;41893 B13632.75;42764 B13632\
      .47;42854 B13632.76;43248 B13632.58;43342 B13632.30;43476 B13632.49;43505 B13632.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11680 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-236063) 8388608, degreeTerms% "11680 1;1168\
    4 -1;21018 -1;21361 -1;21378 -1;21509 -1;33898 -1;34313 -1;34363 -1;34654 -1;33908 -1;3433\
    6 -1;34370 -1;34666 -1;40600 -1;40788 -1;40813 -1;40881 -1;35992 -1;36363 -1;36379 -1;3666\
    4 -1;42412 -1;42707 -1;42749 -1;42847 -1;42432 -1;42730 -1;42764 -1;42854 -1;43405 -1;4345\
    5 -1;43476 -1;43505 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11684 B13632.33;21018 B13632.34;21361 B13632.70;21378 B13632.64;21509 B13632.4;33898 B136\
      32.36;34313 B13632.7;34363 B13632.37;34654 B13632.8;33908 B13632.38;34336 B13632.11;3437\
      0 B13632.39;34666 B13632.12;40600 B13632.40;40788 B13632.15;40813 B13632.41;40881 B13632\
      .16;35992 B13632.42;36363 B13632.74;36379 B13632.66;36664 B13632.20;42412 B13632.44;4270\
      7 B13632.23;42749 B13632.45;42847 B13632.24;42432 B13632.46;42730 B13632.27;42764 B13632\
      .47;42854 B13632.76;43405 B13632.48;43455 B13632.31;43476 B13632.49;43505 B13632.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11680 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-724183) 33554432, degreeTerms% "11680 1;11\
    683 -1;28965 -1;29582 -1;29632 -1;30272 -1;33898 -1;34313 -1;34363 -1;34654 -1;37517 -1;37\
    761 -1;37795 -1;37836 -1;40600 -1;40788 -1;40813 -1;40881 -1;41512 -1;41767 -1;41805 -1;41\
    887 -1;42412 -1;42707 -1;42749 -1;42847 -1;43103 -1;43223 -1;43248 -1;43342 -1;43405 -1;43\
    455 -1;43476 -1;43505 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11683 B13632.33;28965 B13632.51;29582 B13632.5;29632 B13632.52;30272 B13632.71;33898 B136\
      32.36;34313 B13632.7;34363 B13632.37;34654 B13632.8;37517 B13632.53;37761 B13632.13;3779\
      5 B13632.54;37836 B13632.73;40600 B13632.40;40788 B13632.15;40813 B13632.41;40881 B13632\
      .16;41512 B13632.55;41767 B13632.21;41805 B13632.56;41887 B13632.22;42412 B13632.44;4270\
      7 B13632.23;42749 B13632.45;42847 B13632.24;43103 B13632.57;43223 B13632.29;43248 B13632\
      .58;43342 B13632.30;43405 B13632.48;43455 B13632.31;43476 B13632.49;43505 B13632.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11680 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-209361) 8388608, degreeTerms% "11680 1;11682 -\
    1;28985 -1;29605 -1;29645 -1;30285 -1;33908 -1;34336 -1;34370 -1;34666 -1;37517 -1;37761 -1;37\
    795 -1;37836 -1;40600 -1;40788 -1;40813 -1;40881 -1;41530 -1;41788 -1;41818 -1;41893 -1;42432 \
    -1;42730 -1;42764 -1;42854 -1;43103 -1;43223 -1;43248 -1;43342 -1;43405 -1;43455 -1;43476 -1;4\
    3505 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11682 B13632.33;28985 B13632.69;29605 B13632.9;29645 B13632.65;30285 B13632.72;33908 B136\
      32.38;34336 B13632.11;34370 B13632.39;34666 B13632.12;37517 B13632.53;37761 B13632.13;37\
      795 B13632.54;37836 B13632.73;40600 B13632.40;40788 B13632.15;40813 B13632.41;40881 B136\
      32.16;41530 B13632.61;41788 B13632.25;41818 B13632.62;41893 B13632.75;42432 B13632.46;42\
      730 B13632.27;42764 B13632.47;42854 B13632.76;43103 B13632.57;43223 B13632.29;43248 B136\
      32.58;43342 B13632.30;43405 B13632.48;43455 B13632.31;43476 B13632.49;43505 B13632.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11680 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-805345) 33554432, degreeTerms% "11680 1;11\
    681 -1;35183 -1;35428 -1;35446 -1;35629 -1;35992 -1;36363 -1;36379 -1;36664 -1;41512 -1;41\
    767 -1;41805 -1;41887 -1;42412 -1;42707 -1;42749 -1;42847 -1;41530 -1;41788 -1;41818 -1;41\
    893 -1;42432 -1;42730 -1;42764 -1;42854 -1;43103 -1;43223 -1;43248 -1;43342 -1;43405 -1;43\
    455 -1;43476 -1;43505 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11681 B13632.33;35183 B13632.59;35428 B13632.17;35446 B13632.60;35629 B13632.18;35992 B13632.4\
    2;36363 B13632.74;36379 B13632.66;36664 B13632.20;41512 B13632.55;41767 B13632.21;41805 B13632\
    .56;41887 B13632.22;42412 B13632.44;42707 B13632.23;42749 B13632.45;42847 B13632.24;41530 B136\
    32.61;41788 B13632.25;41818 B13632.62;41893 B13632.75;42432 B13632.46;42730 B13632.27;42764 B1\
    3632.47;42854 B13632.76;43103 B13632.57;43223 B13632.29;43248 B13632.58;43342 B13632.30;43405 \
    B13632.48;43455 B13632.31;43476 B13632.49;43505 B13632.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11687 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1210509) 33554432, degreeTerms% "11687 1;1\
    1692 -1;19862 -1;20792 -1;21362 -1;21510 -1;29584 -2;30274 -2;34315 -2;34656 -2;37762 -1;3\
    7837 -1;40789 -1;40882 -1;35429 -1;35630 -1;36364 -1;36665 -1;41769 -2;41888 -2;42709 -2;4\
    2848 -2;43224 -1;43343 -1;43456 -1;43506 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11692 B13632.33;19862 B13632.1;20792 B13632.2;21362 B13632.70;21510 B13632.4;29584 B13632\
      .5;30274 B13632.71;34315 B13632.7;34656 B13632.8;29584 B13632.9;30274 B13632.72;34315 B1\
      3632.11;34656 B13632.12;37762 B13632.13;37837 B13632.73;40789 B13632.15;40882 B13632.16;\
      35429 B13632.17;35630 B13632.18;36364 B13632.74;36665 B13632.20;41769 B13632.21;41888 B1\
      3632.77;42709 B13632.23;42848 B13632.78;41769 B13632.25;41888 B13632.75;42709 B13632.27;\
      42848 B13632.76;43224 B13632.29;43343 B13632.30;43456 B13632.31;43506 B13632.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11687 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2172645) 67108864, degreeTerms% "11687 1;1\
    1691 -1;19887 -1;20792 -1;21379 -1;21510 -1;29634 -2;30274 -2;34364 -2;34656 -2;37796 -1;3\
    7837 -1;40814 -1;40882 -1;35447 -1;35630 -1;36380 -1;36665 -1;41807 -2;41888 -2;42751 -2;4\
    2848 -2;43249 -1;43343 -1;43477 -1;43506 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11691 B13632.33;19887 B13632.63;20792 B13632.2;21379 B13632.64;21510 B13632.4;29634 B1363\
      2.52;30274 B13632.71;34364 B13632.37;34656 B13632.8;29634 B13632.65;30274 B13632.72;3436\
      4 B13632.39;34656 B13632.12;37796 B13632.54;37837 B13632.73;40814 B13632.41;40882 B13632\
      .16;35447 B13632.60;35630 B13632.18;36380 B13632.66;36665 B13632.20;41807 B13632.56;4188\
      8 B13632.77;42751 B13632.45;42848 B13632.78;41807 B13632.62;41888 B13632.75;42751 B13632\
      .47;42848 B13632.76;43249 B13632.58;43343 B13632.30;43477 B13632.49;43506 B13632.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11687 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-584049) 16777216, degreeTerms% "11687 1;11690 \
    -1;21019 -1;21362 -1;21379 -1;21510 -1;33899 -2;34315 -2;34364 -2;34656 -2;40601 -1;40789 -1;4\
    0814 -1;40882 -1;35993 -1;36364 -1;36380 -1;36665 -1;42414 -2;42709 -2;42751 -2;42848 -2;4340\
    6 -1;43456 -1;43477 -1;43506 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11690 B13632.33;21019 B13632.34;21362 B13632.70;21379 B13632.64;21510 B13632.4;33899 B136\
      32.36;34315 B13632.7;34364 B13632.37;34656 B13632.8;33899 B13632.38;34315 B13632.11;3436\
      4 B13632.39;34656 B13632.12;40601 B13632.40;40789 B13632.15;40814 B13632.41;40882 B13632\
      .16;35993 B13632.42;36364 B13632.74;36380 B13632.66;36665 B13632.20;42414 B13632.44;4270\
      9 B13632.23;42751 B13632.45;42848 B13632.78;42414 B13632.46;42709 B13632.27;42751 B13632\
      .47;42848 B13632.76;43406 B13632.48;43456 B13632.31;43477 B13632.49;43506 B13632.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13664


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11687 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-703315) 33554432, degreeTerms% "11687 1;11689 -\
    1;28967 -1;29584 -1;29634 -1;30274 -1;33899 -1;34315 -1;34364 -1;34656 -1;37518 -1;37762 -1;37\
    796 -1;37837 -1;40601 -1;40789 -1;40814 -1;40882 -1;41514 -1;41769 -1;41807 -1;41888 -1;42414 \
    -1;42709 -1;42751 -1;42848 -1;43104 -1;43224 -1;43249 -1;43343 -1;43406 -1;43456 -1;43477 -1;4\
    3506 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11689 B13632.50;28967 B13632.51;29584 B13632.5;29634 B13632.52;30274 B13632.71;33899 B136\
      32.36;34315 B13632.7;34364 B13632.37;34656 B13632.8;37518 B13632.53;37762 B13632.13;3779\
      6 B13632.54;37837 B13632.73;40601 B13632.40;40789 B13632.15;40814 B13632.41;40882 B13632\
      .16;41514 B13632.55;41769 B13632.21;41807 B13632.56;41888 B13632.77;42414 B13632.44;4270\
      9 B13632.23;42751 B13632.45;42848 B13632.78;43104 B13632.57;43224 B13632.29;43249 B13632\
      .58;43343 B13632.30;43406 B13632.48;43456 B13632.31;43477 B13632.49;43506 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-703315) 33554432, degreeTerms% "11687 1;11689 -\
    1;28967 -1;29584 -1;29634 -1;30274 -1;33899 -1;34315 -1;34364 -1;34656 -1;37518 -1;37762 -1;37\
    796 -1;37837 -1;40601 -1;40789 -1;40814 -1;40882 -1;41514 -1;41769 -1;41807 -1;41888 -1;42414 \
    -1;42709 -1;42751 -1;42848 -1;43104 -1;43224 -1;43249 -1;43343 -1;43406 -1;43456 -1;43477 -1;4\
    3506 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11687 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1609067) 67108864, degreeTerms% "11687 1;11688 \
    -1;35184 -1;35429 -1;35447 -1;35630 -1;35993 -1;36364 -1;36380 -1;36665 -1;41514 -2;41769 -2;4\
    1807 -2;41888 -2;42414 -2;42709 -2;42751 -2;42848 -2;43104 -1;43224 -1;43249 -1;43343 -1;4340\
    6 -1;43456 -1;43477 -1;43506 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11688 B13632.33;35184 B13632.59;35429 B13632.17;35447 B13632.60;35630 B13632.18;35993 B13632.4\
    2;36364 B13632.74;36380 B13632.66;36665 B13632.20;41514 B13632.55;41769 B13632.21;41807 B13632\
    .56;41888 B13632.77;42414 B13632.44;42709 B13632.23;42751 B13632.45;42848 B13632.78;41514 B136\
    32.61;41769 B13632.25;41807 B13632.62;41888 B13632.75;42414 B13632.46;42709 B13632.27;42751 B1\
    3632.47;42848 B13632.76;43104 B13632.57;43224 B13632.29;43249 B13632.58;43343 B13632.30;43406 \
    B13632.48;43456 B13632.31;43477 B13632.49;43506 B13632.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11693 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-199873) 8388608, degreeTerms% "11693 1;1169\
    9 -1;19863 -1;20793 -1;21363 -1;21511 -1;29586 -1;30276 -1;34316 -1;34657 -1;29607 -1;3028\
    7 -1;34337 -1;34667 -1;37765 -1;37839 -1;40790 -1;40883 -1;35415 -1;35623 -1;36356 -1;3665\
    8 -1;41768 -1;41888 -1;42708 -1;42848 -1;41779 -1;41894 -1;42720 -1;42855 -1;43225 -1;4334\
    4 -1;43457 -1;43507 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11699 B13632.33;19863 B13632.1;20793 B13632.2;21363 B13632.3;21511 B13632.4;29586 B13632.5;302\
    76 B13632.71;34316 B13632.7;34657 B13632.8;29607 B13632.9;30287 B13632.72;34337 B13632.11;3466\
    7 B13632.12;37765 B13632.13;37839 B13632.73;40790 B13632.15;40883 B13632.16;35415 B13632.17;35\
    623 B13632.18;36356 B13632.19;36658 B13632.20;41768 B13632.21;41888 B13632.22;42708 B13632.23;\
    42848 B13632.24;41779 B13632.25;41894 B13632.26;42720 B13632.27;42855 B13632.28;43225 B13632.2\
    9;43344 B13632.30;43457 B13632.31;43507 B13632.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11693 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1399353) 67108864, degreeTerms% "11693 1;11\
    698 -1;19888 -1;20793 -1;21380 -1;21511 -1;29635 -1;30276 -1;34365 -1;34657 -1;29646 -1;30\
    287 -1;34371 -1;34667 -1;37798 -1;37839 -1;40815 -1;40883 -1;35443 -1;35623 -1;36375 -1;36\
    658 -1;41806 -1;41888 -1;42750 -1;42848 -1;41813 -1;41894 -1;42758 -1;42855 -1;43250 -1;43\
    344 -1;43478 -1;43507 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11698 B13632.33;19888 B13632.63;20793 B13632.2;21380 B13632.64;21511 B13632.4;29635 B1363\
      2.52;30276 B13632.71;34365 B13632.37;34657 B13632.8;29646 B13632.65;30287 B13632.72;3437\
      1 B13632.39;34667 B13632.12;37798 B13632.54;37839 B13632.73;40815 B13632.41;40883 B13632\
      .16;35443 B13632.60;35623 B13632.18;36375 B13632.66;36658 B13632.20;41806 B13632.56;4188\
      8 B13632.22;42750 B13632.45;42848 B13632.24;41813 B13632.62;41894 B13632.26;42758 B13632\
      .47;42855 B13632.28;43250 B13632.58;43344 B13632.30;43478 B13632.49;43507 B13632.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11693 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-623849) 33554432, degreeTerms% "11693 1;11697 -\
    1;21020 -1;21363 -1;21380 -1;21511 -1;33900 -1;34316 -1;34365 -1;34657 -1;33909 -1;34337 -1;34\
    371 -1;34667 -1;40602 -1;40790 -1;40815 -1;40883 -1;35988 -1;36356 -1;36375 -1;36658 -1;42413 \
    -1;42708 -1;42750 -1;42848 -1;42424 -1;42720 -1;42758 -1;42855 -1;43407 -1;43457 -1;43478 -1;4\
    3507 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11697 B13632.33;21020 B13632.34;21363 B13632.3;21380 B13632.64;21511 B13632.4;33900 B13632.36;\
    34316 B13632.7;34365 B13632.37;34657 B13632.8;33909 B13632.38;34337 B13632.11;34371 B13632.39;\
    34667 B13632.12;40602 B13632.40;40790 B13632.15;40815 B13632.41;40883 B13632.16;35988 B13632.4\
    2;36356 B13632.19;36375 B13632.66;36658 B13632.20;42413 B13632.44;42708 B13632.23;42750 B13632\
    .45;42848 B13632.24;42424 B13632.46;42720 B13632.27;42758 B13632.47;42855 B13632.28;43407 B136\
    32.48;43457 B13632.31;43478 B13632.49;43507 B13632.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11693 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-921387) 33554432, degreeTerms% "11693 1;11696 -\
    1;28968 -1;29586 -1;29635 -1;30276 -1;33900 -1;34316 -1;34365 -1;34657 -1;37520 -1;37765 -1;37\
    798 -1;37839 -1;40602 -1;40790 -1;40815 -1;40883 -1;41513 -1;41768 -1;41806 -1;41888 -1;42413 \
    -1;42708 -1;42750 -1;42848 -1;43105 -1;43225 -1;43250 -1;43344 -1;43407 -1;43457 -1;43478 -1;4\
    3507 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11696 B13632.33;28968 B13632.51;29586 B13632.5;29635 B13632.52;30276 B13632.71;33900 B136\
      32.36;34316 B13632.7;34365 B13632.37;34657 B13632.8;37520 B13632.53;37765 B13632.13;3779\
      8 B13632.54;37839 B13632.73;40602 B13632.40;40790 B13632.15;40815 B13632.41;40883 B13632\
      .16;41513 B13632.55;41768 B13632.21;41806 B13632.56;41888 B13632.22;42413 B13632.44;4270\
      8 B13632.23;42750 B13632.45;42848 B13632.24;43105 B13632.57;43225 B13632.29;43250 B13632\
      .58;43344 B13632.30;43407 B13632.48;43457 B13632.31;43478 B13632.49;43507 B13632.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11693 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-885479) 33554432, degreeTerms% "11693 1;11695 -\
    1;28986 -1;29607 -1;29646 -1;30287 -1;33909 -1;34337 -1;34371 -1;34667 -1;37520 -1;37765 -1;37\
    798 -1;37839 -1;40602 -1;40790 -1;40815 -1;40883 -1;41523 -1;41779 -1;41813 -1;41894 -1;42424 \
    -1;42720 -1;42758 -1;42855 -1;43105 -1;43225 -1;43250 -1;43344 -1;43407 -1;43457 -1;43478 -1;4\
    3507 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11695 B13632.33;28986 B13632.69;29607 B13632.9;29646 B13632.65;30287 B13632.72;33909 B136\
      32.38;34337 B13632.11;34371 B13632.39;34667 B13632.12;37520 B13632.53;37765 B13632.13;37\
      798 B13632.54;37839 B13632.73;40602 B13632.40;40790 B13632.15;40815 B13632.41;40883 B136\
      32.16;41523 B13632.61;41779 B13632.25;41813 B13632.62;41894 B13632.26;42424 B13632.46;42\
      720 B13632.27;42758 B13632.47;42855 B13632.28;43105 B13632.57;43225 B13632.29;43250 B136\
      32.58;43344 B13632.30;43407 B13632.48;43457 B13632.31;43478 B13632.49;43507 B13632.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11693 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-644927) 33554432, degreeTerms% "11693 1;11694 -\
    1;35178 -1;35415 -1;35443 -1;35623 -1;35988 -1;36356 -1;36375 -1;36658 -1;41513 -1;41768 -1;41\
    806 -1;41888 -1;42413 -1;42708 -1;42750 -1;42848 -1;41523 -1;41779 -1;41813 -1;41894 -1;42424 \
    -1;42720 -1;42758 -1;42855 -1;43105 -1;43225 -1;43250 -1;43344 -1;43407 -1;43457 -1;43478 -1;4\
    3507 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11694 B13632.33;35178 B13632.59;35415 B13632.17;35443 B13632.60;35623 B13632.18;35988 B13632.4\
    2;36356 B13632.19;36375 B13632.66;36658 B13632.20;41513 B13632.55;41768 B13632.21;41806 B13632\
    .56;41888 B13632.22;42413 B13632.44;42708 B13632.23;42750 B13632.45;42848 B13632.24;41523 B136\
    32.61;41779 B13632.25;41813 B13632.62;41894 B13632.26;42424 B13632.46;42720 B13632.27;42758 B1\
    3632.47;42855 B13632.28;43105 B13632.57;43225 B13632.29;43250 B13632.58;43344 B13632.30;43407 \
    B13632.48;43457 B13632.31;43478 B13632.49;43507 B13632.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11700 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (2677) 67108864, degreeTerms% "11700 1;11705 \
    -1;19866 -1;20794 -1;21365 -1;21512 -1;29587 -1;30277 -1;34318 -1;34658 -1;29610 -1;30288 \
    -1;34340 -1;34668 -1;37766 -1;37840 -1;40792 -1;40884 -1;35432 -1;35631 -1;36367 -1;36666 \
    -1;41771 -1;41889 -1;42711 -1;42849 -1;41792 -1;41895 -1;42734 -1;42856 -1;43227 -1;43345 \
    -1;43459 -1;43508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11705 B13632.0;19866 B13632.1;20794 B13632.2;21365 B13632.70;21512 B13632.4;29587 B13632.5;302\
    77 B13632.71;34318 B13632.7;34658 B13632.8;29610 B13632.9;30288 B13632.72;34340 B13632.11;3466\
    8 B13632.12;37766 B13632.13;37840 B13632.73;40792 B13632.15;40884 B13632.16;35432 B13632.17;35\
    631 B13632.18;36367 B13632.74;36666 B13632.20;41771 B13632.21;41889 B13632.22;42711 B13632.23;\
    42849 B13632.24;41792 B13632.25;41895 B13632.75;42734 B13632.27;42856 B13632.76;43227 B13632.2\
    9;43345 B13632.30;43459 B13632.31;43508 B13632.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (2677) 67108864, degreeTerms% "11700 1;1170\
    5 -1;19866 -1;20794 -1;21365 -1;21512 -1;29587 -1;30277 -1;34318 -1;34658 -1;29610 -1;3028\
    8 -1;34340 -1;34668 -1;37766 -1;37840 -1;40792 -1;40884 -1;35432 -1;35631 -1;36367 -1;3666\
    6 -1;41771 -1;41889 -1;42711 -1;42849 -1;41792 -1;41895 -1;42734 -1;42856 -1;43227 -1;4334\
    5 -1;43459 -1;43508 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11700 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-16719) 8388608, degreeTerms% "11700 1;1170\
    4 -1;21021 -1;21365 -2;21512 -1;33901 -1;34318 -2;34658 -1;33910 -1;34340 -2;34668 -1;4060\
    3 -1;40792 -2;40884 -1;35994 -1;36367 -2;36666 -1;42415 -1;42711 -2;42849 -1;42433 -1;4273\
    4 -2;42856 -1;43408 -1;43459 -2;43508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11704 B13632.33;21021 B13632.34;21365 B13632.70;21365 B13632.64;21512 B13632.4;33901 B136\
      32.36;34318 B13632.7;34318 B13632.37;34658 B13632.8;33910 B13632.38;34340 B13632.11;3434\
      0 B13632.39;34668 B13632.12;40603 B13632.40;40792 B13632.15;40792 B13632.41;40884 B13632\
      .16;35994 B13632.42;36367 B13632.74;36367 B13632.66;36666 B13632.20;42415 B13632.44;4271\
      1 B13632.23;42711 B13632.45;42849 B13632.24;42433 B13632.46;42734 B13632.27;42734 B13632\
      .47;42856 B13632.76;43408 B13632.48;43459 B13632.31;43459 B13632.49;43508 B13632.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11700 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-473903) 67108864, degreeTerms% "11700 1;11703 \
    -1;28969 -1;29587 -2;30277 -1;33901 -1;34318 -2;34658 -1;37521 -1;37766 -2;37840 -1;40603 -1;4\
    0792 -2;40884 -1;41515 -1;41771 -2;41889 -1;42415 -1;42711 -2;42849 -1;43106 -1;43227 -2;4334\
    5 -1;43408 -1;43459 -2;43508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11703 B13632.33;28969 B13632.51;29587 B13632.5;29587 B13632.52;30277 B13632.71;33901 B136\
      32.36;34318 B13632.7;34318 B13632.37;34658 B13632.8;37521 B13632.53;37766 B13632.13;3776\
      6 B13632.54;37840 B13632.73;40603 B13632.40;40792 B13632.15;40792 B13632.41;40884 B13632\
      .16;41515 B13632.55;41771 B13632.21;41771 B13632.56;41889 B13632.22;42415 B13632.44;4271\
      1 B13632.23;42711 B13632.45;42849 B13632.24;43106 B13632.57;43227 B13632.29;43227 B13632\
      .58;43345 B13632.30;43408 B13632.48;43459 B13632.31;43459 B13632.49;43508 B13632.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11700 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (174437) 33554432, degreeTerms% "11700 1;11702 -\
    1;28987 -1;29610 -2;30288 -1;33910 -1;34340 -2;34668 -1;37521 -1;37766 -2;37840 -1;40603 -1;40\
    792 -2;40884 -1;41531 -1;41792 -2;41895 -1;42433 -1;42734 -2;42856 -1;43106 -1;43227 -2;43345 \
    -1;43408 -1;43459 -2;43508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11702 B13632.33;28987 B13632.69;29610 B13632.9;29610 B13632.65;30288 B13632.72;33910 B136\
      32.38;34340 B13632.11;34340 B13632.39;34668 B13632.12;37521 B13632.53;37766 B13632.13;37\
      766 B13632.54;37840 B13632.73;40603 B13632.40;40792 B13632.15;40792 B13632.41;40884 B136\
      32.16;41531 B13632.61;41792 B13632.25;41792 B13632.62;41895 B13632.75;42433 B13632.46;42\
      734 B13632.27;42734 B13632.47;42856 B13632.76;43106 B13632.57;43227 B13632.29;43227 B136\
      32.58;43345 B13632.30;43408 B13632.48;43459 B13632.31;43459 B13632.49;43508 B13632.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11700 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-576277) 67108864, degreeTerms% "11700 1;11701 \
    -1;35185 -1;35432 -2;35631 -1;35994 -1;36367 -2;36666 -1;41515 -1;41771 -2;41889 -1;42415 -1;4\
    2711 -2;42849 -1;41531 -1;41792 -2;41895 -1;42433 -1;42734 -2;42856 -1;43106 -1;43227 -2;4334\
    5 -1;43408 -1;43459 -2;43508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11701 B13632.33;35185 B13632.59;35432 B13632.17;35432 B13632.60;35631 B13632.18;35994 B13632.4\
    2;36367 B13632.74;36367 B13632.66;36666 B13632.20;41515 B13632.55;41771 B13632.21;41771 B13632\
    .56;41889 B13632.22;42415 B13632.44;42711 B13632.23;42711 B13632.45;42849 B13632.24;41531 B136\
    32.61;41792 B13632.25;41792 B13632.62;41895 B13632.75;42433 B13632.46;42734 B13632.27;42734 B1\
    3632.47;42856 B13632.76;43106 B13632.57;43227 B13632.29;43227 B13632.58;43345 B13632.30;43408 \
    B13632.48;43459 B13632.31;43459 B13632.49;43508 B13632.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11706 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (155535) 67108864, degreeTerms% "11706 1;11710 -\
    1;19867 -1;20795 -1;21366 -1;21513 -1;29589 -1;30279 -2;34319 -1;34660 -2;29608 -1;34339 -1;37\
    767 -1;37841 -1;40793 -1;40885 -1;35433 -1;35632 -1;36368 -1;36667 -1;41773 -1;41890 -2;42713 \
    -1;42850 -2;41790 -1;42732 -1;43228 -1;43346 -1;43460 -1;43509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11710 B13632.79;19867 B13632.1;20795 B13632.2;21366 B13632.70;21513 B13632.4;29589 B13632\
      .5;30279 B13632.71;34319 B13632.7;34660 B13632.8;29608 B13632.9;30279 B13632.80;34339 B1\
      3632.11;34660 B13632.81;37767 B13632.13;37841 B13632.73;40793 B13632.15;40885 B13632.16;\
      35433 B13632.17;35632 B13632.18;36368 B13632.74;36667 B13632.20;41773 B13632.21;41890 B1\
      3632.77;42713 B13632.23;42850 B13632.78;41790 B13632.25;41890 B13632.82;42732 B13632.27;\
      42850 B13632.83;43228 B13632.29;43346 B13632.30;43460 B13632.31;43509 B13632.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13680


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11706 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (155535) 67108864, degreeTerms% "11706 1;1171\
    0 -1;19867 -1;20795 -1;21366 -1;21513 -1;29608 -1;30279 -2;34339 -1;34660 -2;29589 -1;3431\
    9 -1;37767 -1;37841 -1;40793 -1;40885 -1;35433 -1;35632 -1;36368 -1;36667 -1;41790 -1;4189\
    0 -2;42732 -1;42850 -2;41773 -1;42713 -1;43228 -1;43346 -1;43460 -1;43509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11710 B13632.79;19867 B13632.1;20795 B13632.2;21366 B13632.70;21513 B13632.4;29589 B13632\
      .5;30279 B13632.71;34319 B13632.7;34660 B13632.8;29608 B13632.9;30279 B13632.80;34339 B1\
      3632.11;34660 B13632.81;37767 B13632.13;37841 B13632.73;40793 B13632.15;40885 B13632.16;\
      35433 B13632.17;35632 B13632.18;36368 B13632.74;36667 B13632.20;41773 B13632.21;41890 B1\
      3632.77;42713 B13632.23;42850 B13632.78;41790 B13632.25;41890 B13632.82;42732 B13632.27;\
      42850 B13632.83;43228 B13632.29;43346 B13632.30;43460 B13632.31;43509 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11706 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4735) 524288, degreeTerms% "11706 1;11709 -1;21\
    022 -1;21366 -2;21513 -1;33902 -2;34319 -2;34339 -2;34660 -2;40604 -1;40793 -2;40885 -1;35995 \
    -1;36368 -2;36667 -1;42417 -2;42713 -2;42732 -2;42850 -2;43409 -1;43460 -2;43509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11709 B13632.33;21022 B13632.34;21366 B13632.70;21366 B13632.84;21513 B13632.4;33902 B136\
      32.36;34319 B13632.7;34339 B13632.37;34660 B13632.8;33902 B13632.85;34339 B13632.11;3431\
      9 B13632.39;34660 B13632.81;40604 B13632.40;40793 B13632.15;40793 B13632.86;40885 B13632\
      .16;35995 B13632.42;36368 B13632.74;36368 B13632.87;36667 B13632.20;42417 B13632.44;4271\
      3 B13632.23;42732 B13632.45;42850 B13632.78;42417 B13632.88;42732 B13632.27;42713 B13632\
      .47;42850 B13632.83;43409 B13632.48;43460 B13632.31;43460 B13632.89;43509 B13632.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11706 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-384981) 33554432, degreeTerms% "11706 1;11708 -\
    1;28971 -1;29589 -1;29608 -1;30279 -1;33902 -1;34319 -1;34339 -1;34660 -1;37522 -1;37767 -2;37\
    841 -1;40604 -1;40793 -2;40885 -1;41517 -1;41773 -1;41790 -1;41890 -1;42417 -1;42713 -1;42732 \
    -1;42850 -1;43107 -1;43228 -2;43346 -1;43409 -1;43460 -2;43509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11708 B13632.79;28971 B13632.51;29589 B13632.5;29608 B13632.52;30279 B13632.71;33902 B136\
      32.36;34319 B13632.7;34339 B13632.37;34660 B13632.8;37522 B13632.53;37767 B13632.13;3776\
      7 B13632.90;37841 B13632.73;40604 B13632.40;40793 B13632.15;40793 B13632.86;40885 B13632\
      .16;41517 B13632.55;41773 B13632.21;41790 B13632.56;41890 B13632.77;42417 B13632.44;4271\
      3 B13632.23;42732 B13632.45;42850 B13632.78;43107 B13632.57;43228 B13632.29;43228 B13632\
      .91;43346 B13632.30;43409 B13632.48;43460 B13632.31;43460 B13632.89;43509 B13632.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11706 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-384981) 33554432, degreeTerms% "11706 1;11708 -\
    1;28971 -1;29608 -1;29589 -1;30279 -1;33902 -1;34339 -1;34319 -1;34660 -1;37522 -1;37767 -2;37\
    841 -1;40604 -1;40793 -2;40885 -1;41517 -1;41790 -1;41773 -1;41890 -1;42417 -1;42732 -1;42713 \
    -1;42850 -1;43107 -1;43228 -2;43346 -1;43409 -1;43460 -2;43509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11708 B13632.79;28971 B13632.51;29589 B13632.5;29608 B13632.52;30279 B13632.71;33902 B136\
      32.36;34319 B13632.7;34339 B13632.37;34660 B13632.8;37522 B13632.53;37767 B13632.13;3776\
      7 B13632.90;37841 B13632.73;40604 B13632.40;40793 B13632.15;40793 B13632.86;40885 B13632\
      .16;41517 B13632.55;41773 B13632.21;41790 B13632.56;41890 B13632.77;42417 B13632.44;4271\
      3 B13632.23;42732 B13632.45;42850 B13632.78;43107 B13632.57;43228 B13632.29;43228 B13632\
      .91;43346 B13632.30;43409 B13632.48;43460 B13632.31;43460 B13632.89;43509 B13632.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11706 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-44501) 2097152, degreeTerms% "11706 1;11707 -1;\
    35186 -1;35433 -2;35632 -1;35995 -1;36368 -2;36667 -1;41517 -2;41773 -2;41790 -2;41890 -2;4241\
    7 -2;42713 -2;42732 -2;42850 -2;43107 -1;43228 -2;43346 -1;43409 -1;43460 -2;43509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11707 B13632.33;35186 B13632.59;35433 B13632.17;35433 B13632.92;35632 B13632.18;35995 B13632.4\
    2;36368 B13632.74;36368 B13632.87;36667 B13632.20;41517 B13632.55;41773 B13632.21;41790 B13632\
    .56;41890 B13632.77;42417 B13632.44;42713 B13632.23;42732 B13632.45;42850 B13632.78;41517 B136\
    32.93;41790 B13632.25;41773 B13632.62;41890 B13632.82;42417 B13632.88;42732 B13632.27;42713 B1\
    3632.47;42850 B13632.83;43107 B13632.57;43228 B13632.29;43228 B13632.91;43346 B13632.30;43409 \
    B13632.48;43460 B13632.31;43460 B13632.89;43509 B13632.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11711 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-345045) 16777216, degreeTerms% "11711 1;11717 -\
    1;19868 -1;20796 -1;21367 -1;21514 -1;29590 -1;30281 -1;34320 -1;34661 -1;29611 -1;30290 -1;34\
    341 -1;34669 -1;37769 -1;37843 -1;40794 -1;40886 -1;35431 -1;35626 -1;36366 -1;36660 -1;41772 \
    -1;41890 -1;42712 -1;42850 -1;41791 -1;41896 -1;42733 -1;42857 -1;43229 -1;43347 -1;43461 -1;4\
    3510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11717 B13632.33;19868 B13632.1;20796 B13632.2;21367 B13632.70;21514 B13632.4;29590 B13632\
      .5;30281 B13632.71;34320 B13632.7;34661 B13632.8;29611 B13632.9;30290 B13632.72;34341 B1\
      3632.11;34669 B13632.12;37769 B13632.13;37843 B13632.73;40794 B13632.15;40886 B13632.16;\
      35431 B13632.17;35626 B13632.94;36366 B13632.74;36660 B13632.95;41772 B13632.21;41890 B1\
      3632.22;42712 B13632.23;42850 B13632.24;41791 B13632.25;41896 B13632.75;42733 B13632.27;\
      42857 B13632.76;43229 B13632.29;43347 B13632.30;43461 B13632.31;43510 B13632.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11711 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-982441) 33554432, degreeTerms% "11711 1;11716 -\
    1;19874 -1;20796 -1;21373 -1;21514 -1;29625 -1;30281 -1;34348 -1;34661 -1;29627 -1;30290 -1;34\
    349 -1;34669 -1;37790 -1;37843 -1;40802 -1;40886 -1;35418 -1;35626 -1;36361 -1;36660 -1;41781 \
    -1;41890 -1;42722 -1;42850 -1;41783 -1;41896 -1;42724 -1;42857 -1;43237 -1;43347 -1;43466 -1;4\
    3510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11716 B13632.33;19874 B13632.63;20796 B13632.2;21373 B13632.35;21514 B13632.4;29625 B1363\
      2.52;30281 B13632.71;34348 B13632.37;34661 B13632.8;29627 B13632.65;30290 B13632.72;3434\
      9 B13632.39;34669 B13632.12;37790 B13632.54;37843 B13632.73;40802 B13632.41;40886 B13632\
      .16;35418 B13632.60;35626 B13632.94;36361 B13632.43;36660 B13632.95;41781 B13632.56;4189\
      0 B13632.22;42722 B13632.45;42850 B13632.24;41783 B13632.62;41896 B13632.75;42724 B13632\
      .47;42857 B13632.76;43237 B13632.58;43347 B13632.30;43466 B13632.49;43510 B13632.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11711 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-470575) 16777216, degreeTerms% "11711 1;11715 -\
    1;21023 -1;21367 -1;21373 -1;21514 -1;33903 -1;34320 -1;34348 -1;34661 -1;33911 -1;34341 -1;34\
    349 -1;34669 -1;40605 -1;40794 -1;40802 -1;40886 -1;35990 -1;36366 -1;36361 -1;36660 -1;42416 \
    -1;42712 -1;42722 -1;42850 -1;42426 -1;42733 -1;42724 -1;42857 -1;43410 -1;43461 -1;43466 -1;4\
    3510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11715 B13632.33;21023 B13632.34;21367 B13632.70;21373 B13632.35;21514 B13632.4;33903 B136\
      32.36;34320 B13632.7;34348 B13632.37;34661 B13632.8;33911 B13632.38;34341 B13632.11;3434\
      9 B13632.39;34669 B13632.12;40605 B13632.40;40794 B13632.15;40802 B13632.41;40886 B13632\
      .16;35990 B13632.96;36366 B13632.74;36361 B13632.43;36660 B13632.95;42416 B13632.44;4271\
      2 B13632.23;42722 B13632.45;42850 B13632.24;42426 B13632.88;42733 B13632.27;42724 B13632\
      .47;42857 B13632.76;43410 B13632.48;43461 B13632.31;43466 B13632.49;43510 B13632.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11711 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1381747) 67108864, degreeTerms% "11711 1;11\
    714 -1;28972 -1;29590 -1;29625 -1;30281 -1;33903 -1;34320 -1;34348 -1;34661 -1;37524 -1;37\
    769 -1;37790 -1;37843 -1;40605 -1;40794 -1;40802 -1;40886 -1;41516 -1;41772 -1;41781 -1;41\
    890 -1;42416 -1;42712 -1;42722 -1;42850 -1;43108 -1;43229 -1;43237 -1;43347 -1;43410 -1;43\
    461 -1;43466 -1;43510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11714 B13632.33;28972 B13632.51;29590 B13632.5;29625 B13632.52;30281 B13632.71;33903 B136\
      32.36;34320 B13632.7;34348 B13632.37;34661 B13632.8;37524 B13632.53;37769 B13632.13;3779\
      0 B13632.54;37843 B13632.73;40605 B13632.40;40794 B13632.15;40802 B13632.41;40886 B13632\
      .16;41516 B13632.55;41772 B13632.21;41781 B13632.56;41890 B13632.22;42416 B13632.44;4271\
      2 B13632.23;42722 B13632.45;42850 B13632.24;43108 B13632.57;43229 B13632.29;43237 B13632\
      .58;43347 B13632.30;43410 B13632.48;43461 B13632.31;43466 B13632.49;43510 B13632.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11711 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-639825) 33554432, degreeTerms% "11711 1;11713 -\
    1;28988 -1;29611 -1;29627 -1;30290 -1;33911 -1;34341 -1;34349 -1;34669 -1;37524 -1;37769 -1;37\
    790 -1;37843 -1;40605 -1;40794 -1;40802 -1;40886 -1;41525 -1;41791 -1;41783 -1;41896 -1;42426 \
    -1;42733 -1;42724 -1;42857 -1;43108 -1;43229 -1;43237 -1;43347 -1;43410 -1;43461 -1;43466 -1;4\
    3510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11713 B13632.33;28988 B13632.69;29611 B13632.9;29627 B13632.65;30290 B13632.72;33911 B136\
      32.38;34341 B13632.11;34349 B13632.39;34669 B13632.12;37524 B13632.53;37769 B13632.13;37\
      790 B13632.54;37843 B13632.73;40605 B13632.40;40794 B13632.15;40802 B13632.41;40886 B136\
      32.16;41525 B13632.93;41791 B13632.25;41783 B13632.62;41896 B13632.75;42426 B13632.88;42\
      733 B13632.27;42724 B13632.47;42857 B13632.76;43108 B13632.57;43229 B13632.29;43237 B136\
      32.58;43347 B13632.30;43410 B13632.48;43461 B13632.31;43466 B13632.49;43510 B13632.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11711 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1233287) 67108864, degreeTerms% "11711 1;1\
    1712 -1;35180 -1;35431 -1;35418 -1;35626 -1;35990 -1;36366 -1;36361 -1;36660 -1;41516 -1;4\
    1772 -1;41781 -1;41890 -1;42416 -1;42712 -1;42722 -1;42850 -1;41525 -1;41791 -1;41783 -1;4\
    1896 -1;42426 -1;42733 -1;42724 -1;42857 -1;43108 -1;43229 -1;43237 -1;43347 -1;43410 -1;4\
    3461 -1;43466 -1;43510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11712 B13632.33;35180 B13632.97;35431 B13632.17;35418 B13632.60;35626 B13632.94;35990 B13632.9\
    6;36366 B13632.74;36361 B13632.43;36660 B13632.95;41516 B13632.55;41772 B13632.21;41781 B13632\
    .56;41890 B13632.22;42416 B13632.44;42712 B13632.23;42722 B13632.45;42850 B13632.24;41525 B136\
    32.93;41791 B13632.25;41783 B13632.62;41896 B13632.75;42426 B13632.88;42733 B13632.27;42724 B1\
    3632.47;42857 B13632.76;43108 B13632.57;43229 B13632.29;43237 B13632.58;43347 B13632.30;43410 \
    B13632.48;43461 B13632.31;43466 B13632.49;43510 B13632.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11718 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2068909) 67108864, degreeTerms% "11718 1;1\
    1724 -1;19869 -1;20797 -1;21365 -1;21515 -1;29591 -1;30282 -1;34321 -1;34662 -1;29614 -1;3\
    0293 -1;34344 -1;34671 -1;37770 -1;37844 -1;40796 -1;40888 -1;35434 -1;35633 -1;36367 -1;3\
    6669 -1;41774 -1;41891 -1;42715 -1;42852 -1;41794 -1;41900 -1;42737 -1;42862 -1;43233 -1;4\
    3351 -1;43462 -1;43511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11724 B13632.33;19869 B13632.1;20797 B13632.2;21365 B13632.3;21515 B13632.4;29591 B13632.5;302\
    82 B13632.71;34321 B13632.7;34662 B13632.8;29614 B13632.9;30293 B13632.72;34344 B13632.11;3467\
    1 B13632.12;37770 B13632.13;37844 B13632.73;40796 B13632.15;40888 B13632.16;35434 B13632.17;35\
    633 B13632.18;36367 B13632.19;36669 B13632.20;41774 B13632.21;41891 B13632.22;42715 B13632.23;\
    42852 B13632.24;41794 B13632.25;41900 B13632.75;42737 B13632.27;42862 B13632.76;43233 B13632.2\
    9;43351 B13632.30;43462 B13632.31;43511 B13632.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11718 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1695877) 67108864, degreeTerms% "11718 1;1\
    1723 -1;19889 -1;20797 -1;21381 -1;21515 -1;29636 -1;30282 -1;34366 -1;34662 -1;29649 -1;3\
    0293 -1;34374 -1;34671 -1;37799 -1;37844 -1;40817 -1;40888 -1;35448 -1;35633 -1;36381 -1;3\
    6669 -1;41808 -1;41891 -1;42753 -1;42852 -1;41820 -1;41900 -1;42767 -1;42862 -1;43254 -1;4\
    3351 -1;43482 -1;43511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11723 B13632.33;19889 B13632.63;20797 B13632.2;21381 B13632.64;21515 B13632.4;29636 B1363\
      2.52;30282 B13632.71;34366 B13632.37;34662 B13632.8;29649 B13632.65;30293 B13632.72;3437\
      4 B13632.39;34671 B13632.12;37799 B13632.54;37844 B13632.73;40817 B13632.41;40888 B13632\
      .16;35448 B13632.60;35633 B13632.18;36381 B13632.66;36669 B13632.20;41808 B13632.56;4189\
      1 B13632.22;42753 B13632.45;42852 B13632.24;41820 B13632.62;41900 B13632.75;42767 B13632\
      .47;42862 B13632.76;43254 B13632.58;43351 B13632.30;43482 B13632.49;43511 B13632.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11718 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-700267) 33554432, degreeTerms% "11718 1;11\
    722 -1;21008 -1;21365 -1;21381 -1;21515 -1;33904 -1;34321 -1;34366 -1;34662 -1;33914 -1;34\
    344 -1;34374 -1;34671 -1;40607 -1;40796 -1;40817 -1;40888 -1;35980 -1;36367 -1;36381 -1;36\
    669 -1;42419 -1;42715 -1;42753 -1;42852 -1;42436 -1;42737 -1;42767 -1;42862 -1;43415 -1;43\
    462 -1;43482 -1;43511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11722 B13632.33;21008 B13632.34;21365 B13632.3;21381 B13632.64;21515 B13632.4;33904 B13632.36;\
    34321 B13632.7;34366 B13632.37;34662 B13632.8;33914 B13632.38;34344 B13632.11;34374 B13632.39;\
    34671 B13632.12;40607 B13632.40;40796 B13632.15;40817 B13632.41;40888 B13632.16;35980 B13632.4\
    2;36367 B13632.19;36381 B13632.66;36669 B13632.20;42419 B13632.44;42715 B13632.23;42753 B13632\
    .45;42852 B13632.24;42436 B13632.46;42737 B13632.27;42767 B13632.47;42862 B13632.76;43415 B136\
    32.48;43462 B13632.31;43482 B13632.49;43511 B13632.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11718 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-89915) 4194304, degreeTerms% "11718 1;1172\
    1 -1;28973 -1;29591 -1;29636 -1;30282 -1;33904 -1;34321 -1;34366 -1;34662 -1;37525 -1;3777\
    0 -1;37799 -1;37844 -1;40607 -1;40796 -1;40817 -1;40888 -1;41518 -1;41774 -1;41808 -1;4189\
    1 -1;42419 -1;42715 -1;42753 -1;42852 -1;43112 -1;43233 -1;43254 -1;43351 -1;43415 -1;4346\
    2 -1;43482 -1;43511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11721 B13632.33;28973 B13632.51;29591 B13632.5;29636 B13632.52;30282 B13632.71;33904 B136\
      32.36;34321 B13632.7;34366 B13632.37;34662 B13632.8;37525 B13632.53;37770 B13632.13;3779\
      9 B13632.54;37844 B13632.73;40607 B13632.40;40796 B13632.15;40817 B13632.41;40888 B13632\
      .16;41518 B13632.55;41774 B13632.21;41808 B13632.56;41891 B13632.22;42419 B13632.44;4271\
      5 B13632.23;42753 B13632.45;42852 B13632.24;43112 B13632.57;43233 B13632.29;43254 B13632\
      .58;43351 B13632.30;43415 B13632.48;43462 B13632.31;43482 B13632.49;43511 B13632.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11718 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-51227) 2097152, degreeTerms% "11718 1;1172\
    0 -1;28991 -1;29614 -1;29649 -1;30293 -1;33914 -1;34344 -1;34374 -1;34671 -1;37525 -1;3777\
    0 -1;37799 -1;37844 -1;40607 -1;40796 -1;40817 -1;40888 -1;41533 -1;41794 -1;41820 -1;4190\
    0 -1;42436 -1;42737 -1;42767 -1;42862 -1;43112 -1;43233 -1;43254 -1;43351 -1;43415 -1;4346\
    2 -1;43482 -1;43511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11720 B13632.33;28991 B13632.69;29614 B13632.9;29649 B13632.65;30293 B13632.72;33914 B136\
      32.38;34344 B13632.11;34374 B13632.39;34671 B13632.12;37525 B13632.53;37770 B13632.13;37\
      799 B13632.54;37844 B13632.73;40607 B13632.40;40796 B13632.15;40817 B13632.41;40888 B136\
      32.16;41533 B13632.61;41794 B13632.25;41820 B13632.62;41900 B13632.75;42436 B13632.46;42\
      737 B13632.27;42767 B13632.47;42862 B13632.76;43112 B13632.57;43233 B13632.29;43254 B136\
      32.58;43351 B13632.30;43415 B13632.48;43462 B13632.31;43482 B13632.49;43511 B13632.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13680
end
end

/- ENReplay.Batches.Degree.B0214 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13696


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11718 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1316555) 67108864, degreeTerms% "11718 1;11\
    719 -1;35187 -1;35434 -1;35448 -1;35633 -1;35980 -1;36367 -1;36381 -1;36669 -1;41518 -1;41\
    774 -1;41808 -1;41891 -1;42419 -1;42715 -1;42753 -1;42852 -1;41533 -1;41794 -1;41820 -1;41\
    900 -1;42436 -1;42737 -1;42767 -1;42862 -1;43112 -1;43233 -1;43254 -1;43351 -1;43415 -1;43\
    462 -1;43482 -1;43511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11719 B13632.33;35187 B13632.59;35434 B13632.17;35448 B13632.60;35633 B13632.18;35980 B13632.4\
    2;36367 B13632.19;36381 B13632.66;36669 B13632.20;41518 B13632.55;41774 B13632.21;41808 B13632\
    .56;41891 B13632.22;42419 B13632.44;42715 B13632.23;42753 B13632.45;42852 B13632.24;41533 B136\
    32.61;41794 B13632.25;41820 B13632.62;41900 B13632.75;42436 B13632.46;42737 B13632.27;42767 B1\
    3632.47;42862 B13632.76;43112 B13632.57;43233 B13632.29;43254 B13632.58;43351 B13632.30;43415 \
    B13632.48;43462 B13632.31;43482 B13632.49;43511 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11725 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-33453) 8388608, degreeTerms% "11725 1;1173\
    1 -1;19870 -1;20798 -1;21366 -1;21516 -1;29593 -1;30284 -1;34323 -1;34664 -1;29612 -1;3029\
    1 -1;34342 -1;34670 -1;37772 -1;37845 -1;40797 -1;40889 -1;35435 -1;35634 -1;36368 -1;3667\
    0 -1;41775 -1;41892 -1;42716 -1;42853 -1;41793 -1;41899 -1;42736 -1;42861 -1;43234 -1;4335\
    2 -1;43463 -1;43512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11731 B13632.33;19870 B13632.1;20798 B13632.2;21366 B13632.3;21516 B13632.4;29593 B13632.5;302\
    84 B13632.71;34323 B13632.7;34664 B13632.8;29612 B13632.9;30291 B13632.72;34342 B13632.11;3467\
    0 B13632.12;37772 B13632.13;37845 B13632.73;40797 B13632.15;40889 B13632.16;35435 B13632.17;35\
    634 B13632.18;36368 B13632.19;36670 B13632.20;41775 B13632.21;41892 B13632.22;42716 B13632.23;\
    42853 B13632.24;41793 B13632.25;41899 B13632.75;42736 B13632.27;42861 B13632.76;43234 B13632.2\
    9;43352 B13632.30;43463 B13632.31;43512 B13632.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11725 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-583187) 67108864, degreeTerms% "11725 1;11730 -\
    1;19890 -1;20798 -1;21382 -1;21516 -1;29638 -1;30284 -1;34368 -1;34664 -1;29647 -1;30291 -1;34\
    372 -1;34670 -1;37801 -1;37845 -1;40818 -1;40889 -1;35449 -1;35634 -1;36382 -1;36670 -1;41809 \
    -1;41892 -1;42754 -1;42853 -1;41819 -1;41899 -1;42766 -1;42861 -1;43255 -1;43352 -1;43483 -1;4\
    3512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11730 B13632.33;19890 B13632.63;20798 B13632.2;21382 B13632.64;21516 B13632.4;29638 B1363\
      2.52;30284 B13632.71;34368 B13632.37;34664 B13632.8;29647 B13632.65;30291 B13632.72;3437\
      2 B13632.39;34670 B13632.12;37801 B13632.54;37845 B13632.73;40818 B13632.41;40889 B13632\
      .16;35449 B13632.60;35634 B13632.18;36382 B13632.66;36670 B13632.20;41809 B13632.56;4189\
      2 B13632.22;42754 B13632.45;42853 B13632.24;41819 B13632.62;41899 B13632.75;42766 B13632\
      .47;42861 B13632.76;43255 B13632.58;43352 B13632.30;43483 B13632.49;43512 B13632.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11725 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-120395) 16777216, degreeTerms% "11725 1;11729 -\
    1;21009 -1;21366 -1;21382 -1;21516 -1;33906 -1;34323 -1;34368 -1;34664 -1;33912 -1;34342 -1;34\
    372 -1;34670 -1;40608 -1;40797 -1;40818 -1;40889 -1;35981 -1;36368 -1;36382 -1;36670 -1;42420 \
    -1;42716 -1;42754 -1;42853 -1;42435 -1;42736 -1;42766 -1;42861 -1;43416 -1;43463 -1;43483 -1;4\
    3512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11729 B13632.33;21009 B13632.98;21366 B13632.3;21382 B13632.64;21516 B13632.4;33906 B13632.36;\
    34323 B13632.7;34368 B13632.37;34664 B13632.8;33912 B13632.38;34342 B13632.11;34372 B13632.39;\
    34670 B13632.12;40608 B13632.40;40797 B13632.15;40818 B13632.41;40889 B13632.16;35981 B13632.9\
    9;36368 B13632.19;36382 B13632.66;36670 B13632.20;42420 B13632.44;42716 B13632.23;42754 B13632\
    .45;42853 B13632.24;42435 B13632.46;42736 B13632.27;42766 B13632.47;42861 B13632.76;43416 B136\
    32.48;43463 B13632.31;43483 B13632.49;43512 B13632.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11725 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (24199) 16777216, degreeTerms% "11725 1;1172\
    8 -1;28975 -1;29593 -1;29638 -1;30284 -1;33906 -1;34323 -1;34368 -1;34664 -1;37527 -1;3777\
    2 -1;37801 -1;37845 -1;40608 -1;40797 -1;40818 -1;40889 -1;41519 -1;41775 -1;41809 -1;4189\
    2 -1;42420 -1;42716 -1;42754 -1;42853 -1;43113 -1;43234 -1;43255 -1;43352 -1;43416 -1;4346\
    3 -1;43483 -1;43512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11728 B13632.33;28975 B13632.51;29593 B13632.5;29638 B13632.52;30284 B13632.71;33906 B136\
      32.36;34323 B13632.7;34368 B13632.37;34664 B13632.8;37527 B13632.53;37772 B13632.13;3780\
      1 B13632.54;37845 B13632.73;40608 B13632.40;40797 B13632.15;40818 B13632.41;40889 B13632\
      .16;41519 B13632.55;41775 B13632.21;41809 B13632.56;41892 B13632.22;42420 B13632.44;4271\
      6 B13632.23;42754 B13632.45;42853 B13632.24;43113 B13632.57;43234 B13632.29;43255 B13632\
      .58;43352 B13632.30;43416 B13632.48;43463 B13632.31;43483 B13632.49;43512 B13632.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11725 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-79833) 8388608, degreeTerms% "11725 1;1172\
    7 -1;28989 -1;29612 -1;29647 -1;30291 -1;33912 -1;34342 -1;34372 -1;34670 -1;37527 -1;3777\
    2 -1;37801 -1;37845 -1;40608 -1;40797 -1;40818 -1;40889 -1;41532 -1;41793 -1;41819 -1;4189\
    9 -1;42435 -1;42736 -1;42766 -1;42861 -1;43113 -1;43234 -1;43255 -1;43352 -1;43416 -1;4346\
    3 -1;43483 -1;43512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11727 B13632.33;28989 B13632.69;29612 B13632.9;29647 B13632.65;30291 B13632.72;33912 B136\
      32.38;34342 B13632.11;34372 B13632.39;34670 B13632.12;37527 B13632.53;37772 B13632.13;37\
      801 B13632.54;37845 B13632.73;40608 B13632.40;40797 B13632.15;40818 B13632.41;40889 B136\
      32.16;41532 B13632.61;41793 B13632.25;41819 B13632.62;41899 B13632.75;42435 B13632.46;42\
      736 B13632.27;42766 B13632.47;42861 B13632.76;43113 B13632.57;43234 B13632.29;43255 B136\
      32.58;43352 B13632.30;43416 B13632.48;43463 B13632.31;43483 B13632.49;43512 B13632.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11725 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-16251) 16777216, degreeTerms% "11725 1;1172\
    6 -1;35188 -1;35435 -1;35449 -1;35634 -1;35981 -1;36368 -1;36382 -1;36670 -1;41519 -1;4177\
    5 -1;41809 -1;41892 -1;42420 -1;42716 -1;42754 -1;42853 -1;41532 -1;41793 -1;41819 -1;4189\
    9 -1;42435 -1;42736 -1;42766 -1;42861 -1;43113 -1;43234 -1;43255 -1;43352 -1;43416 -1;4346\
    3 -1;43483 -1;43512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11726 B13632.33;35188 B13632.59;35435 B13632.17;35449 B13632.60;35634 B13632.18;35981 B13632.9\
    9;36368 B13632.19;36382 B13632.66;36670 B13632.20;41519 B13632.55;41775 B13632.21;41809 B13632\
    .56;41892 B13632.22;42420 B13632.44;42716 B13632.23;42754 B13632.45;42853 B13632.24;41532 B136\
    32.61;41793 B13632.25;41819 B13632.62;41899 B13632.75;42435 B13632.46;42736 B13632.27;42766 B1\
    3632.47;42861 B13632.76;43113 B13632.57;43234 B13632.29;43255 B13632.58;43352 B13632.30;43416 \
    B13632.48;43463 B13632.31;43483 B13632.49;43512 B13632.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11732 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2015291) 67108864, degreeTerms% "11732 1;11737 \
    -1;19871 -1;20799 -1;21368 -1;21517 -1;29624 -2;30294 -2;34346 -2;34673 -2;37789 -1;37846 -1;4\
    0800 -1;40890 -1;35413 -1;35621 -1;36354 -1;36657 -1;41778 -2;41893 -2;42719 -2;42854 -2;4323\
    5 -1;43353 -1;43464 -1;43513 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11737 B13632.33;19871 B13632.1;20799 B13632.2;21368 B13632.3;21517 B13632.4;29624 B13632.5;302\
    94 B13632.6;34346 B13632.7;34673 B13632.8;29624 B13632.9;30294 B13632.10;34346 B13632.11;3467\
    3 B13632.12;37789 B13632.13;37846 B13632.73;40800 B13632.15;40890 B13632.16;35413 B13632.17;35\
    621 B13632.18;36354 B13632.19;36657 B13632.20;41778 B13632.21;41893 B13632.22;42719 B13632.23;\
    42854 B13632.24;41778 B13632.25;41893 B13632.26;42719 B13632.27;42854 B13632.28;43235 B13632.2\
    9;43353 B13632.30;43464 B13632.31;43513 B13632.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11732 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-590211) 16777216, degreeTerms% "11732 1;11736 -\
    1;19891 -1;20799 -1;21384 -1;21517 -1;29650 -2;30294 -2;34376 -2;34673 -2;37807 -1;37846 -1;40\
    821 -1;40890 -1;35442 -1;35621 -1;36374 -1;36657 -1;41812 -2;41893 -2;42757 -2;42854 -2;43256 \
    -1;43353 -1;43484 -1;43513 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11736 B13632.33;19891 B13632.63;20799 B13632.2;21384 B13632.64;21517 B13632.4;29650 B13632.52;\
    30294 B13632.6;34376 B13632.37;34673 B13632.8;29650 B13632.65;30294 B13632.10;34376 B13632.39;\
    34673 B13632.12;37807 B13632.54;37846 B13632.73;40821 B13632.41;40890 B13632.16;35442 B13632.6\
    0;35621 B13632.18;36374 B13632.66;36657 B13632.20;41812 B13632.56;41893 B13632.22;42757 B13632\
    .45;42854 B13632.24;41812 B13632.62;41893 B13632.26;42757 B13632.47;42854 B13632.28;43256 B136\
    32.58;43353 B13632.30;43484 B13632.49;43513 B13632.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11732 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-947847) 33554432, degreeTerms% "11732 1;11735 -\
    1;21024 -1;21368 -1;21384 -1;21517 -1;33916 -2;34346 -2;34376 -2;34673 -2;40611 -1;40800 -1;40\
    821 -1;40890 -1;35987 -1;36354 -1;36374 -1;36657 -1;42423 -2;42719 -2;42757 -2;42854 -2;43417 \
    -1;43464 -1;43484 -1;43513 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11735 B13632.33;21024 B13632.34;21368 B13632.3;21384 B13632.64;21517 B13632.4;33916 B13632.36;\
    34346 B13632.7;34376 B13632.37;34673 B13632.8;33916 B13632.38;34346 B13632.11;34376 B13632.39;\
    34673 B13632.12;40611 B13632.40;40800 B13632.15;40821 B13632.41;40890 B13632.16;35987 B13632.4\
    2;36354 B13632.19;36374 B13632.66;36657 B13632.20;42423 B13632.44;42719 B13632.23;42757 B13632\
    .45;42854 B13632.24;42423 B13632.46;42719 B13632.27;42757 B13632.47;42854 B13632.28;43417 B136\
    32.48;43464 B13632.31;43484 B13632.49;43513 B13632.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11732 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-371423) 16777216, degreeTerms% "11732 1;11\
    734 -1;28992 -1;29624 -1;29650 -1;30294 -1;33916 -1;34346 -1;34376 -1;34673 -1;37535 -1;37\
    789 -1;37807 -1;37846 -1;40611 -1;40800 -1;40821 -1;40890 -1;41522 -1;41778 -1;41812 -1;41\
    893 -1;42423 -1;42719 -1;42757 -1;42854 -1;43114 -1;43235 -1;43256 -1;43353 -1;43417 -1;43\
    464 -1;43484 -1;43513 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11734 B13632.50;28992 B13632.51;29624 B13632.5;29650 B13632.52;30294 B13632.6;33916 B13632.36;\
    34346 B13632.7;34376 B13632.37;34673 B13632.8;37535 B13632.53;37789 B13632.13;37807 B13632.54;\
    37846 B13632.73;40611 B13632.40;40800 B13632.15;40821 B13632.41;40890 B13632.16;41522 B13632.5\
    5;41778 B13632.21;41812 B13632.56;41893 B13632.22;42423 B13632.44;42719 B13632.23;42757 B13632\
    .45;42854 B13632.24;43114 B13632.57;43235 B13632.29;43256 B13632.58;43353 B13632.30;43417 B136\
    32.48;43464 B13632.31;43484 B13632.49;43513 B13632.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-371423) 16777216, degreeTerms% "11732 1;11\
    734 -1;28992 -1;29624 -1;29650 -1;30294 -1;33916 -1;34346 -1;34376 -1;34673 -1;37535 -1;37\
    789 -1;37807 -1;37846 -1;40611 -1;40800 -1;40821 -1;40890 -1;41522 -1;41778 -1;41812 -1;41\
    893 -1;42423 -1;42719 -1;42757 -1;42854 -1;43114 -1;43235 -1;43256 -1;43353 -1;43417 -1;43\
    464 -1;43484 -1;43513 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11732 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1900011) 67108864, degreeTerms% "11732 1;1\
    1733 -1;35177 -1;35413 -1;35442 -1;35621 -1;35987 -1;36354 -1;36374 -1;36657 -1;41522 -2;4\
    1778 -2;41812 -2;41893 -2;42423 -2;42719 -2;42757 -2;42854 -2;43114 -1;43235 -1;43256 -1;4\
    3353 -1;43417 -1;43464 -1;43484 -1;43513 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11733 B13632.33;35177 B13632.59;35413 B13632.17;35442 B13632.60;35621 B13632.18;35987 B13632.4\
    2;36354 B13632.19;36374 B13632.66;36657 B13632.20;41522 B13632.55;41778 B13632.21;41812 B13632\
    .56;41893 B13632.22;42423 B13632.44;42719 B13632.23;42757 B13632.45;42854 B13632.24;41522 B136\
    32.61;41778 B13632.25;41812 B13632.62;41893 B13632.26;42423 B13632.46;42719 B13632.27;42757 B1\
    3632.47;42854 B13632.28;43114 B13632.57;43235 B13632.29;43256 B13632.58;43353 B13632.30;43417 \
    B13632.48;43464 B13632.31;43484 B13632.49;43513 B13632.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11738 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-36261) 16777216, degreeTerms% "11738 1;11742 -\
    1;19875 -1;20801 -1;21374 -1;21518 -1;29628 -2;30295 -2;34350 -2;34674 -2;37792 -1;37847 -1;40\
    803 -1;40891 -1;35417 -1;35624 -1;36360 -1;36659 -1;41782 -2;41895 -2;42723 -2;42856 -2;43238 \
    -1;43354 -1;43467 -1;43514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11742 B13632.0;19875 B13632.1;20801 B13632.2;21374 B13632.3;21518 B13632.4;29628 B13632.5;3029\
    5 B13632.6;34350 B13632.7;34674 B13632.8;29628 B13632.9;30295 B13632.10;34350 B13632.11;34674 \
    B13632.12;37792 B13632.13;37847 B13632.73;40803 B13632.15;40891 B13632.16;35417 B13632.17;3562\
    4 B13632.18;36360 B13632.19;36659 B13632.20;41782 B13632.21;41895 B13632.22;42723 B13632.23;42\
    856 B13632.24;41782 B13632.25;41895 B13632.26;42723 B13632.27;42856 B13632.28;43238 B13632.29;\
    43354 B13632.30;43467 B13632.31;43514 B13632.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-36261) 16777216, degreeTerms% "11738 1;11742 -\
    1;19875 -1;20801 -1;21374 -1;21518 -1;29628 -2;30295 -2;34350 -2;34674 -2;37792 -1;37847 -1;40\
    803 -1;40891 -1;35417 -1;35624 -1;36360 -1;36659 -1;41782 -2;41895 -2;42723 -2;42856 -2;43238 \
    -1;43354 -1;43467 -1;43514 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11738 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-771603) 33554432, degreeTerms% "11738 1;11741 \
    -1;21025 -1;21374 -2;21518 -1;33917 -2;34350 -4;34674 -2;40612 -1;40803 -2;40891 -1;35989 -1;3\
    6360 -2;36659 -1;42425 -2;42723 -4;42856 -2;43418 -1;43467 -2;43514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11741 B13632.33;21025 B13632.34;21374 B13632.3;21374 B13632.35;21518 B13632.4;33917 B13632.36;\
    34350 B13632.7;34350 B13632.37;34674 B13632.8;33917 B13632.38;34350 B13632.11;34350 B13632.39;\
    34674 B13632.12;40612 B13632.40;40803 B13632.15;40803 B13632.41;40891 B13632.16;35989 B13632.4\
    2;36360 B13632.19;36360 B13632.43;36659 B13632.20;42425 B13632.44;42723 B13632.23;42723 B13632\
    .45;42856 B13632.24;42425 B13632.46;42723 B13632.27;42723 B13632.47;42856 B13632.28;43418 B136\
    32.48;43467 B13632.31;43467 B13632.49;43514 B13632.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13712


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11738 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-521901) 67108864, degreeTerms% "11738 1;11740 -\
    1;28993 -1;29628 -2;30295 -1;33917 -1;34350 -2;34674 -1;37536 -1;37792 -2;37847 -1;40612 -1;40\
    803 -2;40891 -1;41524 -1;41782 -2;41895 -1;42425 -1;42723 -2;42856 -1;43115 -1;43238 -2;43354 \
    -1;43418 -1;43467 -2;43514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11740 B13632.50;28993 B13632.51;29628 B13632.5;29628 B13632.52;30295 B13632.6;33917 B13632.36;\
    34350 B13632.7;34350 B13632.37;34674 B13632.8;37536 B13632.53;37792 B13632.13;37792 B13632.54;\
    37847 B13632.73;40612 B13632.40;40803 B13632.15;40803 B13632.41;40891 B13632.16;41524 B13632.5\
    5;41782 B13632.21;41782 B13632.56;41895 B13632.22;42425 B13632.44;42723 B13632.23;42723 B13632\
    .45;42856 B13632.24;43115 B13632.57;43238 B13632.29;43238 B13632.58;43354 B13632.30;43418 B136\
    32.48;43467 B13632.31;43467 B13632.49;43514 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-521901) 67108864, degreeTerms% "11738 1;11740 -\
    1;28993 -1;29628 -2;30295 -1;33917 -1;34350 -2;34674 -1;37536 -1;37792 -2;37847 -1;40612 -1;40\
    803 -2;40891 -1;41524 -1;41782 -2;41895 -1;42425 -1;42723 -2;42856 -1;43115 -1;43238 -2;43354 \
    -1;43418 -1;43467 -2;43514 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11738 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-775711) 67108864, degreeTerms% "11738 1;11739 -\
    1;35179 -1;35417 -2;35624 -1;35989 -1;36360 -2;36659 -1;41524 -2;41782 -4;41895 -2;42425 -2;42\
    723 -4;42856 -2;43115 -1;43238 -2;43354 -1;43418 -1;43467 -2;43514 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11739 B13632.33;35179 B13632.59;35417 B13632.17;35417 B13632.60;35624 B13632.18;35989 B13632.4\
    2;36360 B13632.19;36360 B13632.43;36659 B13632.20;41524 B13632.55;41782 B13632.21;41782 B13632\
    .56;41895 B13632.22;42425 B13632.44;42723 B13632.23;42723 B13632.45;42856 B13632.24;41524 B136\
    32.61;41782 B13632.25;41782 B13632.62;41895 B13632.26;42425 B13632.46;42723 B13632.27;42723 B1\
    3632.47;42856 B13632.28;43115 B13632.57;43238 B13632.29;43238 B13632.58;43354 B13632.30;43418 \
    B13632.48;43467 B13632.31;43467 B13632.49;43514 B13632.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11743 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-29647) 1048576, degreeTerms% "11743 1;1174\
    9 -1;19876 -1;20803 -1;21371 -1;21519 -1;29629 -1;30296 -1;34351 -1;34675 -1;29631 -1;3029\
    7 -1;34353 -1;34676 -1;37793 -1;37848 -1;40805 -1;40893 -1;35419 -1;35627 -1;36359 -1;3666\
    2 -1;41784 -1;41897 -1;42726 -1;42859 -1;41785 -1;41898 -1;42727 -1;42860 -1;43241 -1;4335\
    7 -1;43468 -1;43515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11749 B13632.33;19876 B13632.1;20803 B13632.2;21371 B13632.3;21519 B13632.4;29629 B13632.5;302\
    96 B13632.6;34351 B13632.7;34675 B13632.8;29631 B13632.9;30297 B13632.10;34353 B13632.11;3467\
    6 B13632.12;37793 B13632.13;37848 B13632.73;40805 B13632.15;40893 B13632.16;35419 B13632.17;35\
    627 B13632.18;36359 B13632.19;36662 B13632.20;41784 B13632.21;41897 B13632.22;42726 B13632.23;\
    42859 B13632.24;41785 B13632.25;41898 B13632.26;42727 B13632.27;42860 B13632.28;43241 B13632.2\
    9;43357 B13632.30;43468 B13632.31;43515 B13632.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11743 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-482427) 16777216, degreeTerms% "11743 1;11748 -\
    1;19892 -1;20803 -1;21383 -1;21519 -1;29651 -1;30296 -1;34377 -1;34675 -1;29653 -1;30297 -1;34\
    379 -1;34676 -1;37808 -1;37848 -1;40823 -1;40893 -1;35444 -1;35627 -1;36377 -1;36662 -1;41814 \
    -1;41897 -1;42760 -1;42859 -1;41815 -1;41898 -1;42761 -1;42860 -1;43259 -1;43357 -1;43486 -1;4\
    3515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11748 B13632.33;19892 B13632.63;20803 B13632.2;21383 B13632.35;21519 B13632.4;29651 B13632.52;\
    30296 B13632.6;34377 B13632.37;34675 B13632.8;29653 B13632.65;30297 B13632.10;34379 B13632.39;\
    34676 B13632.12;37808 B13632.54;37848 B13632.73;40823 B13632.41;40893 B13632.16;35444 B13632.6\
    0;35627 B13632.18;36377 B13632.66;36662 B13632.20;41814 B13632.56;41897 B13632.22;42760 B13632\
    .45;42859 B13632.24;41815 B13632.62;41898 B13632.26;42761 B13632.47;42860 B13632.28;43259 B136\
    32.58;43357 B13632.30;43486 B13632.49;43515 B13632.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11743 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1814307) 67108864, degreeTerms% "11743 1;11\
    747 -1;21010 -1;21371 -1;21383 -1;21519 -1;33918 -1;34351 -1;34377 -1;34675 -1;33920 -1;34\
    353 -1;34379 -1;34676 -1;40614 -1;40805 -1;40823 -1;40893 -1;35979 -1;36359 -1;36377 -1;36\
    662 -1;42428 -1;42726 -1;42760 -1;42859 -1;42429 -1;42727 -1;42761 -1;42860 -1;43422 -1;43\
    468 -1;43486 -1;43515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11747 B13632.33;21010 B13632.34;21371 B13632.3;21383 B13632.35;21519 B13632.4;33918 B13632.36;\
    34351 B13632.7;34377 B13632.37;34675 B13632.8;33920 B13632.38;34353 B13632.11;34379 B13632.39;\
    34676 B13632.12;40614 B13632.40;40805 B13632.15;40823 B13632.41;40893 B13632.16;35979 B13632.4\
    2;36359 B13632.19;36377 B13632.66;36662 B13632.20;42428 B13632.44;42726 B13632.23;42760 B13632\
    .45;42859 B13632.24;42429 B13632.46;42727 B13632.27;42761 B13632.47;42860 B13632.28;43422 B136\
    32.48;43468 B13632.31;43486 B13632.49;43515 B13632.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11743 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1468755) 67108864, degreeTerms% "11743 1;11\
    746 -1;28994 -1;29629 -1;29651 -1;30296 -1;33918 -1;34351 -1;34377 -1;34675 -1;37537 -1;37\
    793 -1;37808 -1;37848 -1;40614 -1;40805 -1;40823 -1;40893 -1;41526 -1;41784 -1;41814 -1;41\
    897 -1;42428 -1;42726 -1;42760 -1;42859 -1;43118 -1;43241 -1;43259 -1;43357 -1;43422 -1;43\
    468 -1;43486 -1;43515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11746 B13632.33;28994 B13632.51;29629 B13632.5;29651 B13632.52;30296 B13632.6;33918 B13632.36;\
    34351 B13632.7;34377 B13632.37;34675 B13632.8;37537 B13632.53;37793 B13632.13;37808 B13632.54;\
    37848 B13632.73;40614 B13632.40;40805 B13632.15;40823 B13632.41;40893 B13632.16;41526 B13632.5\
    5;41784 B13632.21;41814 B13632.56;41897 B13632.22;42428 B13632.44;42726 B13632.23;42760 B13632\
    .45;42859 B13632.24;43118 B13632.57;43241 B13632.29;43259 B13632.58;43357 B13632.30;43422 B136\
    32.48;43468 B13632.31;43486 B13632.49;43515 B13632.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11743 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1684873) 67108864, degreeTerms% "11743 1;11\
    745 -1;28996 -1;29631 -1;29653 -1;30297 -1;33920 -1;34353 -1;34379 -1;34676 -1;37537 -1;37\
    793 -1;37808 -1;37848 -1;40614 -1;40805 -1;40823 -1;40893 -1;41527 -1;41785 -1;41815 -1;41\
    898 -1;42429 -1;42727 -1;42761 -1;42860 -1;43118 -1;43241 -1;43259 -1;43357 -1;43422 -1;43\
    468 -1;43486 -1;43515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11745 B13632.33;28996 B13632.69;29631 B13632.9;29653 B13632.65;30297 B13632.10;33920 B136\
      32.38;34353 B13632.11;34379 B13632.39;34676 B13632.12;37537 B13632.53;37793 B13632.13;37\
      808 B13632.54;37848 B13632.73;40614 B13632.40;40805 B13632.15;40823 B13632.41;40893 B136\
      32.16;41527 B13632.61;41785 B13632.25;41815 B13632.62;41898 B13632.26;42429 B13632.46;42\
      727 B13632.27;42761 B13632.47;42860 B13632.28;43118 B13632.57;43241 B13632.29;43259 B136\
      32.58;43357 B13632.30;43422 B13632.48;43468 B13632.31;43486 B13632.49;43515 B13632.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11743 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-209565) 8388608, degreeTerms% "11743 1;1174\
    4 -1;35181 -1;35419 -1;35444 -1;35627 -1;35979 -1;36359 -1;36377 -1;36662 -1;41526 -1;4178\
    4 -1;41814 -1;41897 -1;42428 -1;42726 -1;42760 -1;42859 -1;41527 -1;41785 -1;41815 -1;4189\
    8 -1;42429 -1;42727 -1;42761 -1;42860 -1;43118 -1;43241 -1;43259 -1;43357 -1;43422 -1;4346\
    8 -1;43486 -1;43515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11744 B13632.33;35181 B13632.59;35419 B13632.17;35444 B13632.60;35627 B13632.18;35979 B13632.4\
    2;36359 B13632.19;36377 B13632.66;36662 B13632.20;41526 B13632.55;41784 B13632.21;41814 B13632\
    .56;41897 B13632.22;42428 B13632.44;42726 B13632.23;42760 B13632.45;42859 B13632.24;41527 B136\
    32.61;41785 B13632.25;41815 B13632.62;41898 B13632.26;42429 B13632.46;42727 B13632.27;42761 B1\
    3632.47;42860 B13632.28;43118 B13632.57;43241 B13632.29;43259 B13632.58;43357 B13632.30;43422 \
    B13632.48;43468 B13632.31;43486 B13632.49;43515 B13632.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11750 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (35247) 67108864, degreeTerms% "11750 1;1175\
    5 -1;19893 -1;20804 -1;21378 -1;21520 -1;29654 -1;30298 -1;34381 -1;34678 -1;29659 -1;3030\
    0 -1;34388 -1;34682 -1;37810 -1;37849 -1;40828 -1;40896 -1;35451 -1;35636 -1;36379 -1;3667\
    5 -1;41823 -1;41901 -1;42775 -1;42866 -1;41827 -1;41905 -1;42779 -1;42870 -1;43267 -1;4336\
    5 -1;43487 -1;43516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11755 B13632.0;19893 B13632.1;20804 B13632.2;21378 B13632.3;21520 B13632.4;29654 B13632.5;3029\
    8 B13632.6;34381 B13632.7;34678 B13632.8;29659 B13632.9;30300 B13632.10;34388 B13632.11;34682 \
    B13632.12;37810 B13632.13;37849 B13632.73;40828 B13632.15;40896 B13632.16;35451 B13632.17;3563\
    6 B13632.18;36379 B13632.19;36675 B13632.20;41823 B13632.21;41901 B13632.22;42775 B13632.23;42\
    866 B13632.24;41827 B13632.25;41905 B13632.26;42779 B13632.27;42870 B13632.28;43267 B13632.29;\
    43365 B13632.30;43487 B13632.31;43516 B13632.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (35247) 67108864, degreeTerms% "11750 1;1175\
    5 -1;19893 -1;20804 -1;21378 -1;21520 -1;29654 -1;30298 -1;34381 -1;34678 -1;29659 -1;3030\
    0 -1;34388 -1;34682 -1;37810 -1;37849 -1;40828 -1;40896 -1;35451 -1;35636 -1;36379 -1;3667\
    5 -1;41823 -1;41901 -1;42775 -1;42866 -1;41827 -1;41905 -1;42779 -1;42870 -1;43267 -1;4336\
    5 -1;43487 -1;43516 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11750 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (170013) 67108864, degreeTerms% "11750 1;11754 -\
    1;21004 -1;21378 -2;21520 -1;33922 -1;34381 -2;34678 -1;33929 -1;34388 -2;34682 -1;40619 -1;40\
    828 -2;40896 -1;35976 -1;36379 -2;36675 -1;42444 -1;42775 -2;42866 -1;42448 -1;42779 -2;42870 \
    -1;43434 -1;43487 -2;43516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11754 B13632.33;21004 B13632.34;21378 B13632.3;21378 B13632.35;21520 B13632.4;33922 B13632.36;\
    34381 B13632.7;34381 B13632.37;34678 B13632.8;33929 B13632.38;34388 B13632.11;34388 B13632.39;\
    34682 B13632.12;40619 B13632.40;40828 B13632.15;40828 B13632.41;40896 B13632.16;35976 B13632.4\
    2;36379 B13632.19;36379 B13632.43;36675 B13632.20;42444 B13632.44;42775 B13632.23;42775 B13632\
    .45;42866 B13632.24;42448 B13632.46;42779 B13632.27;42779 B13632.47;42870 B13632.28;43434 B136\
    32.48;43487 B13632.31;43487 B13632.49;43516 B13632.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11750 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-301451) 67108864, degreeTerms% "11750 1;11753 \
    -1;28997 -1;29654 -2;30298 -1;33922 -1;34381 -2;34678 -1;37539 -1;37810 -2;37849 -1;40619 -1;4\
    0828 -2;40896 -1;41536 -1;41823 -2;41901 -1;42444 -1;42775 -2;42866 -1;43126 -1;43267 -2;4336\
    5 -1;43434 -1;43487 -2;43516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11753 B13632.33;28997 B13632.51;29654 B13632.5;29654 B13632.52;30298 B13632.6;33922 B13632.36;\
    34381 B13632.7;34381 B13632.37;34678 B13632.8;37539 B13632.53;37810 B13632.13;37810 B13632.54;\
    37849 B13632.73;40619 B13632.40;40828 B13632.15;40828 B13632.41;40896 B13632.16;41536 B13632.5\
    5;41823 B13632.21;41823 B13632.56;41901 B13632.22;42444 B13632.44;42775 B13632.23;42775 B13632\
    .45;42866 B13632.24;43126 B13632.57;43267 B13632.29;43267 B13632.58;43365 B13632.30;43434 B136\
    32.48;43487 B13632.31;43487 B13632.49;43516 B13632.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11750 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (511) 16777216, degreeTerms% "11750 1;11752 \
    -1;29002 -1;29659 -2;30300 -1;33929 -1;34388 -2;34682 -1;37539 -1;37810 -2;37849 -1;40619 \
    -1;40828 -2;40896 -1;41540 -1;41827 -2;41905 -1;42448 -1;42779 -2;42870 -1;43126 -1;43267 \
    -2;43365 -1;43434 -1;43487 -2;43516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11752 B13632.33;29002 B13632.69;29659 B13632.9;29659 B13632.65;30300 B13632.10;33929 B136\
      32.38;34388 B13632.11;34388 B13632.39;34682 B13632.12;37539 B13632.53;37810 B13632.13;37\
      810 B13632.54;37849 B13632.73;40619 B13632.40;40828 B13632.15;40828 B13632.41;40896 B136\
      32.16;41540 B13632.61;41827 B13632.25;41827 B13632.62;41905 B13632.26;42448 B13632.46;42\
      779 B13632.27;42779 B13632.47;42870 B13632.28;43126 B13632.57;43267 B13632.29;43267 B136\
      32.58;43365 B13632.30;43434 B13632.48;43487 B13632.31;43487 B13632.49;43516 B13632.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11750 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (26999) 33554432, degreeTerms% "11750 1;1175\
    1 -1;35190 -1;35451 -2;35636 -1;35976 -1;36379 -2;36675 -1;41536 -1;41823 -2;41901 -1;4244\
    4 -1;42775 -2;42866 -1;41540 -1;41827 -2;41905 -1;42448 -1;42779 -2;42870 -1;43126 -1;4326\
    7 -2;43365 -1;43434 -1;43487 -2;43516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11751 B13632.33;35190 B13632.59;35451 B13632.17;35451 B13632.60;35636 B13632.18;35976 B13632.4\
    2;36379 B13632.19;36379 B13632.43;36675 B13632.20;41536 B13632.55;41823 B13632.21;41823 B13632\
    .56;41901 B13632.22;42444 B13632.44;42775 B13632.23;42775 B13632.45;42866 B13632.24;41540 B136\
    32.61;41827 B13632.25;41827 B13632.62;41905 B13632.26;42448 B13632.46;42779 B13632.27;42779 B1\
    3632.47;42870 B13632.28;43126 B13632.57;43267 B13632.29;43267 B13632.58;43365 B13632.30;43434 \
    B13632.48;43487 B13632.31;43487 B13632.49;43516 B13632.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11756 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-962929) 67108864, degreeTerms% "11756 1;11760 \
    -1;19894 -1;20805 -1;21379 -1;21521 -1;29656 -2;30299 -2;34383 -2;34680 -2;37812 -1;37850 -1;4\
    0829 -1;40897 -1;35452 -1;35637 -1;36380 -1;36676 -1;41824 -2;41902 -2;42776 -2;42867 -2;4326\
    8 -1;43366 -1;43488 -1;43517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11760 B13632.0;19894 B13632.1;20805 B13632.2;21379 B13632.3;21521 B13632.4;29656 B13632.5;3029\
    9 B13632.6;34383 B13632.7;34680 B13632.8;29656 B13632.9;30299 B13632.10;34383 B13632.11;34680 \
    B13632.12;37812 B13632.13;37850 B13632.14;40829 B13632.15;40897 B13632.16;35452 B13632.17;3563\
    7 B13632.18;36380 B13632.19;36676 B13632.20;41824 B13632.21;41902 B13632.22;42776 B13632.23;42\
    867 B13632.24;41824 B13632.25;41902 B13632.26;42776 B13632.27;42867 B13632.28;43268 B13632.29;\
    43366 B13632.30;43488 B13632.31;43517 B13632.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13728


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11756 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-962929) 67108864, degreeTerms% "11756 1;11760 -\
    1;19894 -1;20805 -1;21379 -1;21521 -1;29656 -2;30299 -2;34383 -2;34680 -2;37812 -1;37850 -1;40\
    829 -1;40897 -1;35452 -1;35637 -1;36380 -1;36676 -1;41824 -2;41902 -2;42776 -2;42867 -2;43268 \
    -1;43366 -1;43488 -1;43517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11760 B13632.0;19894 B13632.1;20805 B13632.2;21379 B13632.3;21521 B13632.4;29656 B13632.5;3029\
    9 B13632.6;34383 B13632.7;34680 B13632.8;29656 B13632.9;30299 B13632.10;34383 B13632.11;34680 \
    B13632.12;37812 B13632.13;37850 B13632.14;40829 B13632.15;40897 B13632.16;35452 B13632.17;3563\
    7 B13632.18;36380 B13632.19;36676 B13632.20;41824 B13632.21;41902 B13632.22;42776 B13632.23;42\
    867 B13632.24;41824 B13632.25;41902 B13632.26;42776 B13632.27;42867 B13632.28;43268 B13632.29;\
    43366 B13632.30;43488 B13632.31;43517 B13632.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11756 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1145481) 67108864, degreeTerms% "11756 1;11759 \
    -1;21005 -1;21379 -2;21521 -1;33924 -2;34383 -4;34680 -2;40620 -1;40829 -2;40897 -1;35977 -1;3\
    6380 -2;36676 -1;42445 -2;42776 -4;42867 -2;43435 -1;43488 -2;43517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11759 B13632.33;21005 B13632.34;21379 B13632.3;21379 B13632.35;21521 B13632.4;33924 B13632.36;\
    34383 B13632.7;34383 B13632.37;34680 B13632.8;33924 B13632.38;34383 B13632.11;34383 B13632.39;\
    34680 B13632.12;40620 B13632.40;40829 B13632.15;40829 B13632.41;40897 B13632.16;35977 B13632.4\
    2;36380 B13632.19;36380 B13632.43;36676 B13632.20;42445 B13632.44;42776 B13632.23;42776 B13632\
    .45;42867 B13632.24;42445 B13632.46;42776 B13632.27;42776 B13632.47;42867 B13632.28;43435 B136\
    32.48;43488 B13632.31;43488 B13632.49;43517 B13632.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11756 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-60869) 8388608, degreeTerms% "11756 1;1175\
    8 -1;28999 -1;29656 -2;30299 -1;33924 -1;34383 -2;34680 -1;37541 -1;37812 -2;37850 -1;4062\
    0 -1;40829 -2;40897 -1;41537 -1;41824 -2;41902 -1;42445 -1;42776 -2;42867 -1;43127 -1;4326\
    8 -2;43366 -1;43435 -1;43488 -2;43517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11758 B13632.50;28999 B13632.51;29656 B13632.5;29656 B13632.52;30299 B13632.6;33924 B13632.36;\
    34383 B13632.7;34383 B13632.37;34680 B13632.8;37541 B13632.53;37812 B13632.13;37812 B13632.54;\
    37850 B13632.14;40620 B13632.40;40829 B13632.15;40829 B13632.41;40897 B13632.16;41537 B13632.5\
    5;41824 B13632.21;41824 B13632.56;41902 B13632.22;42445 B13632.44;42776 B13632.23;42776 B13632\
    .45;42867 B13632.24;43127 B13632.57;43268 B13632.29;43268 B13632.58;43366 B13632.30;43435 B136\
    32.48;43488 B13632.31;43488 B13632.49;43517 B13632.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-60869) 8388608, degreeTerms% "11756 1;1175\
    8 -1;28999 -1;29656 -2;30299 -1;33924 -1;34383 -2;34680 -1;37541 -1;37812 -2;37850 -1;4062\
    0 -1;40829 -2;40897 -1;41537 -1;41824 -2;41902 -1;42445 -1;42776 -2;42867 -1;43127 -1;4326\
    8 -2;43366 -1;43435 -1;43488 -2;43517 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2047, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11756 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1485571) 67108864, degreeTerms% "11756 1;11757 \
    -1;35191 -1;35452 -2;35637 -1;35977 -1;36380 -2;36676 -1;41537 -2;41824 -4;41902 -2;42445 -2;4\
    2776 -4;42867 -2;43127 -1;43268 -2;43366 -1;43435 -1;43488 -2;43517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11757 B13632.33;35191 B13632.59;35452 B13632.17;35452 B13632.60;35637 B13632.18;35977 B13632.4\
    2;36380 B13632.19;36380 B13632.43;36676 B13632.20;41537 B13632.55;41824 B13632.21;41824 B13632\
    .56;41902 B13632.22;42445 B13632.44;42776 B13632.23;42776 B13632.45;42867 B13632.24;41537 B136\
    32.61;41824 B13632.25;41824 B13632.62;41902 B13632.26;42445 B13632.46;42776 B13632.27;42776 B1\
    3632.47;42867 B13632.28;43127 B13632.57;43268 B13632.29;43268 B13632.58;43366 B13632.30;43435 \
    B13632.48;43488 B13632.31;43488 B13632.49;43517 B13632.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask02047.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11761 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-181242991571855276552089696595439811)
    12144133315005644969679264602004652032, degreeTerms%
    "11761 1;11763 -1;20882 -1;21386 -2;21522 -1;35757 -1;36385 -4;36679 -2;35766 -2;36401 -4;3668\
    6 -2;43076 -4;43374 -4;36409 -1;43082 -2;43382 -1;43523 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11763 B13632.100;20882 B13632.101;21386 B13632.102;21386 B13632.103;21522 B13632.104;35757 B13\
    632.105;36385 B13632.106;36385 B13632.107;36679 B13632.108;35766 B13632.109;36401 B13632.110;3\
    6401 B13632.111;36686 B13632.112;36385 B13632.113;43076 B13632.114;43076 B13632.115;43374 B136\
    32.116;35766 B13632.117;36401 B13632.118;36401 B13632.119;36686 B13632.120;36385 B13632.121;43\
    076 B13632.122;43076 B13632.123;43374 B13632.124;36409 B13632.125;43082 B13632.126;43082 B1363\
    2.127;43382 B13632.128;36679 B13632.129;43374 B13632.130;43374 B13632.131;43523 B13632.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11761 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-22297123904851784394552440206421387)
    6072066657502822484839632301002326016, degreeTerms%
    "11761 1;11762 -1;20889 -1;21386 -1;21397 -1;21522 -1;35766 -1;36385 -1;36409 -1;36679 -1;3577\
    1 -2;36401 -4;36412 -3;36686 -3;43076 -2;43082 -3;43374 -3;43086 -1;43382 -2;43523 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11762 B13632.133;20889 B13632.134;21386 B13632.102;21397 B13632.135;21522 B13632.104;35766 B13\
    632.136;36385 B13632.106;36409 B13632.137;36679 B13632.108;35771 B13632.138;36401 B13632.110;3\
    6412 B13632.139;36686 B13632.112;36401 B13632.140;43076 B13632.114;43082 B13632.141;43374 B136\
    32.116;35771 B13632.142;36401 B13632.118;36412 B13632.143;36686 B13632.120;36401 B13632.144;43\
    076 B13632.122;43082 B13632.145;43374 B13632.124;36412 B13632.146;43082 B13632.126;43086 B1363\
    2.147;43382 B13632.128;36686 B13632.148;43374 B13632.130;43382 B13632.149;43523 B13632.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-246433) 67108864, degreeTerms% "11761 1;11762 -\
    1;20889 -1;21386 -1;21397 -1;21522 -1;35766 -1;36385 -1;36409 -1;36679 -1;35771 -2;36401 -4;36\
    412 -3;36686 -3;43076 -2;43082 -3;43374 -3;43086 -1;43382 -2;43523 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11761 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1001555) 67108864, degreeTerms% "11761 1;11763 \
    -1;20882 -1;35757 -1;35766 -2;36385 -4;36409 -1;36679 -2;21386 -2;36401 -4;43076 -4;43082 -2;4\
    3374 -4;21522 -1;36686 -2;43382 -1;43523 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11763 B13632.100;20882 B13632.101;21386 B13632.102;21386 B13632.103;21522 B13632.104;35757 B13\
    632.105;36385 B13632.106;36385 B13632.107;36679 B13632.108;35766 B13632.109;36401 B13632.110;3\
    6401 B13632.111;36686 B13632.112;36385 B13632.113;43076 B13632.114;43076 B13632.115;43374 B136\
    32.116;35766 B13632.117;36401 B13632.118;36401 B13632.119;36686 B13632.120;36385 B13632.121;43\
    076 B13632.122;43076 B13632.123;43374 B13632.124;36409 B13632.125;43082 B13632.126;43082 B1363\
    2.127;43382 B13632.128;36679 B13632.129;43374 B13632.130;43374 B13632.131;43523 B13632.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11761 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-246433) 67108864, degreeTerms% "11761 1;11762 -\
    1;20889 -1;35766 -1;35771 -2;36401 -4;36412 -3;36686 -3;21386 -1;36385 -1;43076 -2;43082 -3;43\
    374 -3;21397 -1;36409 -1;43086 -1;43382 -2;21522 -1;36679 -1;43523 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11762 B13632.133;20889 B13632.134;21386 B13632.102;21397 B13632.135;21522 B13632.104;35766 B13\
    632.136;36385 B13632.106;36409 B13632.137;36679 B13632.108;35771 B13632.138;36401 B13632.110;3\
    6412 B13632.139;36686 B13632.112;36401 B13632.140;43076 B13632.114;43082 B13632.141;43374 B136\
    32.116;35771 B13632.142;36401 B13632.118;36412 B13632.143;36686 B13632.120;36401 B13632.144;43\
    076 B13632.122;43082 B13632.145;43374 B13632.124;36412 B13632.146;43082 B13632.126;43086 B1363\
    2.147;43382 B13632.128;36686 B13632.148;43374 B13632.130;43382 B13632.149;43523 B13632.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-246433) 67108864, degreeTerms% "11761 1;11762 \
    -1;20889 -1;35766 -1;35771 -2;36401 -4;36412 -3;36686 -3;21386 -1;36385 -1;43076 -2;43082 -3;4\
    3374 -3;21397 -1;36409 -1;43086 -1;43382 -2;21522 -1;36679 -1;43523 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11764 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-619510909768681504751366450859162041)
    13856374333745918986868891555570122752, degreeTerms%
    "11764 1;11768 -1;20883 -1;21387 -2;21523 -1;35759 -2;36387 -4;36681 -2;36388 -1;43077 -2;4337\
    5 -1;35767 -1;36402 -2;36687 -1;36391 -2;43078 -4;43376 -2;36682 -1;43377 -2;43524 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11768 B13632.150;20883 B13632.101;21387 B13632.102;21387 B13632.103;21523 B13632.104;35759 B13\
    632.105;36387 B13632.106;36387 B13632.107;36681 B13632.108;35759 B13632.109;36387 B13632.110;3\
    6387 B13632.111;36681 B13632.112;36388 B13632.113;43077 B13632.114;43077 B13632.115;43375 B136\
    32.116;35767 B13632.117;36402 B13632.118;36402 B13632.119;36687 B13632.120;36391 B13632.121;43\
    078 B13632.122;43078 B13632.123;43376 B13632.124;36391 B13632.125;43078 B13632.126;43078 B1363\
    2.127;43376 B13632.128;36682 B13632.129;43377 B13632.130;43377 B13632.131;43524 B13632.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11764 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1082025199780500264158898256139844295)
    13856374333745918986868891555570122752, degreeTerms%
    "11764 1;11767 -1;20890 -1;21387 -1;21398 -1;21523 -1;35769 -2;36387 -2;36410 -2;36681 -2;\
      36403 -1;43077 -1;43083 -1;43375 -1;35772 -1;36402 -1;36413 -1;36687 -1;36406 -2;43078 -\
      2;43085 -2;43376 -2;36688 -1;43377 -1;43383 -1;43524 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11767 B13632.151;20890 B13632.134;21387 B13632.102;21398 B13632.135;21523 B13632.104;35769 B13\
    632.136;36387 B13632.106;36410 B13632.137;36681 B13632.108;35769 B13632.152;36387 B13632.110;3\
    6410 B13632.139;36681 B13632.112;36403 B13632.140;43077 B13632.114;43083 B13632.141;43375 B136\
    32.116;35772 B13632.142;36402 B13632.118;36413 B13632.143;36687 B13632.120;36406 B13632.144;43\
    078 B13632.122;43085 B13632.145;43376 B13632.124;36406 B13632.146;43078 B13632.126;43085 B1363\
    2.153;43376 B13632.128;36688 B13632.148;43377 B13632.130;43383 B13632.149;43524 B13632.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5240441) 67108864, degreeTerms% "11764 1;1\
    1767 -1;20890 -1;21387 -1;21398 -1;21523 -1;35769 -2;36387 -2;36410 -2;36681 -2;36403 -1;4\
    3077 -1;43083 -1;43375 -1;35772 -1;36402 -1;36413 -1;36687 -1;36406 -2;43078 -2;43085 -2;4\
    3376 -2;36688 -1;43377 -1;43383 -1;43524 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11764 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (133019206025689983377534882709340333)
    2309395722290986497811481925928353792, degreeTerms%
    "11764 1;11766 -1;20885 -1;35759 -1;35769 -2;36387 -2;36410 -1;36681 -1;21389 -1;36388 -1;\
      36403 -2;43077 -2;43083 -1;43375 -1;21392 -1;36391 -1;36406 -2;43078 -2;43085 -1;43376 -\
      1;21524 -1;36682 -1;36688 -2;43377 -2;43383 -1;43524 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11766 B13632.154;20885 B13632.155;35759 B13632.105;35769 B13632.136;36387 B13632.106;35769 B13\
    632.156;36387 B13632.107;36410 B13632.137;36681 B13632.108;21389 B13632.157;36388 B13632.113;3\
    6403 B13632.140;43077 B13632.114;36403 B13632.158;43077 B13632.115;43083 B13632.141;43375 B136\
    32.116;21392 B13632.159;36391 B13632.121;36406 B13632.144;43078 B13632.122;36406 B13632.160;43\
    078 B13632.123;43085 B13632.145;43376 B13632.124;21524 B13632.161;36682 B13632.129;36688 B1363\
    2.148;43377 B13632.130;36688 B13632.162;43377 B13632.131;43383 B13632.149;43524 B13632.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (60397) 1048576, degreeTerms% "11764 1;1176\
    6 -1;20885 -1;35759 -1;35769 -2;36387 -2;36410 -1;36681 -1;21389 -1;36388 -1;36403 -2;4307\
    7 -2;43083 -1;43375 -1;21392 -1;36391 -1;36406 -2;43078 -2;43085 -1;43376 -1;21524 -1;3668\
    2 -1;36688 -2;43377 -2;43383 -1;43524 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13744


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11764 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1360899149087142398914960336190677331)
    13856374333745918986868891555570122752, degreeTerms%
    "11764 1;11765 -1;20891 -1;35767 -1;35772 -2;36402 -2;36413 -1;36687 -1;21392 -2;36391 -2;3640\
    6 -4;43078 -4;43085 -2;43376 -2;21524 -1;36682 -1;36688 -2;43377 -2;43383 -1;43524 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11765 B13632.150;20891 B13632.163;35767 B13632.117;35772 B13632.142;36402 B13632.118;35772 B13\
    632.164;36402 B13632.119;36413 B13632.143;36687 B13632.120;21392 B13632.159;36391 B13632.121;3\
    6406 B13632.144;43078 B13632.122;36406 B13632.160;43078 B13632.123;43085 B13632.145;43376 B136\
    32.124;21392 B13632.165;36391 B13632.125;36406 B13632.146;43078 B13632.126;36406 B13632.166;43\
    078 B13632.127;43085 B13632.153;43376 B13632.128;21524 B13632.161;36682 B13632.129;36688 B1363\
    2.148;43377 B13632.130;36688 B13632.162;43377 B13632.131;43383 B13632.149;43524 B13632.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11769 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (6163923084515414207495146749089)
    283953734451123385935261518004224, degreeTerms%
    "11769 1;11771 -1;20886 -1;21390 -1;21393 -1;21525 -1;35760 -1;36390 -3;36392 -2;36684 -3;\
      35768 -1;36405 -2;43079 -1;43080 -3;43378 -2;35770 -1;36404 -1;36407 -1;36689 -1;43081 -\
      1;43379 -3;43084 -1;43525 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11771 B13632.167;20886 B13632.101;21390 B13632.102;21393 B13632.103;21525 B13632.104;35760 B13\
    632.105;36390 B13632.106;36392 B13632.107;36684 B13632.108;35768 B13632.109;36390 B13632.168;3\
    6405 B13632.111;36684 B13632.169;36390 B13632.113;43079 B13632.114;43080 B13632.170;43378 B136\
    32.116;35770 B13632.117;36404 B13632.118;36407 B13632.119;36689 B13632.120;36392 B13632.121;43\
    080 B13632.122;43081 B13632.123;43379 B13632.124;36405 B13632.125;43080 B13632.171;43084 B1363\
    2.127;43379 B13632.172;36684 B13632.129;43378 B13632.130;43379 B13632.131;43525 B13632.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11769 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (728381) 33554432, degreeTerms% "11769 1;1177\
    1 -1;20886 -1;21390 -1;21393 -1;21525 -1;35768 -1;36390 -3;36405 -2;36684 -3;35760 -1;3639\
    2 -2;43079 -1;43080 -3;43378 -2;35770 -1;36404 -1;36407 -1;36689 -1;43084 -1;43379 -3;4308\
    1 -1;43525 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11771 B13632.167;20886 B13632.101;21390 B13632.102;21393 B13632.103;21525 B13632.104;35760 B13\
    632.105;36390 B13632.106;36392 B13632.107;36684 B13632.108;35768 B13632.109;36390 B13632.168;3\
    6405 B13632.111;36684 B13632.169;36390 B13632.113;43079 B13632.114;43080 B13632.170;43378 B136\
    32.116;35770 B13632.117;36404 B13632.118;36407 B13632.119;36689 B13632.120;36392 B13632.121;43\
    080 B13632.122;43081 B13632.123;43379 B13632.124;36405 B13632.125;43080 B13632.171;43084 B1363\
    2.127;43379 B13632.172;36684 B13632.129;43378 B13632.130;43379 B13632.131;43525 B13632.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11769 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1951540968726761964897388908143)
    20282409603651670423947251286016, degreeTerms%
    "11769 1;11770 -1;20892 -1;21393 -2;21525 -1;35770 -2;36392 -2;36405 -2;36684 -2;36404 -1;4308\
    0 -2;43378 -1;35773 -1;36407 -4;36689 -2;43081 -2;43084 -2;43379 -4;43525 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11770 B13632.100;20892 B13632.173;21393 B13632.103;21393 B13632.174;21525 B13632.104;35770 B13\
    632.156;36392 B13632.107;36405 B13632.137;36684 B13632.108;35770 B13632.175;36405 B13632.111;3\
    6392 B13632.139;36684 B13632.169;36404 B13632.158;43080 B13632.170;43080 B13632.176;43378 B136\
    32.116;35773 B13632.164;36407 B13632.119;36407 B13632.177;36689 B13632.120;36407 B13632.160;43\
    081 B13632.123;43084 B13632.178;43379 B13632.124;36407 B13632.179;43084 B13632.127;43081 B1363\
    2.147;43379 B13632.172;36689 B13632.162;43379 B13632.131;43379 B13632.180;43525 B13632.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11769 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (728381) 33554432, degreeTerms% "11769 1;1177\
    1 -1;20886 -1;35760 -1;35768 -1;36390 -3;35770 -1;36392 -2;36405 -2;36684 -3;21390 -1;4307\
    9 -1;36404 -1;43080 -3;43378 -2;21393 -1;36407 -1;43081 -1;43084 -1;43379 -3;21525 -1;3668\
    9 -1;43525 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11771 B13632.167;20886 B13632.101;21390 B13632.102;21393 B13632.103;21525 B13632.104;35760 B13\
    632.105;36390 B13632.106;36392 B13632.107;36684 B13632.108;35768 B13632.109;36390 B13632.168;3\
    6405 B13632.111;36684 B13632.169;36390 B13632.113;43079 B13632.114;43080 B13632.170;43378 B136\
    32.116;35770 B13632.117;36404 B13632.118;36407 B13632.119;36689 B13632.120;36392 B13632.121;43\
    080 B13632.122;43081 B13632.123;43379 B13632.124;36405 B13632.125;43080 B13632.171;43084 B1363\
    2.127;43379 B13632.172;36684 B13632.129;43378 B13632.130;43379 B13632.131;43525 B13632.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11769 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (728381) 33554432, degreeTerms% "11769 1;1177\
    1 -1;20886 -1;35768 -1;35760 -1;36390 -3;35770 -1;36405 -2;36392 -2;36684 -3;21390 -1;4307\
    9 -1;36404 -1;43080 -3;43378 -2;21393 -1;36407 -1;43084 -1;43081 -1;43379 -3;21525 -1;3668\
    9 -1;43525 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11771 B13632.167;20886 B13632.101;21390 B13632.102;21393 B13632.103;21525 B13632.104;35760 B13\
    632.105;36390 B13632.106;36392 B13632.107;36684 B13632.108;35768 B13632.109;36390 B13632.168;3\
    6405 B13632.111;36684 B13632.169;36390 B13632.113;43079 B13632.114;43080 B13632.170;43378 B136\
    32.116;35770 B13632.117;36404 B13632.118;36407 B13632.119;36689 B13632.120;36392 B13632.121;43\
    080 B13632.122;43081 B13632.123;43379 B13632.124;36405 B13632.125;43080 B13632.171;43084 B1363\
    2.127;43379 B13632.172;36684 B13632.129;43378 B13632.130;43379 B13632.131;43525 B13632.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4060, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11769 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-6457107) 67108864, degreeTerms% "11769 1;11770 \
    -1;20892 -1;35770 -2;36404 -1;35773 -1;36407 -4;36689 -2;21393 -2;36392 -2;36405 -2;43080 -2;4\
    3081 -2;43084 -2;43379 -4;21525 -1;36684 -2;43378 -1;43525 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11770 B13632.100;20892 B13632.173;21393 B13632.103;21393 B13632.174;21525 B13632.104;35770 B13\
    632.156;36392 B13632.107;36405 B13632.137;36684 B13632.108;35770 B13632.175;36405 B13632.111;3\
    6392 B13632.139;36684 B13632.169;36404 B13632.158;43080 B13632.170;43080 B13632.176;43378 B136\
    32.116;35773 B13632.164;36407 B13632.119;36407 B13632.177;36689 B13632.120;36407 B13632.160;43\
    081 B13632.123;43084 B13632.178;43379 B13632.124;36407 B13632.179;43084 B13632.127;43081 B1363\
    2.147;43379 B13632.172;36689 B13632.162;43379 B13632.131;43379 B13632.180;43525 B13632.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04060.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11772 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-113143) 33554432, degreeTerms% "11772 1;11775 -\
    1;20893 -1;21399 -1;21416 -1;21526 -1;35774 -3;36416 -3;36454 -3;36692 -3;42379 -3;43087 -3;43\
    128 -3;43387 -3;43385 -1;43526 -1;43553 -1;43591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11775 B13632.181;20893 B13632.182;21399 B13632.183;21416 B13632.184;21526 B13632.185;35774 B13\
    632.186;36416 B13632.187;36454 B13632.188;36692 B13632.189;35774 B13632.190;36416 B13632.191;3\
    6454 B13632.192;36692 B13632.193;42379 B13632.194;43087 B13632.195;43128 B13632.196;43387 B136\
    32.197;35774 B13632.198;36416 B13632.199;36454 B13632.200;36692 B13632.201;42379 B13632.202;43\
    087 B13632.203;43128 B13632.204;43387 B13632.205;42379 B13632.206;43087 B13632.207;43128 B1363\
    2.208;43387 B13632.209;43385 B13632.210;43526 B13632.211;43553 B13632.212;43591 B13632.213"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-113143) 33554432, degreeTerms% "11772 1;11775 -\
    1;20893 -1;21399 -1;21416 -1;21526 -1;35774 -3;36416 -3;36454 -3;36692 -3;42379 -3;43087 -3;43\
    128 -3;43387 -3;43385 -1;43526 -1;43553 -1;43591 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11772 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (8343) 33554432, degreeTerms% "11772 1;11774 -1;2\
    1035 -1;21416 -2;21526 -1;36018 -3;36454 -6;36692 -3;42936 -3;43128 -6;43387 -3;43539 -1;4355\
    3 -2;43591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11774 B13632.214;21035 B13632.215;21416 B13632.184;21416 B13632.216;21526 B13632.185;36018 B13\
    632.217;36454 B13632.188;36454 B13632.218;36692 B13632.189;36018 B13632.219;36454 B13632.192;3\
    6454 B13632.220;36692 B13632.193;42936 B13632.221;43128 B13632.196;43128 B13632.222;43387 B136\
    32.197;36018 B13632.223;36454 B13632.200;36454 B13632.224;36692 B13632.201;42936 B13632.225;43\
    128 B13632.204;43128 B13632.226;43387 B13632.205;42936 B13632.227;43128 B13632.208;43128 B1363\
    2.228;43387 B13632.209;43539 B13632.229;43553 B13632.212;43553 B13632.230;43591 B13632.213"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11772 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-15981) 2097152, degreeTerms% "11772 1;1177\
    3 -1;30658 -1;35774 -2;36416 -1;36018 -1;36454 -2;36692 -1;34421 -2;42379 -4;43087 -2;4293\
    6 -2;43128 -4;43387 -2;36691 -1;43385 -2;43526 -1;43539 -1;43553 -2;43591 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11773 B13632.231;30658 B13632.232;35774 B13632.186;35774 B13632.233;36416 B13632.187;36018 B13\
    632.217;36454 B13632.188;36454 B13632.218;36692 B13632.189;34421 B13632.234;42379 B13632.194;4\
    2379 B13632.235;43087 B13632.195;42936 B13632.221;43128 B13632.196;43128 B13632.222;43387 B136\
    32.197;34421 B13632.236;42379 B13632.202;42379 B13632.237;43087 B13632.203;42936 B13632.225;43\
    128 B13632.204;43128 B13632.226;43387 B13632.205;36691 B13632.238;43385 B13632.210;43385 B1363\
    2.239;43526 B13632.211;43539 B13632.229;43553 B13632.212;43553 B13632.230;43591 B13632.213"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-15981) 2097152, degreeTerms% "11772 1;1177\
    3 -1;30658 -1;35774 -2;36416 -1;36018 -1;36454 -2;36692 -1;34421 -2;42379 -4;43087 -2;4293\
    6 -2;43128 -4;43387 -2;36691 -1;43385 -2;43526 -1;43539 -1;43553 -2;43591 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-15981) 2097152, degreeTerms% "11772 1;1177\
    3 -1;30658 -1;35774 -2;36416 -1;36018 -1;36454 -2;36692 -1;34421 -2;42379 -4;43087 -2;4293\
    6 -2;43128 -4;43387 -2;36691 -1;43385 -2;43526 -1;43539 -1;43553 -2;43591 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11776 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1686277) 67108864, degreeTerms% "11776 1;11781 \
    -1;20894 -1;21400 -1;21417 -1;21527 -1;35775 -1;36417 -1;36455 -1;36693 -1;35777 -2;36419 -2;3\
    6457 -2;36694 -2;42343 -2;43089 -2;43130 -2;43389 -2;42375 -1;43090 -1;43131 -1;43390 -1;4337\
    3 -1;43528 -1;43554 -1;43592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11781 B13632.214;20894 B13632.182;21400 B13632.183;21417 B13632.184;21527 B13632.185;35775 B13\
    632.186;36417 B13632.187;36455 B13632.188;36693 B13632.189;35777 B13632.190;36419 B13632.191;3\
    6457 B13632.192;36694 B13632.193;42343 B13632.194;43089 B13632.195;43130 B13632.196;43389 B136\
    32.197;35777 B13632.198;36419 B13632.199;36457 B13632.200;36694 B13632.201;42343 B13632.202;43\
    089 B13632.203;43130 B13632.204;43389 B13632.205;42375 B13632.206;43090 B13632.207;43131 B1363\
    2.208;43390 B13632.209;43373 B13632.210;43528 B13632.211;43554 B13632.212;43592 B13632.213"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11776 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (503387) 67108864, degreeTerms% "11776 1;11780 -\
    1;20896 -1;21400 -1;21421 -1;21527 -1;35778 -1;36417 -1;36461 -1;36693 -1;35779 -2;36419 -2;36\
    462 -2;36694 -2;42354 -2;43089 -2;43135 -2;43389 -2;42381 -1;43090 -1;43136 -1;43390 -1;43380 \
    -1;43528 -1;43558 -1;43592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11780 B13632.214;20896 B13632.240;21400 B13632.183;21421 B13632.216;21527 B13632.185;35778 B13\
    632.233;36417 B13632.187;36461 B13632.218;36693 B13632.189;35779 B13632.241;36419 B13632.191;3\
    6462 B13632.220;36694 B13632.193;42354 B13632.235;43089 B13632.195;43135 B13632.222;43389 B136\
    32.197;35779 B13632.242;36419 B13632.199;36462 B13632.224;36694 B13632.201;42354 B13632.237;43\
    089 B13632.203;43135 B13632.226;43389 B13632.205;42381 B13632.243;43090 B13632.207;43136 B1363\
    2.228;43390 B13632.209;43380 B13632.239;43528 B13632.211;43558 B13632.230;43592 B13632.213"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11776 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-253759) 67108864, degreeTerms% "11776 1;11779 \
    -1;21036 -1;21417 -1;21421 -1;21527 -1;36019 -1;36455 -1;36461 -1;36693 -1;36020 -2;36457 -2;3\
    6462 -2;36694 -2;42937 -2;43130 -2;43135 -2;43389 -2;42938 -1;43131 -1;43136 -1;43390 -1;4354\
    0 -1;43554 -1;43558 -1;43592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11779 B13632.214;21036 B13632.215;21417 B13632.184;21421 B13632.216;21527 B13632.185;36019 B13\
    632.217;36455 B13632.188;36461 B13632.218;36693 B13632.189;36020 B13632.219;36457 B13632.192;3\
    6462 B13632.220;36694 B13632.193;42937 B13632.221;43130 B13632.196;43135 B13632.222;43389 B136\
    32.197;36020 B13632.223;36457 B13632.200;36462 B13632.224;36694 B13632.201;42937 B13632.225;43\
    130 B13632.204;43135 B13632.226;43389 B13632.205;42938 B13632.227;43131 B13632.208;43136 B1363\
    2.228;43390 B13632.209;43540 B13632.229;43554 B13632.212;43558 B13632.230;43592 B13632.213"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13744
end
end

/- ENReplay.Batches.Degree.B0215 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13760


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11776 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (171433) 67108864, degreeTerms% "11776 1;1177\
    8 -1;30638 -1;35775 -1;35778 -1;36417 -1;36019 -1;36455 -1;36461 -1;36693 -1;34402 -2;4234\
    3 -2;42354 -2;43089 -2;42937 -2;43130 -2;43135 -2;43389 -2;36685 -1;43373 -1;43380 -1;4352\
    8 -1;43540 -1;43554 -1;43558 -1;43592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11778 B13632.214;30638 B13632.232;35775 B13632.186;35778 B13632.233;36417 B13632.187;36019 B13\
    632.217;36455 B13632.188;36461 B13632.218;36693 B13632.189;34402 B13632.234;42343 B13632.194;4\
    2354 B13632.235;43089 B13632.195;42937 B13632.221;43130 B13632.196;43135 B13632.222;43389 B136\
    32.197;34402 B13632.236;42343 B13632.202;42354 B13632.237;43089 B13632.203;42937 B13632.225;43\
    130 B13632.204;43135 B13632.226;43389 B13632.205;36685 B13632.238;43373 B13632.210;43380 B1363\
    2.239;43528 B13632.211;43540 B13632.229;43554 B13632.212;43558 B13632.230;43592 B13632.213"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11776 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (136803) 33554432, degreeTerms% "11776 1;1177\
    7 -1;30654 -1;35777 -1;35779 -1;36419 -1;36020 -1;36457 -1;36462 -1;36694 -1;34402 -1;4234\
    3 -1;42354 -1;43089 -1;42937 -1;43130 -1;43135 -1;43389 -1;34418 -1;42375 -1;42381 -1;4309\
    0 -1;42938 -1;43131 -1;43136 -1;43390 -1;36685 -1;43373 -1;43380 -1;43528 -1;43540 -1;4355\
    4 -1;43558 -1;43592 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11777 B13632.244;30654 B13632.245;35777 B13632.190;35779 B13632.241;36419 B13632.191;36020 B13\
    632.219;36457 B13632.192;36462 B13632.220;36694 B13632.193;34402 B13632.234;42343 B13632.194;4\
    2354 B13632.235;43089 B13632.195;42937 B13632.221;43130 B13632.196;43135 B13632.222;43389 B136\
    32.197;34418 B13632.246;42375 B13632.206;42381 B13632.243;43090 B13632.207;42938 B13632.227;43\
    131 B13632.208;43136 B13632.228;43390 B13632.209;36685 B13632.238;43373 B13632.210;43380 B1363\
    2.239;43528 B13632.211;43540 B13632.229;43554 B13632.212;43558 B13632.230;43592 B13632.213"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (136803) 33554432, degreeTerms% "11776 1;1177\
    7 -1;30654 -1;35777 -1;35779 -1;36419 -1;36020 -1;36457 -1;36462 -1;36694 -1;34402 -1;4234\
    3 -1;42354 -1;43089 -1;42937 -1;43130 -1;43135 -1;43389 -1;34418 -1;42375 -1;42381 -1;4309\
    0 -1;42938 -1;43131 -1;43136 -1;43390 -1;36685 -1;43373 -1;43380 -1;43528 -1;43540 -1;4355\
    4 -1;43558 -1;43592 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11782 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (351873) 67108864, degreeTerms% "11782 1;1178\
    6 -1;20897 -1;21402 -1;21419 -1;21528 -1;35780 -1;36420 -1;36458 -1;36695 -1;35781 -2;3642\
    1 -2;36460 -2;36696 -2;42363 -2;43091 -2;43133 -2;43392 -2;42382 -1;43092 -1;43134 -1;4339\
    3 -1;43384 -1;43530 -1;43557 -1;43593 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11786 B13632.181;20897 B13632.182;21402 B13632.183;21419 B13632.184;21528 B13632.185;35780 B13\
    632.186;36420 B13632.187;36458 B13632.188;36695 B13632.189;35781 B13632.190;36421 B13632.191;3\
    6460 B13632.192;36696 B13632.193;42363 B13632.194;43091 B13632.195;43133 B13632.196;43392 B136\
    32.197;35781 B13632.198;36421 B13632.199;36460 B13632.200;36696 B13632.201;42363 B13632.202;43\
    091 B13632.203;43133 B13632.204;43392 B13632.205;42382 B13632.206;43092 B13632.207;43134 B1363\
    2.208;43393 B13632.209;43384 B13632.210;43530 B13632.211;43557 B13632.212;43593 B13632.213"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (351873) 67108864, degreeTerms% "11782 1;1178\
    6 -1;20897 -1;21402 -1;21419 -1;21528 -1;35780 -1;36420 -1;36458 -1;36695 -1;35781 -2;3642\
    1 -2;36460 -2;36696 -2;42363 -2;43091 -2;43133 -2;43392 -2;42382 -1;43092 -1;43134 -1;4339\
    3 -1;43384 -1;43530 -1;43557 -1;43593 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11782 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (24381) 8388608, degreeTerms% "11782 1;11785 -1;2\
    1029 -1;21419 -2;21528 -1;36001 -1;36458 -2;36695 -1;36013 -2;36460 -4;36696 -2;42925 -2;4313\
    3 -4;43392 -2;42932 -1;43134 -2;43393 -1;43542 -1;43557 -2;43593 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11785 B13632.214;21029 B13632.215;21419 B13632.184;21419 B13632.216;21528 B13632.185;36001 B13\
    632.217;36458 B13632.188;36458 B13632.218;36695 B13632.189;36013 B13632.219;36460 B13632.192;3\
    6460 B13632.220;36696 B13632.193;42925 B13632.221;43133 B13632.196;43133 B13632.222;43392 B136\
    32.197;36013 B13632.223;36460 B13632.200;36460 B13632.224;36696 B13632.201;42925 B13632.225;43\
    133 B13632.204;43133 B13632.226;43392 B13632.205;42932 B13632.227;43134 B13632.208;43134 B1363\
    2.228;43393 B13632.209;43542 B13632.229;43557 B13632.212;43557 B13632.230;43593 B13632.213"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11782 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-137917) 67108864, degreeTerms% "11782 1;11784 -\
    1;30643 -1;35780 -2;36420 -1;36001 -1;36458 -2;36695 -1;34409 -2;42363 -4;43091 -2;42925 -2;43\
    133 -4;43392 -2;36690 -1;43384 -2;43530 -1;43542 -1;43557 -2;43593 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11784 B13632.214;30643 B13632.232;35780 B13632.186;35780 B13632.233;36420 B13632.187;36001 B13\
    632.217;36458 B13632.188;36458 B13632.218;36695 B13632.189;34409 B13632.234;42363 B13632.194;4\
    2363 B13632.235;43091 B13632.195;42925 B13632.221;43133 B13632.196;43133 B13632.222;43392 B136\
    32.197;34409 B13632.236;42363 B13632.202;42363 B13632.237;43091 B13632.203;42925 B13632.225;43\
    133 B13632.204;43133 B13632.226;43392 B13632.205;36690 B13632.238;43384 B13632.210;43384 B1363\
    2.239;43530 B13632.211;43542 B13632.229;43557 B13632.212;43557 B13632.230;43593 B13632.213"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11782 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-237353) 16777216, degreeTerms% "11782 1;11783 -\
    1;30657 -1;35781 -2;36421 -1;36013 -1;36460 -2;36696 -1;34409 -1;42363 -2;43091 -1;42925 -1;43\
    133 -2;43392 -1;34420 -1;42382 -2;43092 -1;42932 -1;43134 -2;43393 -1;36690 -1;43384 -2;43530 \
    -1;43542 -1;43557 -2;43593 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11783 B13632.244;30657 B13632.245;35781 B13632.190;35781 B13632.241;36421 B13632.191;36013 B13\
    632.219;36460 B13632.192;36460 B13632.220;36696 B13632.193;34409 B13632.234;42363 B13632.194;4\
    2363 B13632.235;43091 B13632.195;42925 B13632.221;43133 B13632.196;43133 B13632.222;43392 B136\
    32.197;34420 B13632.246;42382 B13632.206;42382 B13632.243;43092 B13632.207;42932 B13632.227;43\
    134 B13632.208;43134 B13632.228;43393 B13632.209;36690 B13632.238;43384 B13632.210;43384 B1363\
    2.239;43530 B13632.211;43542 B13632.229;43557 B13632.212;43557 B13632.230;43593 B13632.213"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-237353) 16777216, degreeTerms% "11782 1;11783 -\
    1;30657 -1;35781 -2;36421 -1;36013 -1;36460 -2;36696 -1;34409 -1;42363 -2;43091 -1;42925 -1;43\
    133 -2;43392 -1;34420 -1;42382 -2;43092 -1;42932 -1;43134 -2;43393 -1;36690 -1;43384 -2;43530 \
    -1;43542 -1;43557 -2;43593 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11787 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (3653199) 67108864, degreeTerms% "11787 1;11792 -\
    1;20898 -1;21403 -1;21422 -1;21529 -1;35783 -1;36423 -1;36464 -1;36698 -1;35798 -2;36439 -2;36\
    481 -2;36708 -2;42334 -2;43103 -2;43147 -2;43405 -2;42374 -1;43114 -1;43159 -1;43417 -1;43367 \
    -1;43531 -1;43559 -1;43594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11792 B13632.214;20898 B13632.182;21403 B13632.183;21422 B13632.184;21529 B13632.185;35783 B13\
    632.186;36423 B13632.187;36464 B13632.188;36698 B13632.189;35798 B13632.190;36439 B13632.191;3\
    6481 B13632.192;36708 B13632.193;42334 B13632.194;43103 B13632.195;43147 B13632.196;43405 B136\
    32.197;35798 B13632.198;36439 B13632.199;36481 B13632.200;36708 B13632.201;42334 B13632.202;43\
    103 B13632.203;43147 B13632.204;43405 B13632.205;42374 B13632.206;43114 B13632.207;43159 B1363\
    2.208;43417 B13632.209;43367 B13632.210;43531 B13632.211;43559 B13632.212;43594 B13632.213"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11787 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (921601) 67108864, degreeTerms% "11787 1;11791 -\
    1;20908 -1;21403 -1;21441 -1;21529 -1;35807 -1;36423 -1;36508 -1;36698 -1;35812 -2;36439 -2;36\
    511 -2;36708 -2;42347 -2;43103 -2;43184 -2;43405 -2;42386 -1;43114 -1;43189 -1;43417 -1;43374 \
    -1;43531 -1;43567 -1;43594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11791 B13632.214;20908 B13632.240;21403 B13632.183;21441 B13632.216;21529 B13632.185;35807 B13\
    632.233;36423 B13632.187;36508 B13632.218;36698 B13632.189;35812 B13632.241;36439 B13632.191;3\
    6511 B13632.220;36708 B13632.193;42347 B13632.235;43103 B13632.195;43184 B13632.222;43405 B136\
    32.197;35812 B13632.242;36439 B13632.199;36511 B13632.224;36708 B13632.201;42347 B13632.237;43\
    103 B13632.203;43184 B13632.226;43405 B13632.205;42386 B13632.243;43114 B13632.207;43189 B1363\
    2.228;43417 B13632.209;43374 B13632.239;43531 B13632.211;43567 B13632.247;43594 B13632.213"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11787 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-759549) 67108864, degreeTerms% "11787 1;11790 \
    -1;21037 -1;21422 -1;21441 -1;21529 -1;36022 -1;36464 -1;36508 -1;36698 -1;36027 -2;36481 -2;3\
    6511 -2;36708 -2;42940 -2;43147 -2;43184 -2;43405 -2;42948 -1;43159 -1;43189 -1;43417 -1;4354\
    3 -1;43559 -1;43567 -1;43594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11790 B13632.214;21037 B13632.215;21422 B13632.184;21441 B13632.216;21529 B13632.185;36022 B13\
    632.217;36464 B13632.188;36508 B13632.218;36698 B13632.189;36027 B13632.219;36481 B13632.192;3\
    6511 B13632.220;36708 B13632.193;42940 B13632.221;43147 B13632.196;43184 B13632.222;43405 B136\
    32.197;36027 B13632.223;36481 B13632.200;36511 B13632.224;36708 B13632.201;42940 B13632.225;43\
    147 B13632.204;43184 B13632.226;43405 B13632.205;42948 B13632.227;43159 B13632.208;43189 B1363\
    2.228;43417 B13632.209;43543 B13632.229;43559 B13632.212;43567 B13632.247;43594 B13632.213"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11787 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-224871) 33554432, degreeTerms% "11787 1;11789 \
    -1;30631 -1;35783 -1;35807 -1;36423 -1;36022 -1;36464 -1;36508 -1;36698 -1;34391 -2;42334 -2;4\
    2347 -2;43103 -2;42940 -2;43147 -2;43184 -2;43405 -2;36679 -1;43367 -1;43374 -1;43531 -1;4354\
    3 -1;43559 -1;43567 -1;43594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11789 B13632.214;30631 B13632.232;35783 B13632.186;35807 B13632.233;36423 B13632.187;36022 B13\
    632.217;36464 B13632.188;36508 B13632.218;36698 B13632.189;34391 B13632.234;42334 B13632.194;4\
    2347 B13632.235;43103 B13632.195;42940 B13632.221;43147 B13632.196;43184 B13632.222;43405 B136\
    32.197;34391 B13632.236;42334 B13632.202;42347 B13632.237;43103 B13632.203;42940 B13632.225;43\
    147 B13632.204;43184 B13632.226;43405 B13632.205;36679 B13632.238;43367 B13632.210;43374 B1363\
    2.239;43531 B13632.211;43543 B13632.229;43559 B13632.212;43567 B13632.247;43594 B13632.213"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11787 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-384993) 67108864, degreeTerms% "11787 1;11\
    788 -1;30648 -1;35798 -1;35812 -1;36439 -1;36027 -1;36481 -1;36511 -1;36708 -1;34391 -1;42\
    334 -1;42347 -1;43103 -1;42940 -1;43147 -1;43184 -1;43405 -1;34415 -1;42374 -1;42386 -1;43\
    114 -1;42948 -1;43159 -1;43189 -1;43417 -1;36679 -1;43367 -1;43374 -1;43531 -1;43543 -1;43\
    559 -1;43567 -1;43594 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11788 B13632.244;30648 B13632.245;35798 B13632.190;35812 B13632.241;36439 B13632.191;36027 B13\
    632.219;36481 B13632.192;36511 B13632.220;36708 B13632.193;34391 B13632.234;42334 B13632.194;4\
    2347 B13632.235;43103 B13632.195;42940 B13632.221;43147 B13632.196;43184 B13632.222;43405 B136\
    32.197;34415 B13632.246;42374 B13632.206;42386 B13632.243;43114 B13632.207;42948 B13632.227;43\
    159 B13632.208;43189 B13632.228;43417 B13632.209;36679 B13632.238;43367 B13632.210;43374 B1363\
    2.239;43531 B13632.211;43543 B13632.229;43559 B13632.212;43567 B13632.247;43594 B13632.213"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-384993) 67108864, degreeTerms% "11787 1;11\
    788 -1;30648 -1;35798 -1;35812 -1;36439 -1;36027 -1;36481 -1;36511 -1;36708 -1;34391 -1;42\
    334 -1;42347 -1;43103 -1;42940 -1;43147 -1;43184 -1;43405 -1;34415 -1;42374 -1;42386 -1;43\
    114 -1;42948 -1;43159 -1;43189 -1;43417 -1;36679 -1;43367 -1;43374 -1;43531 -1;43543 -1;43\
    559 -1;43567 -1;43594 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11793 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (3022823) 67108864, degreeTerms% "11793 1;11798 \
    -1;20899 -1;21404 -1;21423 -1;21530 -1;35785 -2;36425 -2;36466 -2;36700 -2;42338 -1;43104 -1;4\
    3148 -1;43406 -1;35799 -1;36440 -1;36482 -1;36709 -1;42342 -2;43105 -2;43149 -2;43407 -2;4337\
    0 -1;43532 -1;43560 -1;43595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11798 B13632.214;20899 B13632.182;21404 B13632.183;21423 B13632.184;21530 B13632.185;35785 B13\
    632.186;36425 B13632.187;36466 B13632.188;36700 B13632.189;35785 B13632.190;36425 B13632.191;3\
    6466 B13632.192;36700 B13632.193;42338 B13632.194;43104 B13632.195;43148 B13632.196;43406 B136\
    32.197;35799 B13632.198;36440 B13632.199;36482 B13632.200;36709 B13632.201;42342 B13632.202;43\
    105 B13632.203;43149 B13632.204;43407 B13632.205;42342 B13632.206;43105 B13632.207;43149 B1363\
    2.208;43407 B13632.209;43370 B13632.210;43532 B13632.211;43560 B13632.212;43595 B13632.213"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13776


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11793 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (433435) 67108864, degreeTerms% "11793 1;1179\
    7 -1;20909 -1;21404 -1;21442 -1;21530 -1;35808 -2;36425 -2;36509 -2;36700 -2;42350 -1;4310\
    4 -1;43185 -1;43406 -1;35813 -1;36440 -1;36512 -1;36709 -1;42356 -2;43105 -2;43186 -2;4340\
    7 -2;43377 -1;43532 -1;43568 -1;43595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11797 B13632.214;20909 B13632.240;21404 B13632.183;21442 B13632.216;21530 B13632.185;35808 B13\
    632.233;36425 B13632.187;36509 B13632.218;36700 B13632.189;35808 B13632.241;36425 B13632.191;3\
    6509 B13632.220;36700 B13632.193;42350 B13632.235;43104 B13632.195;43185 B13632.222;43406 B136\
    32.197;35813 B13632.242;36440 B13632.199;36512 B13632.224;36709 B13632.201;42356 B13632.237;43\
    105 B13632.203;43186 B13632.226;43407 B13632.205;42356 B13632.243;43105 B13632.207;43186 B1363\
    2.228;43407 B13632.209;43377 B13632.239;43532 B13632.211;43568 B13632.247;43595 B13632.213"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11793 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-53751) 8388608, degreeTerms% "11793 1;1179\
    6 -1;21038 -1;21423 -1;21442 -1;21530 -1;36023 -2;36466 -2;36509 -2;36700 -2;42941 -1;4314\
    8 -1;43185 -1;43406 -1;36028 -1;36482 -1;36512 -1;36709 -1;42942 -2;43149 -2;43186 -2;4340\
    7 -2;43544 -1;43560 -1;43568 -1;43595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11796 B13632.214;21038 B13632.215;21423 B13632.184;21442 B13632.216;21530 B13632.185;36023 B13\
    632.217;36466 B13632.188;36509 B13632.218;36700 B13632.189;36023 B13632.219;36466 B13632.192;3\
    6509 B13632.220;36700 B13632.193;42941 B13632.221;43148 B13632.196;43185 B13632.222;43406 B136\
    32.197;36028 B13632.223;36482 B13632.200;36512 B13632.224;36709 B13632.201;42942 B13632.225;43\
    149 B13632.204;43186 B13632.226;43407 B13632.205;42942 B13632.227;43149 B13632.208;43186 B1363\
    2.228;43407 B13632.209;43544 B13632.229;43560 B13632.212;43568 B13632.247;43595 B13632.213"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11793 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (233917) 33554432, degreeTerms% "11793 1;1179\
    5 -1;30635 -1;35785 -1;35808 -1;36425 -1;36023 -1;36466 -1;36509 -1;36700 -1;34395 -1;4233\
    8 -1;42350 -1;43104 -1;42941 -1;43148 -1;43185 -1;43406 -1;34399 -1;42342 -1;42356 -1;4310\
    5 -1;42942 -1;43149 -1;43186 -1;43407 -1;36682 -1;43370 -1;43377 -1;43532 -1;43544 -1;4356\
    0 -1;43568 -1;43595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11795 B13632.248;30635 B13632.232;35785 B13632.186;35808 B13632.233;36425 B13632.187;36023 B13\
    632.217;36466 B13632.188;36509 B13632.218;36700 B13632.189;34395 B13632.234;42338 B13632.194;4\
    2350 B13632.235;43104 B13632.195;42941 B13632.221;43148 B13632.196;43185 B13632.222;43406 B136\
    32.197;34399 B13632.236;42342 B13632.202;42356 B13632.237;43105 B13632.203;42942 B13632.225;43\
    149 B13632.204;43186 B13632.226;43407 B13632.205;36682 B13632.238;43370 B13632.210;43377 B1363\
    2.239;43532 B13632.211;43544 B13632.229;43560 B13632.212;43568 B13632.247;43595 B13632.213"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (233917) 33554432, degreeTerms% "11793 1;1179\
    5 -1;30635 -1;35785 -1;35808 -1;36425 -1;36023 -1;36466 -1;36509 -1;36700 -1;34395 -1;4233\
    8 -1;42350 -1;43104 -1;42941 -1;43148 -1;43185 -1;43406 -1;34399 -1;42342 -1;42356 -1;4310\
    5 -1;42942 -1;43149 -1;43186 -1;43407 -1;36682 -1;43370 -1;43377 -1;43532 -1;43544 -1;4356\
    0 -1;43568 -1;43595 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11793 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-115321) 16777216, degreeTerms% "11793 1;11794 -\
    1;30651 -1;35799 -1;35813 -1;36440 -1;36028 -1;36482 -1;36512 -1;36709 -1;34399 -2;42342 -2;42\
    356 -2;43105 -2;42942 -2;43149 -2;43186 -2;43407 -2;36682 -1;43370 -1;43377 -1;43532 -1;43544 \
    -1;43560 -1;43568 -1;43595 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11794 B13632.214;30651 B13632.249;35799 B13632.198;35813 B13632.242;36440 B13632.199;36028 B13\
    632.223;36482 B13632.200;36512 B13632.224;36709 B13632.201;34399 B13632.236;42342 B13632.202;4\
    2356 B13632.237;43105 B13632.203;42942 B13632.225;43149 B13632.204;43186 B13632.226;43407 B136\
    32.205;34399 B13632.246;42342 B13632.206;42356 B13632.243;43105 B13632.207;42942 B13632.227;43\
    149 B13632.208;43186 B13632.228;43407 B13632.209;36682 B13632.238;43370 B13632.210;43377 B1363\
    2.239;43532 B13632.211;43544 B13632.229;43560 B13632.212;43568 B13632.247;43595 B13632.213"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11799 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1269385) 67108864, degreeTerms% "11799 1;11803 -\
    1;20901 -1;21406 -1;21428 -1;21531 -1;35786 -1;36426 -1;36470 -1;36701 -1;35801 -2;36441 -2;36\
    488 -2;36710 -2;42335 -2;43106 -2;43154 -2;43408 -2;42377 -1;43115 -1;43164 -1;43418 -1;43368 \
    -1;43533 -1;43565 -1;43596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11803 B13632.181;20901 B13632.182;21406 B13632.183;21428 B13632.184;21531 B13632.185;35786 B13\
    632.186;36426 B13632.187;36470 B13632.188;36701 B13632.189;35801 B13632.190;36441 B13632.191;3\
    6488 B13632.192;36710 B13632.193;42335 B13632.194;43106 B13632.195;43154 B13632.196;43408 B136\
    32.197;35801 B13632.198;36441 B13632.199;36488 B13632.200;36710 B13632.201;42335 B13632.202;43\
    106 B13632.203;43154 B13632.204;43408 B13632.205;42377 B13632.206;43115 B13632.207;43164 B1363\
    2.208;43418 B13632.209;43368 B13632.210;43533 B13632.211;43565 B13632.212;43596 B13632.213"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1269385) 67108864, degreeTerms% "11799 1;11803 -\
    1;20901 -1;21406 -1;21428 -1;21531 -1;35786 -1;36426 -1;36470 -1;36701 -1;35801 -2;36441 -2;36\
    488 -2;36710 -2;42335 -2;43106 -2;43154 -2;43408 -2;42377 -1;43115 -1;43164 -1;43418 -1;43368 \
    -1;43533 -1;43565 -1;43596 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11799 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1962673) 33554432, degreeTerms% "11799 1;11802 \
    -1;21039 -1;21428 -2;21531 -1;36024 -1;36470 -2;36701 -1;36029 -2;36488 -4;36710 -2;42943 -2;4\
    3154 -4;43408 -2;42949 -1;43164 -2;43418 -1;43547 -1;43565 -2;43596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11802 B13632.214;21039 B13632.215;21428 B13632.184;21428 B13632.216;21531 B13632.185;36024 B13\
    632.217;36470 B13632.188;36470 B13632.218;36701 B13632.189;36029 B13632.219;36488 B13632.192;3\
    6488 B13632.220;36710 B13632.193;42943 B13632.221;43154 B13632.196;43154 B13632.222;43408 B136\
    32.197;36029 B13632.223;36488 B13632.200;36488 B13632.224;36710 B13632.201;42943 B13632.225;43\
    154 B13632.204;43154 B13632.226;43408 B13632.205;42949 B13632.227;43164 B13632.208;43164 B1363\
    2.228;43418 B13632.209;43547 B13632.229;43565 B13632.212;43565 B13632.230;43596 B13632.213"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11799 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1247975) 33554432, degreeTerms% "11799 1;11801 \
    -1;30632 -1;35786 -2;36426 -1;36024 -1;36470 -2;36701 -1;34392 -2;42335 -4;43106 -2;42943 -2;4\
    3154 -4;43408 -2;36680 -1;43368 -2;43533 -1;43547 -1;43565 -2;43596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11801 B13632.214;30632 B13632.232;35786 B13632.186;35786 B13632.233;36426 B13632.187;36024 B13\
    632.217;36470 B13632.188;36470 B13632.218;36701 B13632.189;34392 B13632.234;42335 B13632.194;4\
    2335 B13632.235;43106 B13632.195;42943 B13632.221;43154 B13632.196;43154 B13632.222;43408 B136\
    32.197;34392 B13632.236;42335 B13632.202;42335 B13632.237;43106 B13632.203;42943 B13632.225;43\
    154 B13632.204;43154 B13632.226;43408 B13632.205;36680 B13632.238;43368 B13632.210;43368 B1363\
    2.239;43533 B13632.211;43547 B13632.229;43565 B13632.212;43565 B13632.230;43596 B13632.213"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11799 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2006087) 33554432, degreeTerms% "11799 1;11800 \
    -1;30649 -1;35801 -2;36441 -1;36029 -1;36488 -2;36710 -1;34392 -1;42335 -2;43106 -1;42943 -1;4\
    3154 -2;43408 -1;34416 -1;42377 -2;43115 -1;42949 -1;43164 -2;43418 -1;36680 -1;43368 -2;4353\
    3 -1;43547 -1;43565 -2;43596 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11800 B13632.244;30649 B13632.245;35801 B13632.190;35801 B13632.241;36441 B13632.191;36029 B13\
    632.219;36488 B13632.192;36488 B13632.220;36710 B13632.193;34392 B13632.234;42335 B13632.194;4\
    2335 B13632.235;43106 B13632.195;42943 B13632.221;43154 B13632.196;43154 B13632.222;43408 B136\
    32.197;34416 B13632.246;42377 B13632.206;42377 B13632.243;43115 B13632.207;42949 B13632.227;43\
    164 B13632.208;43164 B13632.228;43418 B13632.209;36680 B13632.238;43368 B13632.210;43368 B1363\
    2.239;43533 B13632.211;43547 B13632.229;43565 B13632.212;43565 B13632.230;43596 B13632.213"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2006087) 33554432, degreeTerms% "11799 1;1\
    1800 -1;30649 -1;35801 -2;36441 -1;36029 -1;36488 -2;36710 -1;34392 -1;42335 -2;43106 -1;4\
    2943 -1;43154 -2;43408 -1;34416 -1;42377 -2;43115 -1;42949 -1;43164 -2;43418 -1;36680 -1;4\
    3368 -2;43533 -1;43547 -1;43565 -2;43596 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11804 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1725797) 33554432, degreeTerms% "11804 1;11808 \
    -1;20902 -1;21407 -1;21429 -1;21532 -1;35787 -1;36428 -2;36471 -1;36703 -2;35800 -1;36487 -1;4\
    2339 -1;43107 -1;43155 -1;43409 -1;35802 -1;36442 -1;36489 -1;36711 -1;42345 -1;43108 -2;4315\
    6 -1;43410 -2;42353 -1;43163 -1;43371 -1;43534 -1;43566 -1;43597 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11808 B13632.250;20902 B13632.182;21407 B13632.183;21429 B13632.184;21532 B13632.185;35787 B13\
    632.186;36428 B13632.187;36471 B13632.188;36703 B13632.189;35800 B13632.190;36428 B13632.251;3\
    6487 B13632.192;36703 B13632.252;42339 B13632.194;43107 B13632.195;43155 B13632.196;43409 B136\
    32.197;35802 B13632.198;36442 B13632.199;36489 B13632.200;36711 B13632.201;42345 B13632.202;43\
    108 B13632.203;43156 B13632.204;43410 B13632.205;42353 B13632.206;43108 B13632.253;43163 B1363\
    2.208;43410 B13632.254;43371 B13632.210;43534 B13632.211;43566 B13632.212;43597 B13632.213"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11804 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1725797) 33554432, degreeTerms% "11804 1;11808 \
    -1;20902 -1;21407 -1;21429 -1;21532 -1;35800 -1;36428 -2;36487 -1;36703 -2;35787 -1;36471 -1;4\
    2339 -1;43107 -1;43155 -1;43409 -1;35802 -1;36442 -1;36489 -1;36711 -1;42353 -1;43108 -2;4316\
    3 -1;43410 -2;42345 -1;43156 -1;43371 -1;43534 -1;43566 -1;43597 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11808 B13632.250;20902 B13632.182;21407 B13632.183;21429 B13632.184;21532 B13632.185;35787 B13\
    632.186;36428 B13632.187;36471 B13632.188;36703 B13632.189;35800 B13632.190;36428 B13632.251;3\
    6487 B13632.192;36703 B13632.252;42339 B13632.194;43107 B13632.195;43155 B13632.196;43409 B136\
    32.197;35802 B13632.198;36442 B13632.199;36489 B13632.200;36711 B13632.201;42345 B13632.202;43\
    108 B13632.203;43156 B13632.204;43410 B13632.205;42353 B13632.206;43108 B13632.253;43163 B1363\
    2.208;43410 B13632.254;43371 B13632.210;43534 B13632.211;43566 B13632.212;43597 B13632.213"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11804 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4969747) 67108864, degreeTerms% "11804 1;1\
    1807 -1;21040 -1;21429 -2;21532 -1;36025 -2;36471 -2;36487 -2;36703 -2;42944 -1;43155 -2;4\
    3409 -1;36030 -1;36489 -2;36711 -1;42945 -2;43156 -2;43163 -2;43410 -2;43548 -1;43566 -2;4\
    3597 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11807 B13632.214;21040 B13632.215;21429 B13632.184;21429 B13632.255;21532 B13632.185;36025 B13\
    632.217;36471 B13632.188;36487 B13632.218;36703 B13632.189;36025 B13632.256;36487 B13632.192;3\
    6471 B13632.220;36703 B13632.252;42944 B13632.221;43155 B13632.196;43155 B13632.257;43409 B136\
    32.197;36030 B13632.223;36489 B13632.200;36489 B13632.258;36711 B13632.201;42945 B13632.225;43\
    156 B13632.204;43163 B13632.226;43410 B13632.205;42945 B13632.259;43163 B13632.208;43156 B1363\
    2.228;43410 B13632.254;43548 B13632.229;43566 B13632.212;43566 B13632.260;43597 B13632.213"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11804 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-329097) 67108864, degreeTerms% "11804 1;11806 \
    -1;30636 -1;35787 -1;35800 -1;36428 -1;36025 -1;36471 -1;36487 -1;36703 -1;34396 -1;42339 -2;4\
    3107 -1;42944 -1;43155 -2;43409 -1;34400 -1;42345 -1;42353 -1;43108 -1;42945 -1;43156 -1;4316\
    3 -1;43410 -1;36683 -1;43371 -2;43534 -1;43548 -1;43566 -2;43597 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11806 B13632.250;30636 B13632.232;35787 B13632.186;35800 B13632.233;36428 B13632.187;36025 B13\
    632.217;36471 B13632.188;36487 B13632.218;36703 B13632.189;34396 B13632.234;42339 B13632.194;4\
    2339 B13632.261;43107 B13632.195;42944 B13632.221;43155 B13632.196;43155 B13632.257;43409 B136\
    32.197;34400 B13632.236;42345 B13632.202;42353 B13632.237;43108 B13632.203;42945 B13632.225;43\
    156 B13632.204;43163 B13632.226;43410 B13632.205;36683 B13632.238;43371 B13632.210;43371 B1363\
    2.262;43534 B13632.211;43548 B13632.229;43566 B13632.212;43566 B13632.260;43597 B13632.213"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11804 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-329097) 67108864, degreeTerms% "11804 1;11806 \
    -1;30636 -1;35800 -1;35787 -1;36428 -1;36025 -1;36487 -1;36471 -1;36703 -1;34396 -1;42339 -2;4\
    3107 -1;42944 -1;43155 -2;43409 -1;34400 -1;42353 -1;42345 -1;43108 -1;42945 -1;43163 -1;4315\
    6 -1;43410 -1;36683 -1;43371 -2;43534 -1;43548 -1;43566 -2;43597 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11806 B13632.250;30636 B13632.232;35787 B13632.186;35800 B13632.233;36428 B13632.187;36025 B13\
    632.217;36471 B13632.188;36487 B13632.218;36703 B13632.189;34396 B13632.234;42339 B13632.194;4\
    2339 B13632.261;43107 B13632.195;42944 B13632.221;43155 B13632.196;43155 B13632.257;43409 B136\
    32.197;34400 B13632.236;42345 B13632.202;42353 B13632.237;43108 B13632.203;42945 B13632.225;43\
    156 B13632.204;43163 B13632.226;43410 B13632.205;36683 B13632.238;43371 B13632.210;43371 B1363\
    2.262;43534 B13632.211;43548 B13632.229;43566 B13632.212;43566 B13632.260;43597 B13632.213"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13792


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11804 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3912801) 33554432, degreeTerms% "11804 1;11805 \
    -1;30652 -1;35802 -2;36442 -1;36030 -1;36489 -2;36711 -1;34400 -2;42345 -2;42353 -2;43108 -2;4\
    2945 -2;43156 -2;43163 -2;43410 -2;36683 -1;43371 -2;43534 -1;43548 -1;43566 -2;43597 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11805 B13632.214;30652 B13632.249;35802 B13632.198;35802 B13632.263;36442 B13632.199;36030 B13\
    632.223;36489 B13632.200;36489 B13632.258;36711 B13632.201;34400 B13632.236;42345 B13632.202;4\
    2353 B13632.237;43108 B13632.203;42945 B13632.225;43156 B13632.204;43163 B13632.226;43410 B136\
    32.205;34400 B13632.264;42353 B13632.206;42345 B13632.243;43108 B13632.253;42945 B13632.259;43\
    163 B13632.208;43156 B13632.228;43410 B13632.254;36683 B13632.238;43371 B13632.210;43371 B1363\
    2.262;43534 B13632.211;43548 B13632.229;43566 B13632.212;43566 B13632.260;43597 B13632.213"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11809 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-287689) 67108864, degreeTerms% "11809 1;11814 -\
    1;20903 -1;21409 -1;21425 -1;21533 -1;35788 -1;36429 -1;36467 -1;36704 -1;35804 -2;36444 -2;36\
    485 -2;36713 -2;42336 -2;43109 -2;43151 -2;43412 -2;42378 -1;43117 -1;43162 -1;43421 -1;43369 \
    -1;43535 -1;43563 -1;43598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11814 B13632.214;20903 B13632.182;21409 B13632.183;21425 B13632.184;21533 B13632.185;35788 B13\
    632.186;36429 B13632.187;36467 B13632.188;36704 B13632.189;35804 B13632.190;36444 B13632.191;3\
    6485 B13632.192;36713 B13632.193;42336 B13632.194;43109 B13632.195;43151 B13632.196;43412 B136\
    32.197;35804 B13632.198;36444 B13632.199;36485 B13632.200;36713 B13632.201;42336 B13632.202;43\
    109 B13632.203;43151 B13632.204;43412 B13632.205;42378 B13632.206;43117 B13632.207;43162 B1363\
    2.208;43421 B13632.209;43369 B13632.210;43535 B13632.211;43563 B13632.212;43598 B13632.213"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11809 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (188331) 33554432, degreeTerms% "11809 1;1181\
    3 -1;20910 -1;21409 -1;21437 -1;21533 -1;35809 -1;36429 -1;36494 -1;36704 -1;35815 -2;3644\
    4 -2;36505 -2;36713 -2;42348 -2;43109 -2;43175 -2;43412 -2;42387 -1;43117 -1;43182 -1;4342\
    1 -1;43376 -1;43535 -1;43569 -1;43598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11813 B13632.214;20910 B13632.240;21409 B13632.183;21437 B13632.216;21533 B13632.185;35809 B13\
    632.233;36429 B13632.187;36494 B13632.218;36704 B13632.189;35815 B13632.241;36444 B13632.191;3\
    6505 B13632.220;36713 B13632.193;42348 B13632.235;43109 B13632.195;43175 B13632.222;43412 B136\
    32.197;35815 B13632.242;36444 B13632.199;36505 B13632.224;36713 B13632.201;42348 B13632.237;43\
    109 B13632.203;43175 B13632.226;43412 B13632.205;42387 B13632.243;43117 B13632.207;43182 B1363\
    2.228;43421 B13632.209;43376 B13632.239;43535 B13632.211;43569 B13632.230;43598 B13632.213"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11809 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-806261) 16777216, degreeTerms% "11809 1;11812 -\
    1;21030 -1;21425 -1;21437 -1;21533 -1;36002 -1;36467 -1;36494 -1;36704 -1;36015 -2;36485 -2;36\
    505 -2;36713 -2;42926 -2;43151 -2;43175 -2;43412 -2;42934 -1;43162 -1;43182 -1;43421 -1;43545 \
    -1;43563 -1;43569 -1;43598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11812 B13632.214;21030 B13632.215;21425 B13632.184;21437 B13632.216;21533 B13632.185;36002 B13\
    632.217;36467 B13632.188;36494 B13632.218;36704 B13632.189;36015 B13632.219;36485 B13632.192;3\
    6505 B13632.220;36713 B13632.193;42926 B13632.221;43151 B13632.196;43175 B13632.222;43412 B136\
    32.197;36015 B13632.223;36485 B13632.200;36505 B13632.224;36713 B13632.201;42926 B13632.225;43\
    151 B13632.204;43175 B13632.226;43412 B13632.205;42934 B13632.227;43162 B13632.208;43182 B1363\
    2.228;43421 B13632.209;43545 B13632.265;43563 B13632.212;43569 B13632.230;43598 B13632.213"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11809 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-60751) 2097152, degreeTerms% "11809 1;1181\
    1 -1;30633 -1;35788 -1;35809 -1;36429 -1;36002 -1;36467 -1;36494 -1;36704 -1;34393 -2;4233\
    6 -2;42348 -2;43109 -2;42926 -2;43151 -2;43175 -2;43412 -2;36681 -1;43369 -1;43376 -1;4353\
    5 -1;43545 -1;43563 -1;43569 -1;43598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11811 B13632.214;30633 B13632.232;35788 B13632.186;35809 B13632.233;36429 B13632.187;36002 B13\
    632.217;36467 B13632.188;36494 B13632.218;36704 B13632.189;34393 B13632.234;42336 B13632.194;4\
    2348 B13632.235;43109 B13632.195;42926 B13632.221;43151 B13632.196;43175 B13632.222;43412 B136\
    32.197;34393 B13632.236;42336 B13632.202;42348 B13632.237;43109 B13632.203;42926 B13632.225;43\
    151 B13632.204;43175 B13632.226;43412 B13632.205;36681 B13632.238;43369 B13632.210;43376 B1363\
    2.239;43535 B13632.211;43545 B13632.265;43563 B13632.212;43569 B13632.230;43598 B13632.213"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11809 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2450391) 67108864, degreeTerms% "11809 1;11\
    810 -1;30650 -1;35804 -1;35815 -1;36444 -1;36015 -1;36485 -1;36505 -1;36713 -1;34393 -1;42\
    336 -1;42348 -1;43109 -1;42926 -1;43151 -1;43175 -1;43412 -1;34417 -1;42378 -1;42387 -1;43\
    117 -1;42934 -1;43162 -1;43182 -1;43421 -1;36681 -1;43369 -1;43376 -1;43535 -1;43545 -1;43\
    563 -1;43569 -1;43598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11810 B13632.244;30650 B13632.245;35804 B13632.190;35815 B13632.241;36444 B13632.191;36015 B13\
    632.219;36485 B13632.192;36505 B13632.220;36713 B13632.193;34393 B13632.234;42336 B13632.194;4\
    2348 B13632.235;43109 B13632.195;42926 B13632.221;43151 B13632.196;43175 B13632.222;43412 B136\
    32.197;34417 B13632.246;42378 B13632.206;42387 B13632.243;43117 B13632.207;42934 B13632.227;43\
    162 B13632.208;43182 B13632.228;43421 B13632.209;36681 B13632.238;43369 B13632.210;43376 B1363\
    2.239;43535 B13632.211;43545 B13632.265;43563 B13632.212;43569 B13632.230;43598 B13632.213"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2450391) 67108864, degreeTerms% "11809 1;11\
    810 -1;30650 -1;35804 -1;35815 -1;36444 -1;36015 -1;36485 -1;36505 -1;36713 -1;34393 -1;42\
    336 -1;42348 -1;43109 -1;42926 -1;43151 -1;43175 -1;43412 -1;34417 -1;42378 -1;42387 -1;43\
    117 -1;42934 -1;43162 -1;43182 -1;43421 -1;36681 -1;43369 -1;43376 -1;43535 -1;43545 -1;43\
    563 -1;43569 -1;43598 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11815 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (2050413) 33554432, degreeTerms% "11815 1;11821 -\
    1;20904 -1;21410 -1;21426 -1;21534 -1;35789 -1;36430 -1;36469 -1;36706 -1;35803 -1;36443 -1;36\
    483 -1;36712 -1;42340 -1;43110 -1;43152 -1;43413 -1;35805 -1;36445 -1;36486 -1;36714 -1;42346 \
    -1;43111 -1;43153 -1;43414 -1;42362 -1;43116 -1;43161 -1;43420 -1;43372 -1;43536 -1;43564 -1;4\
    3599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11821 B13632.214;20904 B13632.182;21410 B13632.183;21426 B13632.184;21534 B13632.185;35789 B13\
    632.186;36430 B13632.187;36469 B13632.188;36706 B13632.189;35803 B13632.190;36443 B13632.191;3\
    6483 B13632.192;36712 B13632.193;42340 B13632.194;43110 B13632.195;43152 B13632.196;43413 B136\
    32.197;35805 B13632.198;36445 B13632.199;36486 B13632.200;36714 B13632.201;42346 B13632.202;43\
    111 B13632.203;43153 B13632.204;43414 B13632.205;42362 B13632.206;43116 B13632.207;43161 B1363\
    2.208;43420 B13632.209;43372 B13632.210;43536 B13632.211;43564 B13632.212;43599 B13632.213"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11815 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (137165) 16777216, degreeTerms% "11815 1;1182\
    0 -1;20911 -1;21410 -1;21438 -1;21534 -1;35810 -1;36430 -1;36504 -1;36706 -1;35814 -1;3644\
    3 -1;36495 -1;36712 -1;42351 -1;43110 -1;43176 -1;43413 -1;35816 -1;36445 -1;36506 -1;3671\
    4 -1;42357 -1;43111 -1;43181 -1;43414 -1;42365 -1;43116 -1;43177 -1;43420 -1;43379 -1;4353\
    6 -1;43570 -1;43599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11820 B13632.214;20911 B13632.240;21410 B13632.183;21438 B13632.255;21534 B13632.185;35810 B13\
    632.233;36430 B13632.187;36504 B13632.218;36706 B13632.189;35814 B13632.241;36443 B13632.191;3\
    6495 B13632.220;36712 B13632.193;42351 B13632.235;43110 B13632.195;43176 B13632.257;43413 B136\
    32.197;35816 B13632.242;36445 B13632.199;36506 B13632.258;36714 B13632.201;42357 B13632.237;43\
    111 B13632.203;43181 B13632.226;43414 B13632.205;42365 B13632.243;43116 B13632.207;43177 B1363\
    2.228;43420 B13632.209;43379 B13632.239;43536 B13632.211;43570 B13632.260;43599 B13632.213"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11815 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-395325) 8388608, degreeTerms% "11815 1;1181\
    9 -1;21031 -1;21426 -1;21438 -1;21534 -1;36014 -1;36469 -1;36504 -1;36706 -1;36003 -1;3648\
    3 -1;36495 -1;36712 -1;42927 -1;43152 -1;43176 -1;43413 -1;36016 -1;36486 -1;36506 -1;3671\
    4 -1;42933 -1;43153 -1;43181 -1;43414 -1;42928 -1;43161 -1;43177 -1;43420 -1;43546 -1;4356\
    4 -1;43570 -1;43599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11819 B13632.214;21031 B13632.266;21426 B13632.184;21438 B13632.255;21534 B13632.185;36014 B13\
    632.217;36469 B13632.188;36504 B13632.218;36706 B13632.189;36003 B13632.219;36483 B13632.192;3\
    6495 B13632.220;36712 B13632.193;42927 B13632.267;43152 B13632.196;43176 B13632.257;43413 B136\
    32.197;36016 B13632.268;36486 B13632.200;36506 B13632.258;36714 B13632.201;42933 B13632.225;43\
    153 B13632.204;43181 B13632.226;43414 B13632.205;42928 B13632.227;43161 B13632.208;43177 B1363\
    2.228;43420 B13632.209;43546 B13632.269;43564 B13632.212;43570 B13632.260;43599 B13632.213"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11815 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-381195) 33554432, degreeTerms% "11815 1;11\
    818 -1;30637 -1;35789 -1;35810 -1;36430 -1;36014 -1;36469 -1;36504 -1;36706 -1;34397 -1;42\
    340 -1;42351 -1;43110 -1;42927 -1;43152 -1;43176 -1;43413 -1;34401 -1;42346 -1;42357 -1;43\
    111 -1;42933 -1;43153 -1;43181 -1;43414 -1;36684 -1;43372 -1;43379 -1;43536 -1;43546 -1;43\
    564 -1;43570 -1;43599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11818 B13632.214;30637 B13632.232;35789 B13632.186;35810 B13632.233;36430 B13632.187;36014 B13\
    632.217;36469 B13632.188;36504 B13632.218;36706 B13632.189;34397 B13632.234;42340 B13632.194;4\
    2351 B13632.235;43110 B13632.195;42927 B13632.267;43152 B13632.196;43176 B13632.257;43413 B136\
    32.197;34401 B13632.236;42346 B13632.202;42357 B13632.237;43111 B13632.203;42933 B13632.225;43\
    153 B13632.204;43181 B13632.226;43414 B13632.205;36684 B13632.238;43372 B13632.210;43379 B1363\
    2.239;43536 B13632.211;43546 B13632.269;43564 B13632.212;43570 B13632.260;43599 B13632.213"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11815 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3071807) 67108864, degreeTerms% "11815 1;1\
    1817 -1;30641 -1;35803 -1;35814 -1;36443 -1;36003 -1;36483 -1;36495 -1;36712 -1;34397 -1;4\
    2340 -1;42351 -1;43110 -1;42927 -1;43152 -1;43176 -1;43413 -1;34407 -1;42362 -1;42365 -1;4\
    3116 -1;42928 -1;43161 -1;43177 -1;43420 -1;36684 -1;43372 -1;43379 -1;43536 -1;43546 -1;4\
    3564 -1;43570 -1;43599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11817 B13632.214;30641 B13632.245;35803 B13632.190;35814 B13632.241;36443 B13632.191;36003 B13\
    632.219;36483 B13632.192;36495 B13632.220;36712 B13632.193;34397 B13632.234;42340 B13632.194;4\
    2351 B13632.235;43110 B13632.195;42927 B13632.267;43152 B13632.196;43176 B13632.257;43413 B136\
    32.197;34407 B13632.246;42362 B13632.206;42365 B13632.243;43116 B13632.207;42928 B13632.227;43\
    161 B13632.208;43177 B13632.228;43420 B13632.209;36684 B13632.238;43372 B13632.210;43379 B1363\
    2.239;43536 B13632.211;43546 B13632.269;43564 B13632.212;43570 B13632.260;43599 B13632.213"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11815 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-50483) 2097152, degreeTerms% "11815 1;1181\
    6 -1;30653 -1;35805 -1;35816 -1;36445 -1;36016 -1;36486 -1;36506 -1;36714 -1;34401 -1;4234\
    6 -1;42357 -1;43111 -1;42933 -1;43153 -1;43181 -1;43414 -1;34407 -1;42362 -1;42365 -1;4311\
    6 -1;42928 -1;43161 -1;43177 -1;43420 -1;36684 -1;43372 -1;43379 -1;43536 -1;43546 -1;4356\
    4 -1;43570 -1;43599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11816 B13632.214;30653 B13632.249;35805 B13632.198;35816 B13632.242;36445 B13632.199;36016 B13\
    632.268;36486 B13632.200;36506 B13632.258;36714 B13632.201;34401 B13632.236;42346 B13632.202;4\
    2357 B13632.237;43111 B13632.203;42933 B13632.225;43153 B13632.204;43181 B13632.226;43414 B136\
    32.205;34407 B13632.246;42362 B13632.206;42365 B13632.243;43116 B13632.207;42928 B13632.227;43\
    161 B13632.208;43177 B13632.228;43420 B13632.209;36684 B13632.238;43372 B13632.210;43379 B1363\
    2.239;43536 B13632.211;43546 B13632.269;43564 B13632.212;43570 B13632.260;43599 B13632.213"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11822 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-6323) 16777216, degreeTerms% "11822 1;1182\
    6 -1;20912 -1;21414 -1;21434 -1;21535 -1;35818 -1;36447 -1;36491 -1;36716 -1;35821 -2;3645\
    0 -2;36502 -2;36720 -2;42358 -2;43119 -2;43172 -2;43427 -2;42388 -1;43124 -1;43180 -1;4343\
    2 -1;43382 -1;43537 -1;43567 -1;43600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11826 B13632.181;20912 B13632.182;21414 B13632.183;21434 B13632.184;21535 B13632.185;35818 B13\
    632.186;36447 B13632.187;36491 B13632.188;36716 B13632.189;35821 B13632.190;36450 B13632.191;3\
    6502 B13632.192;36720 B13632.193;42358 B13632.194;43119 B13632.195;43172 B13632.196;43427 B136\
    32.197;35821 B13632.198;36450 B13632.199;36502 B13632.200;36720 B13632.201;42358 B13632.202;43\
    119 B13632.203;43172 B13632.204;43427 B13632.205;42388 B13632.206;43124 B13632.207;43180 B1363\
    2.208;43432 B13632.209;43382 B13632.210;43537 B13632.211;43567 B13632.212;43600 B13632.213"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-6323) 16777216, degreeTerms% "11822 1;1182\
    6 -1;20912 -1;21414 -1;21434 -1;21535 -1;35818 -1;36447 -1;36491 -1;36716 -1;35821 -2;3645\
    0 -2;36502 -2;36720 -2;42358 -2;43119 -2;43172 -2;43427 -2;42388 -1;43124 -1;43180 -1;4343\
    2 -1;43382 -1;43537 -1;43567 -1;43600 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11822 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3550727) 33554432, degreeTerms% "11822 1;1\
    1825 -1;21026 -1;21434 -2;21535 -1;35998 -1;36491 -2;36716 -1;36011 -2;36502 -4;36720 -2;4\
    2922 -2;43172 -4;43427 -2;42931 -1;43180 -2;43432 -1;43543 -1;43567 -2;43600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11825 B13632.214;21026 B13632.215;21434 B13632.184;21434 B13632.216;21535 B13632.185;35998 B13\
    632.217;36491 B13632.188;36491 B13632.218;36716 B13632.189;36011 B13632.219;36502 B13632.192;3\
    6502 B13632.220;36720 B13632.193;42922 B13632.221;43172 B13632.196;43172 B13632.222;43427 B136\
    32.197;36011 B13632.223;36502 B13632.200;36502 B13632.224;36720 B13632.201;42922 B13632.225;43\
    172 B13632.204;43172 B13632.226;43427 B13632.205;42931 B13632.227;43180 B13632.208;43180 B1363\
    2.228;43432 B13632.209;43543 B13632.265;43567 B13632.212;43567 B13632.230;43600 B13632.213"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13808


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11822 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4749035) 67108864, degreeTerms% "11822 1;11824 \
    -1;30639 -1;35818 -2;36447 -1;35998 -1;36491 -2;36716 -1;34403 -2;42358 -4;43119 -2;42922 -2;4\
    3172 -4;43427 -2;36686 -1;43382 -2;43537 -1;43543 -1;43567 -2;43600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11824 B13632.214;30639 B13632.232;35818 B13632.186;35818 B13632.233;36447 B13632.187;35998 B13\
    632.217;36491 B13632.188;36491 B13632.218;36716 B13632.189;34403 B13632.234;42358 B13632.194;4\
    2358 B13632.235;43119 B13632.195;42922 B13632.221;43172 B13632.196;43172 B13632.222;43427 B136\
    32.197;34403 B13632.236;42358 B13632.202;42358 B13632.237;43119 B13632.203;42922 B13632.225;43\
    172 B13632.204;43172 B13632.226;43427 B13632.205;36686 B13632.238;43382 B13632.210;43382 B1363\
    2.239;43537 B13632.211;43543 B13632.265;43567 B13632.212;43567 B13632.230;43600 B13632.213"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11822 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3158049) 67108864, degreeTerms% "11822 1;11823 \
    -1;30655 -1;35821 -2;36450 -1;36011 -1;36502 -2;36720 -1;34403 -1;42358 -2;43119 -1;42922 -1;4\
    3172 -2;43427 -1;34419 -1;42388 -2;43124 -1;42931 -1;43180 -2;43432 -1;36686 -1;43382 -2;4353\
    7 -1;43543 -1;43567 -2;43600 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11823 B13632.244;30655 B13632.245;35821 B13632.190;35821 B13632.241;36450 B13632.191;36011 B13\
    632.219;36502 B13632.192;36502 B13632.220;36720 B13632.193;34403 B13632.234;42358 B13632.194;4\
    2358 B13632.235;43119 B13632.195;42922 B13632.221;43172 B13632.196;43172 B13632.222;43427 B136\
    32.197;34419 B13632.246;42388 B13632.206;42388 B13632.243;43124 B13632.207;42931 B13632.227;43\
    180 B13632.208;43180 B13632.228;43432 B13632.209;36686 B13632.238;43382 B13632.210;43382 B1363\
    2.239;43537 B13632.211;43543 B13632.265;43567 B13632.212;43567 B13632.230;43600 B13632.213"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3158049) 67108864, degreeTerms% "11822 1;11823 \
    -1;30655 -1;35821 -2;36450 -1;36011 -1;36502 -2;36720 -1;34403 -1;42358 -2;43119 -1;42922 -1;4\
    3172 -2;43427 -1;34419 -1;42388 -2;43124 -1;42931 -1;43180 -2;43432 -1;36686 -1;43382 -2;4353\
    7 -1;43543 -1;43567 -2;43600 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11827 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (146821) 33554432, degreeTerms% "11827 1;1183\
    1 -1;20913 -1;21415 -1;21435 -1;21536 -1;35819 -2;36448 -2;36493 -2;36718 -2;42360 -1;4312\
    0 -1;43173 -1;43428 -1;35822 -1;36451 -1;36503 -1;36721 -1;42366 -2;43121 -2;43174 -2;4342\
    9 -2;43383 -1;43538 -1;43568 -1;43601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11831 B13632.181;20913 B13632.182;21415 B13632.183;21435 B13632.184;21536 B13632.185;35819 B13\
    632.186;36448 B13632.187;36493 B13632.188;36718 B13632.189;35819 B13632.190;36448 B13632.191;3\
    6493 B13632.192;36718 B13632.193;42360 B13632.194;43120 B13632.195;43173 B13632.196;43428 B136\
    32.197;35822 B13632.198;36451 B13632.199;36503 B13632.200;36721 B13632.201;42366 B13632.202;43\
    121 B13632.203;43174 B13632.204;43429 B13632.205;42366 B13632.206;43121 B13632.207;43174 B1363\
    2.208;43429 B13632.209;43383 B13632.210;43538 B13632.211;43568 B13632.212;43601 B13632.213"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (146821) 33554432, degreeTerms% "11827 1;1183\
    1 -1;20913 -1;21415 -1;21435 -1;21536 -1;35819 -2;36448 -2;36493 -2;36718 -2;42360 -1;4312\
    0 -1;43173 -1;43428 -1;35822 -1;36451 -1;36503 -1;36721 -1;42366 -2;43121 -2;43174 -2;4342\
    9 -2;43383 -1;43538 -1;43568 -1;43601 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11827 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1488745) 67108864, degreeTerms% "11827 1;11830 \
    -1;21027 -1;21435 -2;21536 -1;36000 -2;36493 -4;36718 -2;42923 -1;43173 -2;43428 -1;36012 -1;3\
    6503 -2;36721 -1;42924 -2;43174 -4;43429 -2;43544 -1;43568 -2;43601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11830 B13632.214;21027 B13632.215;21435 B13632.184;21435 B13632.216;21536 B13632.185;36000 B13\
    632.217;36493 B13632.188;36493 B13632.218;36718 B13632.189;36000 B13632.219;36493 B13632.192;3\
    6493 B13632.220;36718 B13632.193;42923 B13632.221;43173 B13632.196;43173 B13632.222;43428 B136\
    32.197;36012 B13632.223;36503 B13632.200;36503 B13632.224;36721 B13632.201;42924 B13632.225;43\
    174 B13632.204;43174 B13632.226;43429 B13632.205;42924 B13632.227;43174 B13632.208;43174 B1363\
    2.228;43429 B13632.209;43544 B13632.265;43568 B13632.212;43568 B13632.230;43601 B13632.213"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11827 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1766917) 67108864, degreeTerms% "11827 1;11829 \
    -1;30642 -1;35819 -2;36448 -1;36000 -1;36493 -2;36718 -1;34405 -1;42360 -2;43120 -1;42923 -1;4\
    3173 -2;43428 -1;34408 -1;42366 -2;43121 -1;42924 -1;43174 -2;43429 -1;36688 -1;43383 -2;4353\
    8 -1;43544 -1;43568 -2;43601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11829 B13632.248;30642 B13632.232;35819 B13632.186;35819 B13632.233;36448 B13632.187;36000 B13\
    632.217;36493 B13632.188;36493 B13632.218;36718 B13632.189;34405 B13632.234;42360 B13632.194;4\
    2360 B13632.235;43120 B13632.195;42923 B13632.221;43173 B13632.196;43173 B13632.222;43428 B136\
    32.197;34408 B13632.236;42366 B13632.202;42366 B13632.237;43121 B13632.203;42924 B13632.225;43\
    174 B13632.204;43174 B13632.226;43429 B13632.205;36688 B13632.238;43383 B13632.210;43383 B1363\
    2.239;43538 B13632.211;43544 B13632.265;43568 B13632.212;43568 B13632.230;43601 B13632.213"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1766917) 67108864, degreeTerms% "11827 1;11829 \
    -1;30642 -1;35819 -2;36448 -1;36000 -1;36493 -2;36718 -1;34405 -1;42360 -2;43120 -1;42923 -1;4\
    3173 -2;43428 -1;34408 -1;42366 -2;43121 -1;42924 -1;43174 -2;43429 -1;36688 -1;43383 -2;4353\
    8 -1;43544 -1;43568 -2;43601 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4061, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11827 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-670055) 16777216, degreeTerms% "11827 1;11828 -\
    1;30656 -1;35822 -2;36451 -1;36012 -1;36503 -2;36721 -1;34408 -2;42366 -4;43121 -2;42924 -2;43\
    174 -4;43429 -2;36688 -1;43383 -2;43538 -1;43544 -1;43568 -2;43601 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11828 B13632.214;30656 B13632.249;35822 B13632.198;35822 B13632.242;36451 B13632.199;36012 B13\
    632.223;36503 B13632.200;36503 B13632.224;36721 B13632.201;34408 B13632.236;42366 B13632.202;4\
    2366 B13632.237;43121 B13632.203;42924 B13632.225;43174 B13632.204;43174 B13632.226;43429 B136\
    32.205;34408 B13632.246;42366 B13632.206;42366 B13632.243;43121 B13632.207;42924 B13632.227;43\
    174 B13632.208;43174 B13632.228;43429 B13632.209;36688 B13632.238;43383 B13632.210;43383 B1363\
    2.239;43538 B13632.211;43544 B13632.265;43568 B13632.212;43568 B13632.230;43601 B13632.213"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04061.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11832 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-144793) 16777216, degreeTerms% "11832 1;11836 -\
    1;20914 -1;21443 -1;21450 -1;21537 -1;35825 -3;36515 -3;36526 -3;36724 -3;42872 -3;43193 -3;43\
    204 -3;43436 -3;43518 -1;43571 -1;43579 -1;43617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11836 B13632.270;20914 B13632.271;21443 B13632.272;21450 B13632.273;21537 B13632.274;35825 B13\
    632.275;36515 B13632.276;36526 B13632.277;36724 B13632.278;35825 B13632.279;36515 B13632.280;3\
    6526 B13632.281;36724 B13632.282;42872 B13632.283;43193 B13632.284;43204 B13632.285;43436 B136\
    32.286;35825 B13632.287;36515 B13632.288;36526 B13632.289;36724 B13632.290;42872 B13632.291;43\
    193 B13632.292;43204 B13632.293;43436 B13632.294;42872 B13632.295;43193 B13632.296;43204 B1363\
    2.297;43436 B13632.298;43518 B13632.299;43571 B13632.300;43579 B13632.301;43617 B13632.302"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11832 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-653667) 33554432, degreeTerms% "11832 1;11835 \
    -1;21041 -1;21443 -1;21477 -1;21537 -1;36033 -3;36515 -3;36587 -3;36724 -3;42953 -3;43193 -3;4\
    3269 -3;43436 -3;43549 -1;43571 -1;43602 -1;43617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11835 B13632.270;21041 B13632.303;21443 B13632.272;21477 B13632.304;21537 B13632.274;36033 B13\
    632.305;36515 B13632.276;36587 B13632.306;36724 B13632.278;36033 B13632.307;36515 B13632.280;3\
    6587 B13632.308;36724 B13632.282;42953 B13632.309;43193 B13632.284;43269 B13632.310;43436 B136\
    32.286;36033 B13632.311;36515 B13632.288;36587 B13632.312;36724 B13632.290;42953 B13632.313;43\
    193 B13632.292;43269 B13632.314;43436 B13632.294;42953 B13632.315;43193 B13632.296;43269 B1363\
    2.316;43436 B13632.298;43549 B13632.317;43571 B13632.300;43602 B13632.318;43617 B13632.302"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11832 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (85431) 16777216, degreeTerms% "11832 1;1183\
    4 -1;21059 -1;21450 -1;21477 -1;21537 -1;36070 -3;36526 -3;36587 -3;36724 -3;42991 -3;4320\
    4 -3;43269 -3;43436 -3;43553 -1;43579 -1;43602 -1;43617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11834 B13632.270;21059 B13632.319;21450 B13632.273;21477 B13632.304;21537 B13632.274;36070 B13\
    632.320;36526 B13632.277;36587 B13632.306;36724 B13632.278;36070 B13632.321;36526 B13632.281;3\
    6587 B13632.308;36724 B13632.282;42991 B13632.322;43204 B13632.285;43269 B13632.310;43436 B136\
    32.286;36070 B13632.323;36526 B13632.289;36587 B13632.312;36724 B13632.290;42991 B13632.324;43\
    204 B13632.293;43269 B13632.314;43436 B13632.294;42991 B13632.325;43204 B13632.297;43269 B1363\
    2.316;43436 B13632.298;43553 B13632.326;43579 B13632.301;43602 B13632.318;43617 B13632.302"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11832 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-812995) 67108864, degreeTerms% "11832 1;11833 \
    -1;35640 -1;35825 -1;36033 -1;36515 -1;36070 -1;36526 -1;36587 -1;36724 -1;40578 -2;42872 -2;4\
    2953 -2;43193 -2;42991 -2;43204 -2;43269 -2;43436 -2;43385 -1;43518 -1;43549 -1;43571 -1;4355\
    3 -1;43579 -1;43602 -1;43617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11833 B13632.327;35640 B13632.328;35825 B13632.275;36033 B13632.305;36515 B13632.276;36070 B13\
    632.320;36526 B13632.277;36587 B13632.306;36724 B13632.278;40578 B13632.329;42872 B13632.283;4\
    2953 B13632.309;43193 B13632.284;42991 B13632.322;43204 B13632.285;43269 B13632.310;43436 B136\
    32.286;40578 B13632.330;42872 B13632.291;42953 B13632.313;43193 B13632.292;42991 B13632.324;43\
    204 B13632.293;43269 B13632.314;43436 B13632.294;43385 B13632.331;43518 B13632.299;43549 B1363\
    2.317;43571 B13632.300;43553 B13632.326;43579 B13632.301;43602 B13632.318;43617 B13632.302"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-812995) 67108864, degreeTerms% "11832 1;11833 \
    -1;35640 -1;35825 -1;36033 -1;36515 -1;36070 -1;36526 -1;36587 -1;36724 -1;40578 -2;42872 -2;4\
    2953 -2;43193 -2;42991 -2;43204 -2;43269 -2;43436 -2;43385 -1;43518 -1;43549 -1;43571 -1;4355\
    3 -1;43579 -1;43602 -1;43617 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-812995) 67108864, degreeTerms% "11832 1;11833 \
    -1;35640 -1;35825 -1;36033 -1;36515 -1;36070 -1;36526 -1;36587 -1;36724 -1;40578 -2;42872 -2;4\
    2953 -2;43193 -2;42991 -2;43204 -2;43269 -2;43436 -2;43385 -1;43518 -1;43549 -1;43571 -1;4355\
    3 -1;43579 -1;43602 -1;43617 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11837 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-16735) 67108864, degreeTerms% "11837 1;11840 -\
    1;20915 -1;21444 -2;21538 -1;35826 -3;36516 -6;36725 -3;42873 -3;43194 -6;43437 -3;43519 -1;43\
    573 -2;43618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11840 B13632.270;20915 B13632.271;21444 B13632.272;21444 B13632.273;21538 B13632.274;35826 B13\
    632.275;36516 B13632.276;36516 B13632.277;36725 B13632.278;35826 B13632.279;36516 B13632.280;3\
    6516 B13632.281;36725 B13632.282;42873 B13632.283;43194 B13632.284;43194 B13632.285;43437 B136\
    32.286;35826 B13632.287;36516 B13632.288;36516 B13632.289;36725 B13632.290;42873 B13632.291;43\
    194 B13632.292;43194 B13632.293;43437 B13632.294;42873 B13632.295;43194 B13632.296;43194 B1363\
    2.297;43437 B13632.298;43519 B13632.299;43573 B13632.300;43573 B13632.301;43618 B13632.302"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13808
end
end
