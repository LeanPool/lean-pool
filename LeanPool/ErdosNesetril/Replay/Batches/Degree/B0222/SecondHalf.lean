/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.Degree.B0222.FirstHalf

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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows13824
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows14400
public import LeanPool.ErdosNesetril.Replay.Keys.P008
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P057

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section
section
section
section
end
end

/- ENReplay.Batches.Degree.B0225 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14400


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1512761) 67108864, degreeTerms% "03666 1;03672 \
    -1;09463 -1;14312 -1;11644 -1;15310 -1;11675 -1;15348 -1;11913 -1;15718 -1;14263 -1;15674 -1;1\
    5296 -1;15844 -1;15339 -1;15862 -1;15710 -1;15897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03672 B14400.0;09463 B14400.1;11644 B14400.2;11675 B14400.3;11913 B14400.4;14263 B14400.5;1529\
    6 B14400.6;15339 B14400.7;15710 B14400.8;14312 B14400.9;15310 B14400.10;15348 B14400.11;15718 \
    B14400.12;15674 B14400.13;15844 B14400.14;15862 B14400.15;15897 B14400.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-168483) 67108864, degreeTerms% "03666 1;03669 -\
    1;12157 -1;14366 -1;14059 -1;15524 -1;14131 -1;15586 -1;15266 -1;15824 -1;14263 -1;15674 -1;15\
    296 -1;15844 -1;15339 -1;15862 -1;15710 -1;15897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03669 B14400.0;12157 B14400.17;14059 B14400.18;14131 B14400.19;15266 B14400.20;14263 B14400.5;\
    15296 B14400.6;15339 B14400.7;15710 B14400.8;14366 B14400.21;15524 B14400.22;15586 B14400.23;1\
    5824 B14400.24;15674 B14400.13;15844 B14400.14;15862 B14400.15;15897 B14400.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-92507) 67108864, degreeTerms% "12210 1;1221\
    6 -1;21606 -1;23405 -1;23408 -1;31131 -1;23418 -1;31135 -1;31140 -1;38001 -1;23442 -1;3122\
    3 -1;31231 -1;38090 -1;31242 -1;38094 -1;38102 -1;43715 -1;43794 -1;44022 -1;44024 -1;4428\
    3 -1;44030 -1;44286 -1;44289 -1;44594 -1;44080 -1;44460 -1;44465 -1;44671 -1;44470 -1;4467\
    4 -1;44677 -1;44759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12216 B14400.25;21606 B14400.26;23405 B14400.27;23408 B14400.28;31131 B14400.29;23418 B14400.3\
    0;31135 B14400.31;31140 B14400.32;38001 B14400.33;23442 B14400.34;31223 B14400.35;31231 B14400\
    .36;38090 B14400.37;31242 B14400.38;38094 B14400.39;38102 B14400.40;43715 B14400.41;43794 B144\
    00.42;44022 B14400.43;44024 B14400.44;44283 B14400.45;44030 B14400.46;44286 B14400.47;44289 B1\
    4400.48;44594 B14400.49;44080 B14400.50;44460 B14400.51;44465 B14400.52;44671 B14400.53;44470 \
    B14400.54;44674 B14400.55;44677 B14400.56;44759 B14400.57"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (228225) 33554432, degreeTerms% "12210 1;1221\
    5 -1;22622 -1;23405 -1;28960 -1;31131 -1;28977 -1;31135 -1;35866 -1;38001 -1;30804 -1;3122\
    3 -1;37953 -1;38090 -1;37959 -1;38094 -1;43694 -1;43715 -1;38613 -1;44022 -1;41495 -1;4428\
    3 -1;41503 -1;44286 -1;42898 -1;44594 -1;44388 -1;44460 -1;44627 -1;44671 -1;44630 -1;4467\
    4 -1;44713 -1;44759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12215 B14400.25;22622 B14400.58;23405 B14400.27;28960 B14400.59;31131 B14400.29;28977 B14400.6\
    0;31135 B14400.31;35866 B14400.61;38001 B14400.33;30804 B14400.62;31223 B14400.35;37953 B14400\
    .63;38090 B14400.37;37959 B14400.64;38094 B14400.39;43694 B14400.65;43715 B14400.41;38613 B144\
    00.66;44022 B14400.43;41495 B14400.67;44283 B14400.45;41503 B14400.68;44286 B14400.47;42898 B1\
    4400.69;44594 B14400.49;44388 B14400.70;44460 B14400.51;44627 B14400.71;44671 B14400.53;44630 \
    B14400.72;44674 B14400.55;44713 B14400.73;44759 B14400.57"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (369509) 67108864, degreeTerms% "12210 1;1221\
    4 -1;22628 -1;23408 -1;28960 -1;31131 -1;28984 -1;31140 -1;35866 -1;38001 -1;30812 -1;3123\
    1 -1;37953 -1;38090 -1;37970 -1;38102 -1;43694 -1;43715 -1;38619 -1;44024 -1;41495 -1;4428\
    3 -1;41509 -1;44289 -1;42898 -1;44594 -1;44393 -1;44465 -1;44627 -1;44671 -1;44633 -1;4467\
    7 -1;44713 -1;44759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12214 B14400.25;22628 B14400.74;23408 B14400.28;28960 B14400.59;31131 B14400.29;28984 B14400.7\
    5;31140 B14400.32;35866 B14400.61;38001 B14400.33;30812 B14400.76;31231 B14400.36;37953 B14400\
    .63;38090 B14400.37;37970 B14400.77;38102 B14400.40;43694 B14400.65;43715 B14400.41;38619 B144\
    00.78;44024 B14400.44;41495 B14400.67;44283 B14400.45;41509 B14400.79;44289 B14400.48;42898 B1\
    4400.69;44594 B14400.49;44393 B14400.80;44465 B14400.52;44627 B14400.71;44671 B14400.53;44633 \
    B14400.81;44677 B14400.56;44713 B14400.73;44759 B14400.57"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-624193) 67108864, degreeTerms% "12210 1;12213 -\
    1;22651 -1;23418 -1;28977 -1;31135 -1;28984 -1;31140 -1;35866 -1;38001 -1;30823 -1;31242 -1;37\
    959 -1;38094 -1;37970 -1;38102 -1;43694 -1;43715 -1;38654 -1;44030 -1;41503 -1;44286 -1;41509 \
    -1;44289 -1;42898 -1;44594 -1;44398 -1;44470 -1;44630 -1;44674 -1;44633 -1;44677 -1;44713 -1;4\
    4759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12213 B14400.25;22651 B14400.82;23418 B14400.30;28977 B14400.60;31135 B14400.31;28984 B14400.7\
    5;31140 B14400.32;35866 B14400.61;38001 B14400.33;30823 B14400.83;31242 B14400.38;37959 B14400\
    .64;38094 B14400.39;37970 B14400.77;38102 B14400.40;43694 B14400.65;43715 B14400.41;38654 B144\
    00.84;44030 B14400.46;41503 B14400.68;44286 B14400.47;41509 B14400.79;44289 B14400.48;42898 B1\
    4400.69;44594 B14400.49;44398 B14400.85;44470 B14400.54;44630 B14400.72;44674 B14400.55;44633 \
    B14400.81;44677 B14400.56;44713 B14400.73;44759 B14400.57"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (194259) 33554432, degreeTerms% "12210 1;1221\
    2 -1;23175 -1;23442 -1;30804 -1;31223 -1;30812 -1;31231 -1;37953 -1;38090 -1;30823 -1;3124\
    2 -1;37959 -1;38094 -1;37970 -1;38102 -1;43694 -1;43715 -1;44040 -1;44080 -1;44388 -1;4446\
    0 -1;44393 -1;44465 -1;44627 -1;44671 -1;44398 -1;44470 -1;44630 -1;44674 -1;44633 -1;4467\
    7 -1;44713 -1;44759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12212 B14400.25;23175 B14400.86;23442 B14400.34;30804 B14400.62;31223 B14400.35;30812 B14400.7\
    6;31231 B14400.36;37953 B14400.63;38090 B14400.37;30823 B14400.83;31242 B14400.38;37959 B14400\
    .64;38094 B14400.39;37970 B14400.77;38102 B14400.40;43694 B14400.65;43715 B14400.41;44040 B144\
    00.87;44080 B14400.50;44388 B14400.70;44460 B14400.51;44393 B14400.80;44465 B14400.52;44627 B1\
    4400.71;44671 B14400.53;44398 B14400.85;44470 B14400.54;44630 B14400.72;44674 B14400.55;44633 \
    B14400.81;44677 B14400.56;44713 B14400.73;44759 B14400.57"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-620163) 67108864, degreeTerms% "12210 1;12211 -\
    1;37864 -1;43794 -1;38613 -1;44022 -1;38619 -1;44024 -1;41495 -1;44283 -1;38654 -1;44030 -1;41\
    503 -1;44286 -1;41509 -1;44289 -1;42898 -1;44594 -1;44040 -1;44080 -1;44388 -1;44460 -1;44393 \
    -1;44465 -1;44627 -1;44671 -1;44398 -1;44470 -1;44630 -1;44674 -1;44633 -1;44677 -1;44713 -1;4\
    4759 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12211 B14400.25;37864 B14400.88;43794 B14400.42;38613 B14400.66;44022 B14400.43;38619 B14400.7\
    8;44024 B14400.44;41495 B14400.67;44283 B14400.45;38654 B14400.84;44030 B14400.46;41503 B14400\
    .68;44286 B14400.47;41509 B14400.79;44289 B14400.48;42898 B14400.69;44594 B14400.49;44040 B144\
    00.87;44080 B14400.50;44388 B14400.70;44460 B14400.51;44393 B14400.80;44465 B14400.52;44627 B1\
    4400.71;44671 B14400.53;44398 B14400.85;44470 B14400.54;44630 B14400.72;44674 B14400.55;44633 \
    B14400.81;44677 B14400.56;44713 B14400.73;44759 B14400.57"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-838929) 33554432, degreeTerms% "03687 1;03688 -\
    1;12222 -1;14169 -2;15285 -1;14200 -1;15334 -2;15730 -1;14372 -1;15593 -2;15829 -1;15562 -1;15\
    858 -2;15906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03688 B14400.0;12222 B14400.89;14169 B14400.90;14169 B14400.91;15285 B14400.92;14200 B14400.9;\
    15334 B14400.10;15334 B14400.11;15730 B14400.12;14372 B14400.93;15593 B14400.22;15593 B14400.2\
    3;15829 B14400.94;15562 B14400.13;15858 B14400.14;15858 B14400.15;15906 B14400.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (127543) 33554432, degreeTerms% "03687 1;0369\
    7 -1;09397 -1;14169 -1;11632 -1;15285 -1;11662 -1;15334 -1;11919 -1;15730 -1;14138 -1;1559\
    3 -1;15279 -1;15829 -1;15321 -1;15858 -1;15723 -1;15906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03697 B14400.95;09397 B14400.96;11632 B14400.97;11662 B14400.2;11919 B14400.4;14138 B14400.18;\
    15279 B14400.98;15321 B14400.6;15723 B14400.8;14169 B14400.90;15285 B14400.92;15334 B14400.10;\
    15730 B14400.12;15593 B14400.22;15829 B14400.94;15858 B14400.14;15906 B14400.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (127543) 33554432, degreeTerms% "03687 1;03697 -\
    1;09397 -1;14169 -1;11632 -1;15285 -1;11662 -1;15334 -1;11919 -1;15730 -1;14138 -1;15593 -1;15\
    279 -1;15829 -1;15321 -1;15858 -1;15723 -1;15906 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-195467) 33554432, degreeTerms% "03687 1;03693 \
    -1;09421 -1;14200 -1;11662 -2;15334 -2;11919 -1;15730 -1;14091 -1;15562 -1;15321 -2;15858 -2;1\
    5723 -1;15906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03693 B14400.0;09421 B14400.1;11662 B14400.2;11662 B14400.3;11919 B14400.4;14091 B14400.5;1532\
    1 B14400.6;15321 B14400.7;15723 B14400.8;14200 B14400.9;15334 B14400.10;15334 B14400.11;15730 \
    B14400.12;15562 B14400.13;15858 B14400.14;15858 B14400.15;15906 B14400.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-403853) 67108864, degreeTerms% "03687 1;03690 \
    -1;12170 -1;14372 -1;14138 -2;15593 -2;15279 -1;15829 -1;14091 -1;15562 -1;15321 -2;15858 -2;1\
    5723 -1;15906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03690 B14400.0;12170 B14400.99;14138 B14400.18;14138 B14400.19;15279 B14400.98;14091 B14400.5;\
    15321 B14400.6;15321 B14400.7;15723 B14400.8;14372 B14400.93;15593 B14400.22;15593 B14400.23;1\
    5829 B14400.94;15562 B14400.13;15858 B14400.14;15858 B14400.15;15906 B14400.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (42235) 67108864, degreeTerms% "12217 1;1222\
    2 -1;21607 -1;23409 -2;31133 -1;23412 -1;31138 -2;38003 -1;23443 -1;31232 -2;38092 -1;3122\
    7 -1;38096 -2;43717 -1;43795 -1;44025 -2;44284 -1;44027 -1;44288 -2;44595 -1;44081 -1;4446\
    6 -2;44672 -1;44462 -1;44676 -2;44760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12222 B14400.25;21607 B14400.26;23409 B14400.27;23409 B14400.28;31133 B14400.29;23412 B14400.3\
    0;31138 B14400.31;31138 B14400.32;38003 B14400.33;23443 B14400.100;31232 B14400.35;31232 B1440\
    0.36;38092 B14400.37;31227 B14400.38;38096 B14400.101;38096 B14400.102;43717 B14400.41;43795 B\
    14400.42;44025 B14400.43;44025 B14400.44;44284 B14400.45;44027 B14400.46;44288 B14400.47;4428\
    8 B14400.48;44595 B14400.49;44081 B14400.103;44466 B14400.51;44466 B14400.52;44672 B14400.53;4\
    4462 B14400.54;44676 B14400.104;44676 B14400.105;44760 B14400.57"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (45351) 33554432, degreeTerms% "12217 1;1222\
    1 -1;22629 -1;23409 -1;28964 -1;31133 -1;28980 -1;31138 -1;35868 -1;38003 -1;30813 -1;3123\
    2 -1;37956 -1;38092 -1;37962 -1;38096 -1;43695 -1;43717 -1;38621 -1;44025 -1;41497 -1;4428\
    4 -1;41507 -1;44288 -1;42900 -1;44595 -1;44394 -1;44466 -1;44628 -1;44672 -1;44632 -1;4467\
    6 -1;44714 -1;44760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12221 B14400.106;22629 B14400.58;23409 B14400.27;28964 B14400.59;31133 B14400.29;28980 B14400.\
    60;31138 B14400.31;35868 B14400.61;38003 B14400.33;30813 B14400.62;31232 B14400.35;37956 B1440\
    0.63;38092 B14400.37;37962 B14400.107;38096 B14400.101;43695 B14400.65;43717 B14400.41;38621 B\
    14400.66;44025 B14400.43;41497 B14400.67;44284 B14400.45;41507 B14400.68;44288 B14400.47;4290\
    0 B14400.69;44595 B14400.49;44394 B14400.70;44466 B14400.51;44628 B14400.71;44672 B14400.53;44\
    632 B14400.108;44676 B14400.104;44714 B14400.73;44760 B14400.57"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (45351) 33554432, degreeTerms% "12217 1;1222\
    1 -1;22629 -1;23409 -1;28964 -1;31133 -1;28980 -1;31138 -1;35868 -1;38003 -1;30813 -1;3123\
    2 -1;37956 -1;38092 -1;37962 -1;38096 -1;43695 -1;43717 -1;38621 -1;44025 -1;41497 -1;4428\
    4 -1;41507 -1;44288 -1;42900 -1;44595 -1;44394 -1;44466 -1;44628 -1;44672 -1;44632 -1;4467\
    6 -1;44714 -1;44760 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14416


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (856987) 67108864, degreeTerms% "12217 1;1222\
    0 -1;22634 -1;23412 -1;28980 -2;31138 -2;35868 -1;38003 -1;30808 -1;31227 -1;37962 -2;3809\
    6 -2;43695 -1;43717 -1;38634 -1;44027 -1;41507 -2;44288 -2;42900 -1;44595 -1;44390 -1;4446\
    2 -1;44632 -2;44676 -2;44714 -1;44760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12220 B14400.25;22634 B14400.82;23412 B14400.30;28980 B14400.60;31138 B14400.31;28980 B14400.7\
    5;31138 B14400.32;35868 B14400.61;38003 B14400.33;30808 B14400.83;31227 B14400.38;37962 B14400\
    .107;38096 B14400.101;37962 B14400.109;38096 B14400.102;43695 B14400.65;43717 B14400.41;38634 \
    B14400.84;44027 B14400.46;41507 B14400.68;44288 B14400.47;41507 B14400.79;44288 B14400.48;4290\
    0 B14400.69;44595 B14400.49;44390 B14400.85;44462 B14400.54;44632 B14400.108;44676 B14400.104;\
    44632 B14400.110;44676 B14400.105;44714 B14400.73;44760 B14400.57"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (70081) 8388608, degreeTerms% "12217 1;12219 \
    -1;23176 -1;23443 -1;30813 -2;31232 -2;37956 -1;38092 -1;30808 -1;31227 -1;37962 -2;38096 \
    -2;43695 -1;43717 -1;44041 -1;44081 -1;44394 -2;44466 -2;44628 -1;44672 -1;44390 -1;44462 \
    -1;44632 -2;44676 -2;44714 -1;44760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12219 B14400.25;23176 B14400.111;23443 B14400.100;30813 B14400.62;31232 B14400.35;30813 B14400\
    .76;31232 B14400.36;37956 B14400.63;38092 B14400.37;30808 B14400.83;31227 B14400.38;37962 B144\
    00.107;38096 B14400.101;37962 B14400.109;38096 B14400.102;43695 B14400.65;43717 B14400.41;4404\
    1 B14400.112;44081 B14400.103;44394 B14400.70;44466 B14400.51;44394 B14400.80;44466 B14400.52;\
    44628 B14400.71;44672 B14400.53;44390 B14400.85;44462 B14400.54;44632 B14400.108;44676 B14400.\
    104;44632 B14400.110;44676 B14400.105;44714 B14400.73;44760 B14400.57"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-589399) 33554432, degreeTerms% "12217 1;12218 -\
    1;37866 -1;43795 -1;38621 -2;44025 -2;41497 -1;44284 -1;38634 -1;44027 -1;41507 -2;44288 -2;42\
    900 -1;44595 -1;44041 -1;44081 -1;44394 -2;44466 -2;44628 -1;44672 -1;44390 -1;44462 -1;44632 \
    -2;44676 -2;44714 -1;44760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12218 B14400.25;37866 B14400.88;43795 B14400.42;38621 B14400.66;44025 B14400.43;38621 B14400.7\
    8;44025 B14400.44;41497 B14400.67;44284 B14400.45;38634 B14400.84;44027 B14400.46;41507 B14400\
    .68;44288 B14400.47;41507 B14400.79;44288 B14400.48;42900 B14400.69;44595 B14400.49;44041 B144\
    00.112;44081 B14400.103;44394 B14400.70;44466 B14400.51;44394 B14400.80;44466 B14400.52;44628 \
    B14400.71;44672 B14400.53;44390 B14400.85;44462 B14400.54;44632 B14400.108;44676 B14400.104;44\
    632 B14400.110;44676 B14400.105;44714 B14400.73;44760 B14400.57"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1902651) 67108864, degreeTerms% "03703 1;03704 \
    -1;12228 -1;14175 -1;14319 -2;15363 -2;15415 -1;15781 -1;14331 -1;15512 -1;15636 -2;15834 -2;1\
    5876 -1;15912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03704 B14400.0;12228 B14400.89;14175 B14400.90;14319 B14400.91;15363 B14400.113;14319 B14\
      400.9;15363 B14400.114;15415 B14400.11;15781 B14400.12;14331 B14400.21;15512 B14400.22;1\
      5636 B14400.23;15834 B14400.24;15636 B14400.13;15834 B14400.115;15876 B14400.15;15912 B1\
      4400.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-863405) 67108864, degreeTerms% "03703 1;03714 -\
    1;09404 -1;14175 -1;11682 -2;15363 -2;11924 -1;15781 -1;14053 -1;15512 -1;15290 -2;15834 -2;15\
    739 -1;15912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03714 B14400.0;09404 B14400.96;11682 B14400.97;11682 B14400.2;11924 B14400.4;14053 B14400.18;1\
    5290 B14400.20;15290 B14400.116;15739 B14400.8;14175 B14400.90;15363 B14400.113;15363 B14400.1\
    14;15781 B14400.12;15512 B14400.22;15834 B14400.24;15834 B14400.115;15912 B14400.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-119443) 8388608, degreeTerms% "03703 1;0370\
    9 -1;09470 -1;14319 -1;11682 -1;15363 -1;11752 -1;15415 -1;11924 -1;15781 -1;14243 -1;1563\
    6 -1;15290 -1;15834 -1;15403 -1;15876 -1;15739 -1;15912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03709 B14400.117;09470 B14400.118;11682 B14400.97;11752 B14400.3;11924 B14400.4;14243 B14400.1\
    9;15290 B14400.20;15403 B14400.7;15739 B14400.8;14319 B14400.91;15363 B14400.113;15415 B14400.\
    11;15781 B14400.12;15636 B14400.23;15834 B14400.24;15876 B14400.15;15912 B14400.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-119443) 8388608, degreeTerms% "03703 1;0370\
    9 -1;09470 -1;14319 -1;11682 -1;15363 -1;11752 -1;15415 -1;11924 -1;15781 -1;14243 -1;1563\
    6 -1;15290 -1;15834 -1;15403 -1;15876 -1;15739 -1;15912 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1923701) 67108864, degreeTerms% "03703 1;03706 \
    -1;12139 -1;14331 -1;14053 -1;15512 -1;14243 -2;15636 -2;15290 -2;15834 -2;15403 -1;15876 -1;1\
    5739 -1;15912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03706 B14400.0;12139 B14400.17;14053 B14400.18;14243 B14400.19;15290 B14400.20;14243 B144\
      00.5;15290 B14400.116;15403 B14400.7;15739 B14400.8;14331 B14400.21;15512 B14400.22;1563\
      6 B14400.23;15834 B14400.24;15636 B14400.13;15834 B14400.115;15876 B14400.15;15912 B1440\
      0.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3683837) 67108864, degreeTerms% "12223 1;12228 \
    -1;21608 -1;23410 -1;23419 -2;31141 -2;31149 -1;38008 -1;23439 -1;31222 -1;31239 -2;38093 -2;3\
    8104 -1;43718 -1;43796 -1;44026 -1;44031 -2;44290 -2;44293 -1;44596 -1;44078 -1;44459 -1;4446\
    8 -2;44673 -2;44678 -1;44761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12228 B14400.25;21608 B14400.26;23410 B14400.27;23419 B14400.28;31141 B14400.29;23419 B14400.3\
    0;31141 B14400.31;31149 B14400.32;38008 B14400.33;23439 B14400.34;31222 B14400.35;31239 B14400\
    .36;38093 B14400.37;31239 B14400.38;38093 B14400.39;38104 B14400.40;43718 B14400.41;43796 B144\
    00.42;44026 B14400.43;44031 B14400.44;44290 B14400.45;44031 B14400.46;44290 B14400.47;44293 B1\
    4400.48;44596 B14400.49;44078 B14400.50;44459 B14400.51;44468 B14400.52;44673 B14400.53;44468 \
    B14400.54;44673 B14400.55;44678 B14400.119;44761 B14400.57"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-154597) 16777216, degreeTerms% "12223 1;12227 -\
    1;22630 -1;23410 -1;28985 -2;31141 -2;35875 -1;38008 -1;30803 -1;31222 -1;37958 -2;38093 -2;43\
    697 -1;43718 -1;38630 -1;44026 -1;41530 -2;44290 -2;42910 -1;44596 -1;44387 -1;44459 -1;44629 \
    -2;44673 -2;44715 -1;44761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12227 B14400.25;22630 B14400.58;23410 B14400.27;28985 B14400.59;31141 B14400.29;28985 B14400.6\
    0;31141 B14400.31;35875 B14400.61;38008 B14400.33;30803 B14400.62;31222 B14400.35;37958 B14400\
    .63;38093 B14400.37;37958 B14400.64;38093 B14400.39;43697 B14400.65;43718 B14400.41;38630 B144\
    00.66;44026 B14400.43;41530 B14400.67;44290 B14400.45;41530 B14400.68;44290 B14400.47;42910 B1\
    4400.69;44596 B14400.49;44387 B14400.70;44459 B14400.51;44629 B14400.71;44673 B14400.53;44629 \
    B14400.72;44673 B14400.55;44715 B14400.73;44761 B14400.57"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-151625) 16777216, degreeTerms% "12223 1;12\
    226 -1;22652 -1;23419 -1;28985 -1;31141 -1;29002 -1;31149 -1;35875 -1;38008 -1;30820 -1;31\
    239 -1;37958 -1;38093 -1;37976 -1;38104 -1;43697 -1;43718 -1;38659 -1;44031 -1;41530 -1;44\
    290 -1;41540 -1;44293 -1;42910 -1;44596 -1;44396 -1;44468 -1;44629 -1;44673 -1;44634 -1;44\
    678 -1;44715 -1;44761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12226 B14400.120;22652 B14400.74;23419 B14400.28;28985 B14400.59;31141 B14400.29;29002 B14400.\
    75;31149 B14400.32;35875 B14400.61;38008 B14400.33;30820 B14400.76;31239 B14400.36;37958 B1440\
    0.63;38093 B14400.37;37976 B14400.77;38104 B14400.40;43697 B14400.65;43718 B14400.41;38659 B14\
    400.78;44031 B14400.44;41530 B14400.67;44290 B14400.45;41540 B14400.79;44293 B14400.48;42910 B\
    14400.69;44596 B14400.49;44396 B14400.80;44468 B14400.52;44629 B14400.71;44673 B14400.53;4463\
    4 B14400.121;44678 B14400.119;44715 B14400.73;44761 B14400.57"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-151625) 16777216, degreeTerms% "12223 1;12\
    226 -1;22652 -1;23419 -1;28985 -1;31141 -1;29002 -1;31149 -1;35875 -1;38008 -1;30820 -1;31\
    239 -1;37958 -1;38093 -1;37976 -1;38104 -1;43697 -1;43718 -1;38659 -1;44031 -1;41530 -1;44\
    290 -1;41540 -1;44293 -1;42910 -1;44596 -1;44396 -1;44468 -1;44629 -1;44673 -1;44634 -1;44\
    678 -1;44715 -1;44761 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2644193) 67108864, degreeTerms% "12223 1;1\
    2225 -1;23169 -1;23439 -1;30803 -1;31222 -1;30820 -2;31239 -2;37958 -2;38093 -2;37976 -1;3\
    8104 -1;43697 -1;43718 -1;44033 -1;44078 -1;44387 -1;44459 -1;44396 -2;44468 -2;44629 -2;4\
    4673 -2;44634 -1;44678 -1;44715 -1;44761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12225 B14400.25;23169 B14400.86;23439 B14400.34;30803 B14400.62;31222 B14400.35;30820 B14400.7\
    6;31239 B14400.36;37958 B14400.63;38093 B14400.37;30820 B14400.83;31239 B14400.38;37958 B14400\
    .64;38093 B14400.39;37976 B14400.77;38104 B14400.40;43697 B14400.65;43718 B14400.41;44033 B144\
    00.87;44078 B14400.50;44387 B14400.70;44459 B14400.51;44396 B14400.80;44468 B14400.52;44629 B1\
    4400.71;44673 B14400.53;44396 B14400.85;44468 B14400.54;44629 B14400.72;44673 B14400.55;44634 \
    B14400.121;44678 B14400.119;44715 B14400.73;44761 B14400.57"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-278515) 16777216, degreeTerms% "12223 1;12224 \
    -1;37871 -1;43796 -1;38630 -1;44026 -1;38659 -2;44031 -2;41530 -2;44290 -2;41540 -1;44293 -1;4\
    2910 -1;44596 -1;44033 -1;44078 -1;44387 -1;44459 -1;44396 -2;44468 -2;44629 -2;44673 -2;4463\
    4 -1;44678 -1;44715 -1;44761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12224 B14400.25;37871 B14400.88;43796 B14400.42;38630 B14400.66;44026 B14400.43;38659 B14400.7\
    8;44031 B14400.44;41530 B14400.67;44290 B14400.45;38659 B14400.84;44031 B14400.46;41530 B14400\
    .68;44290 B14400.47;41540 B14400.79;44293 B14400.48;42910 B14400.69;44596 B14400.49;44033 B144\
    00.87;44078 B14400.50;44387 B14400.70;44459 B14400.51;44396 B14400.80;44468 B14400.52;44629 B1\
    4400.71;44673 B14400.53;44396 B14400.85;44468 B14400.54;44629 B14400.72;44673 B14400.55;44634 \
    B14400.121;44678 B14400.119;44715 B14400.73;44761 B14400.57"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1355527) 67108864, degreeTerms% "03731 1;0\
    3732 -1;12234 -1;14207 -2;15375 -1;14325 -1;15399 -2;15786 -1;14337 -1;15537 -2;15850 -1;1\
    5642 -1;15864 -2;15921 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03732 B14400.0;12234 B14400.89;14207 B14400.90;14207 B14400.91;15375 B14400.113;14325 B14\
      400.9;15399 B14400.114;15399 B14400.122;15786 B14400.12;14337 B14400.21;15537 B14400.22;\
      15537 B14400.23;15850 B14400.24;15642 B14400.13;15864 B14400.115;15864 B14400.123;15921 \
      B14400.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-55241) 16777216, degreeTerms% "03731 1;03741 -\
    1;09427 -1;14207 -1;11702 -1;15375 -1;11720 -1;15399 -1;11934 -1;15786 -1;14078 -1;15537 -1;15\
    316 -1;15850 -1;15340 -1;15864 -1;15756 -1;15921 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03741 B14400.95;09427 B14400.96;11702 B14400.97;11720 B14400.2;11934 B14400.4;14078 B14400.18;\
    15316 B14400.20;15340 B14400.116;15756 B14400.8;14207 B14400.90;15375 B14400.113;15399 B14400.\
    114;15786 B14400.12;15537 B14400.22;15850 B14400.24;15864 B14400.115;15921 B14400.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14432


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-55241) 16777216, degreeTerms% "03731 1;0374\
    1 -1;09427 -1;14207 -1;11702 -1;15375 -1;11720 -1;15399 -1;11934 -1;15786 -1;14078 -1;1553\
    7 -1;15316 -1;15850 -1;15340 -1;15864 -1;15756 -1;15921 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03741 B14400.95;09427 B14400.96;11702 B14400.97;11720 B14400.2;11934 B14400.4;14078 B14400.18;\
    15316 B14400.20;15340 B14400.116;15756 B14400.8;14207 B14400.90;15375 B14400.113;15399 B14400.\
    114;15786 B14400.12;15537 B14400.22;15850 B14400.24;15864 B14400.115;15921 B14400.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-56923) 2097152, degreeTerms% "03731 1;03737 -1;\
    09483 -1;14325 -1;11720 -2;15399 -2;11934 -1;15786 -1;14250 -1;15642 -1;15340 -2;15864 -2;1575\
    6 -1;15921 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03737 B14400.0;09483 B14400.1;11720 B14400.2;11720 B14400.3;11934 B14400.4;14250 B14400.5;1534\
    0 B14400.116;15340 B14400.124;15756 B14400.8;14325 B14400.9;15399 B14400.114;15399 B14400.122;\
    15786 B14400.12;15642 B14400.13;15864 B14400.115;15864 B14400.123;15921 B14400.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-210637) 16777216, degreeTerms% "03731 1;03734 -\
    1;12145 -1;14337 -1;14078 -2;15537 -2;15316 -1;15850 -1;14250 -1;15642 -1;15340 -2;15864 -2;15\
    756 -1;15921 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03734 B14400.0;12145 B14400.17;14078 B14400.18;14078 B14400.19;15316 B14400.20;14250 B14400.5;\
    15340 B14400.116;15340 B14400.124;15756 B14400.8;14337 B14400.21;15537 B14400.22;15537 B14400.\
    23;15850 B14400.24;15642 B14400.13;15864 B14400.115;15864 B14400.123;15921 B14400.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-152279) 16777216, degreeTerms% "12229 1;12234 -\
    1;21609 -1;23413 -2;31143 -1;23420 -1;31145 -2;38009 -1;23440 -1;31225 -2;38095 -1;31240 -1;38\
    097 -2;43719 -1;43797 -1;44028 -2;44291 -1;44032 -1;44292 -2;44597 -1;44079 -1;44461 -2;44675 \
    -1;44469 -1;44677 -2;44762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12234 B14400.25;21609 B14400.26;23413 B14400.27;23413 B14400.28;31143 B14400.29;23420 B14400.3\
    0;31145 B14400.31;31145 B14400.32;38009 B14400.33;23440 B14400.34;31225 B14400.35;31225 B14400\
    .36;38095 B14400.37;31240 B14400.38;38097 B14400.39;38097 B14400.40;43719 B14400.41;43797 B144\
    00.42;44028 B14400.43;44028 B14400.44;44291 B14400.45;44032 B14400.46;44292 B14400.47;44292 B1\
    4400.48;44597 B14400.49;44079 B14400.50;44461 B14400.51;44461 B14400.52;44675 B14400.53;44469 \
    B14400.54;44677 B14400.55;44677 B14400.119;44762 B14400.57"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (2625) 8388608, degreeTerms% "12229 1;12233 -1;22\
    635 -1;23413 -1;28987 -1;31143 -1;28991 -1;31145 -1;35877 -1;38009 -1;30806 -1;31225 -1;37961 \
    -1;38095 -1;37964 -1;38097 -1;43699 -1;43719 -1;38636 -1;44028 -1;41531 -1;44291 -1;41533 -1;4\
    4292 -1;42911 -1;44597 -1;44389 -1;44461 -1;44631 -1;44675 -1;44633 -1;44677 -1;44716 -1;4476\
    2 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12233 B14400.106;22635 B14400.58;23413 B14400.27;28987 B14400.59;31143 B14400.29;28991 B14400.\
    60;31145 B14400.31;35877 B14400.61;38009 B14400.33;30806 B14400.62;31225 B14400.35;37961 B1440\
    0.63;38095 B14400.37;37964 B14400.64;38097 B14400.39;43699 B14400.65;43719 B14400.41;38636 B14\
    400.66;44028 B14400.43;41531 B14400.67;44291 B14400.45;41533 B14400.68;44292 B14400.47;42911 B\
    14400.69;44597 B14400.49;44389 B14400.70;44461 B14400.51;44631 B14400.71;44675 B14400.53;4463\
    3 B14400.72;44677 B14400.55;44716 B14400.73;44762 B14400.57"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2625) 8388608, degreeTerms% "12229 1;12233 -1;22\
    635 -1;23413 -1;28987 -1;31143 -1;28991 -1;31145 -1;35877 -1;38009 -1;30806 -1;31225 -1;37961 \
    -1;38095 -1;37964 -1;38097 -1;43699 -1;43719 -1;38636 -1;44028 -1;41531 -1;44291 -1;41533 -1;4\
    4292 -1;42911 -1;44597 -1;44389 -1;44461 -1;44631 -1;44675 -1;44633 -1;44677 -1;44716 -1;4476\
    2 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1018833) 67108864, degreeTerms% "12229 1;12232 \
    -1;22653 -1;23420 -1;28991 -2;31145 -2;35877 -1;38009 -1;30821 -1;31240 -1;37964 -2;38097 -2;4\
    3699 -1;43719 -1;38660 -1;44032 -1;41533 -2;44292 -2;42911 -1;44597 -1;44397 -1;44469 -1;4463\
    3 -2;44677 -2;44716 -1;44762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12232 B14400.25;22653 B14400.82;23420 B14400.30;28991 B14400.60;31145 B14400.31;28991 B14400.7\
    5;31145 B14400.32;35877 B14400.61;38009 B14400.33;30821 B14400.83;31240 B14400.38;37964 B14400\
    .64;38097 B14400.39;37964 B14400.77;38097 B14400.40;43699 B14400.65;43719 B14400.41;38660 B144\
    00.84;44032 B14400.46;41533 B14400.68;44292 B14400.47;41533 B14400.79;44292 B14400.48;42911 B1\
    4400.69;44597 B14400.49;44397 B14400.85;44469 B14400.54;44633 B14400.72;44677 B14400.55;44633 \
    B14400.121;44677 B14400.119;44716 B14400.73;44762 B14400.57"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (6461) 16777216, degreeTerms% "12229 1;12231 \
    -1;23170 -1;23440 -1;30806 -2;31225 -2;37961 -1;38095 -1;30821 -1;31240 -1;37964 -2;38097 \
    -2;43699 -1;43719 -1;44034 -1;44079 -1;44389 -2;44461 -2;44631 -1;44675 -1;44397 -1;44469 \
    -1;44633 -2;44677 -2;44716 -1;44762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12231 B14400.25;23170 B14400.86;23440 B14400.34;30806 B14400.62;31225 B14400.35;30806 B14400.7\
    6;31225 B14400.36;37961 B14400.63;38095 B14400.37;30821 B14400.83;31240 B14400.38;37964 B14400\
    .64;38097 B14400.39;37964 B14400.77;38097 B14400.40;43699 B14400.65;43719 B14400.41;44034 B144\
    00.87;44079 B14400.50;44389 B14400.70;44461 B14400.51;44389 B14400.80;44461 B14400.52;44631 B1\
    4400.71;44675 B14400.53;44397 B14400.85;44469 B14400.54;44633 B14400.72;44677 B14400.55;44633 \
    B14400.121;44677 B14400.119;44716 B14400.73;44762 B14400.57"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-671091) 16777216, degreeTerms% "12229 1;12230 -\
    1;37872 -1;43797 -1;38636 -2;44028 -2;41531 -1;44291 -1;38660 -1;44032 -1;41533 -2;44292 -2;42\
    911 -1;44597 -1;44034 -1;44079 -1;44389 -2;44461 -2;44631 -1;44675 -1;44397 -1;44469 -1;44633 \
    -2;44677 -2;44716 -1;44762 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12230 B14400.25;37872 B14400.88;43797 B14400.42;38636 B14400.66;44028 B14400.43;38636 B14400.7\
    8;44028 B14400.44;41531 B14400.67;44291 B14400.45;38660 B14400.84;44032 B14400.46;41533 B14400\
    .68;44292 B14400.47;41533 B14400.79;44292 B14400.48;42911 B14400.69;44597 B14400.49;44034 B144\
    00.87;44079 B14400.50;44389 B14400.70;44461 B14400.51;44389 B14400.80;44461 B14400.52;44631 B1\
    4400.71;44675 B14400.53;44397 B14400.85;44469 B14400.54;44633 B14400.72;44677 B14400.55;44633 \
    B14400.121;44677 B14400.119;44716 B14400.73;44762 B14400.57"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03763 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-392745) 8388608, degreeTerms% "03763 1;0376\
    5 -1;12239 -1;14402 -1;14424 -3;15703 -3;15743 -3;15890 -3;15915 -1;15931 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03765 B14400.125;12239 B14400.126;14402 B14400.127;14424 B14400.128;15703 B14400.129;14424 B14\
    400.130;15703 B14400.131;15743 B14400.132;15890 B14400.133;14424 B14400.134;15703 B14400.135;1\
    5743 B14400.136;15890 B14400.137;15743 B14400.138;15890 B14400.139;15915 B14400.140;15931 B144\
    00.141"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03763 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-968675) 67108864, degreeTerms% "03763 1;03766 \
    -1;12238 -1;14402 -1;14422 -3;15703 -3;15741 -3;15890 -3;15913 -1;15931 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03766 B14400.125;12238 B14400.142;14402 B14400.127;14422 B14400.143;15703 B14400.129;14422 B14\
    400.144;15703 B14400.131;15741 B14400.145;15890 B14400.133;14422 B14400.146;15703 B14400.135;1\
    5741 B14400.147;15890 B14400.137;15741 B14400.148;15890 B14400.139;15913 B14400.149;15931 B144\
    00.141"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03763 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-921693) 67108864, degreeTerms% "03763 1;03764 \
    -1;12274 -1;14424 -1;14422 -1;15703 -1;14484 -2;15743 -2;15741 -2;15890 -2;15796 -1;15915 -1;1\
    5913 -1;15931 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03764 B14400.150;12274 B14400.151;14422 B14400.143;14424 B14400.128;15703 B14400.129;14484 B14\
    400.152;15741 B14400.145;15743 B14400.132;15890 B14400.133;14484 B14400.153;15741 B14400.147;1\
    5743 B14400.136;15890 B14400.137;15796 B14400.154;15913 B14400.149;15915 B14400.140;15931 B144\
    00.141"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-921693) 67108864, degreeTerms% "03763 1;03764 \
    -1;12274 -1;14424 -1;14422 -1;15703 -1;14484 -2;15743 -2;15741 -2;15890 -2;15796 -1;15915 -1;1\
    5913 -1;15931 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-921693) 67108864, degreeTerms% "03763 1;03764 \
    -1;12274 -1;14424 -1;14422 -1;15703 -1;14484 -2;15743 -2;15741 -2;15890 -2;15796 -1;15915 -1;1\
    5913 -1;15931 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1559217) 33554432, degreeTerms% "12235 1;1\
    2239 -1;21610 -1;23448 -1;23455 -3;31246 -3;31257 -3;38106 -3;38114 -1;43720 -1;43803 -1;4\
    4114 -1;44121 -3;44527 -3;44538 -3;44725 -3;44736 -1;44781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12239 B14400.142;21610 B14400.155;23448 B14400.156;23455 B14400.157;31246 B14400.158;23455 B14\
    400.159;31246 B14400.160;31257 B14400.161;38106 B14400.162;23455 B14400.163;31246 B14400.164;3\
    1257 B14400.165;38106 B14400.166;31257 B14400.167;38106 B14400.168;38114 B14400.169;43720 B144\
    00.170;43803 B14400.171;44114 B14400.172;44121 B14400.173;44527 B14400.174;44121 B14400.175;44\
    527 B14400.176;44538 B14400.177;44725 B14400.178;44121 B14400.179;44527 B14400.180;44538 B1440\
    0.181;44725 B14400.182;44538 B14400.183;44725 B14400.184;44736 B14400.185;44781 B14400.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (939549) 67108864, degreeTerms% "12235 1;12238 -\
    1;23182 -1;23448 -1;30827 -3;31246 -3;37979 -3;38106 -3;43703 -1;43720 -1;44084 -1;44114 -1;44\
    472 -3;44527 -3;44679 -3;44725 -3;44763 -1;44781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12238 B14400.142;23182 B14400.187;23448 B14400.156;30827 B14400.188;31246 B14400.158;30827 B14\
    400.189;31246 B14400.160;37979 B14400.190;38106 B14400.162;30827 B14400.191;31246 B14400.164;3\
    7979 B14400.192;38106 B14400.166;37979 B14400.193;38106 B14400.168;43703 B14400.194;43720 B144\
    00.170;44084 B14400.195;44114 B14400.172;44472 B14400.196;44527 B14400.174;44472 B14400.197;44\
    527 B14400.176;44679 B14400.198;44725 B14400.178;44472 B14400.199;44527 B14400.180;44679 B1440\
    0.200;44725 B14400.182;44679 B14400.201;44725 B14400.184;44763 B14400.202;44781 B14400.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14448


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-55893) 67108864, degreeTerms% "12235 1;1223\
    7 -1;23186 -1;23455 -1;30827 -1;31246 -1;30837 -2;31257 -2;37979 -2;38106 -2;37989 -1;3811\
    4 -1;43703 -1;43720 -1;44089 -1;44121 -1;44472 -1;44527 -1;44483 -2;44538 -2;44679 -2;4472\
    5 -2;44690 -1;44736 -1;44763 -1;44781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12237 B14400.203;23186 B14400.204;23455 B14400.157;30827 B14400.188;31246 B14400.158;30837 B14\
    400.205;31257 B14400.161;37979 B14400.190;38106 B14400.162;30837 B14400.206;31257 B14400.165;3\
    7979 B14400.192;38106 B14400.166;37989 B14400.207;38114 B14400.169;43703 B14400.194;43720 B144\
    00.170;44089 B14400.208;44121 B14400.173;44472 B14400.196;44527 B14400.174;44483 B14400.209;44\
    538 B14400.177;44679 B14400.198;44725 B14400.178;44483 B14400.210;44538 B14400.181;44679 B1440\
    0.200;44725 B14400.182;44690 B14400.211;44736 B14400.185;44763 B14400.202;44781 B14400.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-55893) 67108864, degreeTerms% "12235 1;1223\
    7 -1;23186 -1;23455 -1;30827 -1;31246 -1;30837 -2;31257 -2;37979 -2;38106 -2;37989 -1;3811\
    4 -1;43703 -1;43720 -1;44089 -1;44121 -1;44472 -1;44527 -1;44483 -2;44538 -2;44679 -2;4472\
    5 -2;44690 -1;44736 -1;44763 -1;44781 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-55893) 67108864, degreeTerms% "12235 1;1223\
    7 -1;23186 -1;23455 -1;30827 -1;31246 -1;30837 -2;31257 -2;37979 -2;38106 -2;37989 -1;3811\
    4 -1;43703 -1;43720 -1;44089 -1;44121 -1;44472 -1;44527 -1;44483 -2;44538 -2;44679 -2;4472\
    5 -2;44690 -1;44736 -1;44763 -1;44781 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2284125) 67108864, degreeTerms% "12235 1;12236 \
    -1;43651 -1;43803 -1;44084 -1;44114 -1;44089 -3;44121 -3;44472 -3;44527 -3;44483 -3;44538 -3;4\
    4679 -3;44725 -3;44690 -1;44736 -1;44763 -1;44781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12236 B14400.142;43651 B14400.212;43803 B14400.171;44084 B14400.195;44114 B14400.172;44089 B14\
    400.208;44121 B14400.173;44472 B14400.196;44527 B14400.174;44089 B14400.213;44121 B14400.175;4\
    4472 B14400.197;44527 B14400.176;44483 B14400.209;44538 B14400.177;44679 B14400.198;44725 B144\
    00.178;44089 B14400.214;44121 B14400.179;44472 B14400.199;44527 B14400.180;44483 B14400.210;44\
    538 B14400.181;44679 B14400.200;44725 B14400.182;44483 B14400.215;44538 B14400.183;44679 B1440\
    0.201;44725 B14400.184;44690 B14400.211;44736 B14400.185;44763 B14400.202;44781 B14400.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03775 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1423191) 67108864, degreeTerms% "03775 1;03778 \
    -1;12244 -1;14408 -2;15708 -1;14430 -2;15715 -4;15895 -2;15748 -1;15901 -2;15935 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03778 B14400.125;12244 B14400.142;14408 B14400.127;14408 B14400.143;15708 B14400.129;14430 B14\
    400.144;15715 B14400.131;15715 B14400.145;15895 B14400.133;14430 B14400.146;15715 B14400.135;1\
    5715 B14400.147;15895 B14400.137;15748 B14400.148;15901 B14400.139;15901 B14400.149;15935 B144\
    00.141"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03775 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-363039) 33554432, degreeTerms% "03775 1;03777 -\
    1;12254 -1;14408 -1;14440 -1;15708 -1;14457 -2;15715 -2;15758 -2;15895 -2;15776 -1;15901 -1;15\
    922 -1;15935 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03777 B14400.216;12254 B14400.126;14408 B14400.127;14440 B14400.128;15708 B14400.129;14457 B14\
    400.130;15715 B14400.131;15758 B14400.132;15895 B14400.133;14457 B14400.134;15715 B14400.135;1\
    5758 B14400.136;15895 B14400.137;15776 B14400.138;15901 B14400.139;15922 B14400.140;15935 B144\
    00.141"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-363039) 33554432, degreeTerms% "03775 1;03777 -\
    1;12254 -1;14408 -1;14440 -1;15708 -1;14457 -2;15715 -2;15758 -2;15895 -2;15776 -1;15901 -1;15\
    922 -1;15935 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03775 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-760669) 33554432, degreeTerms% "03775 1;03776 -\
    1;12280 -1;14430 -1;14457 -2;15715 -2;15758 -1;15895 -1;14489 -1;15748 -1;15776 -2;15901 -2;15\
    922 -1;15935 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03776 B14400.217;12280 B14400.218;14430 B14400.144;14457 B14400.130;15715 B14400.131;14457 B14\
    400.152;15715 B14400.145;15758 B14400.132;15895 B14400.133;14489 B14400.219;15748 B14400.148;1\
    5776 B14400.138;15901 B14400.139;15776 B14400.154;15901 B14400.149;15922 B14400.140;15935 B144\
    00.141"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-760669) 33554432, degreeTerms% "03775 1;03776 -\
    1;12280 -1;14430 -1;14457 -2;15715 -2;15758 -1;15895 -1;14489 -1;15748 -1;15776 -2;15901 -2;15\
    922 -1;15935 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (300801) 67108864, degreeTerms% "12240 1;1224\
    4 -1;21611 -1;23449 -2;31247 -1;23456 -2;31248 -4;38107 -2;31258 -1;38108 -2;43721 -1;4380\
    4 -1;44115 -2;44528 -1;44122 -2;44529 -4;44726 -2;44539 -1;44727 -2;44782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12244 B14400.142;21611 B14400.155;23449 B14400.156;23449 B14400.157;31247 B14400.158;23456 B14\
    400.159;31248 B14400.160;31248 B14400.161;38107 B14400.162;23456 B14400.163;31248 B14400.164;3\
    1248 B14400.165;38107 B14400.166;31258 B14400.167;38108 B14400.168;38108 B14400.169;43721 B144\
    00.170;43804 B14400.171;44115 B14400.172;44115 B14400.173;44528 B14400.174;44122 B14400.175;44\
    529 B14400.176;44529 B14400.177;44726 B14400.178;44122 B14400.179;44529 B14400.180;44529 B1440\
    0.181;44726 B14400.182;44539 B14400.183;44727 B14400.184;44727 B14400.185;44782 B14400.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (245147) 33554432, degreeTerms% "12240 1;12243 -\
    1;23183 -1;23449 -1;30828 -1;31247 -1;30829 -2;31248 -2;37980 -2;38107 -2;37981 -1;38108 -1;43\
    704 -1;43721 -1;44085 -1;44115 -1;44473 -1;44528 -1;44474 -2;44529 -2;44680 -2;44726 -2;44681 \
    -1;44727 -1;44764 -1;44782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12243 B14400.220;23183 B14400.187;23449 B14400.156;30828 B14400.188;31247 B14400.158;30829 B14\
    400.189;31248 B14400.160;37980 B14400.190;38107 B14400.162;30829 B14400.191;31248 B14400.164;3\
    7980 B14400.192;38107 B14400.166;37981 B14400.193;38108 B14400.168;43704 B14400.194;43721 B144\
    00.170;44085 B14400.221;44115 B14400.172;44473 B14400.196;44528 B14400.174;44474 B14400.197;44\
    529 B14400.176;44680 B14400.198;44726 B14400.178;44474 B14400.199;44529 B14400.180;44680 B1440\
    0.200;44726 B14400.182;44681 B14400.201;44727 B14400.184;44764 B14400.202;44782 B14400.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (245147) 33554432, degreeTerms% "12240 1;12243 -\
    1;23183 -1;23449 -1;30828 -1;31247 -1;30829 -2;31248 -2;37980 -2;38107 -2;37981 -1;38108 -1;43\
    704 -1;43721 -1;44085 -1;44115 -1;44473 -1;44528 -1;44474 -2;44529 -2;44680 -2;44726 -2;44681 \
    -1;44727 -1;44764 -1;44782 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (160747) 16777216, degreeTerms% "12240 1;12242 -\
    1;23187 -1;23456 -1;30829 -2;31248 -2;37980 -1;38107 -1;30838 -1;31258 -1;37981 -2;38108 -2;43\
    704 -1;43721 -1;44090 -1;44122 -1;44474 -2;44529 -2;44680 -1;44726 -1;44484 -1;44539 -1;44681 \
    -2;44727 -2;44764 -1;44782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12242 B14400.222;23187 B14400.223;23456 B14400.159;30829 B14400.189;31248 B14400.160;30829 B14\
    400.205;31248 B14400.161;37980 B14400.190;38107 B14400.162;30838 B14400.224;31258 B14400.167;3\
    7981 B14400.193;38108 B14400.168;37981 B14400.207;38108 B14400.169;43704 B14400.194;43721 B144\
    00.170;44090 B14400.213;44122 B14400.175;44474 B14400.197;44529 B14400.176;44474 B14400.209;44\
    529 B14400.177;44680 B14400.198;44726 B14400.178;44484 B14400.215;44539 B14400.183;44681 B1440\
    0.201;44727 B14400.184;44681 B14400.211;44727 B14400.185;44764 B14400.202;44782 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (160747) 16777216, degreeTerms% "12240 1;12242 -\
    1;23187 -1;23456 -1;30829 -2;31248 -2;37980 -1;38107 -1;30838 -1;31258 -1;37981 -2;38108 -2;43\
    704 -1;43721 -1;44090 -1;44122 -1;44474 -2;44529 -2;44680 -1;44726 -1;44484 -1;44539 -1;44681 \
    -2;44727 -2;44764 -1;44782 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-655821) 16777216, degreeTerms% "12240 1;12241 \
    -1;43652 -1;43804 -1;44085 -2;44115 -2;44473 -1;44528 -1;44090 -2;44122 -2;44474 -4;44529 -4;4\
    4680 -2;44726 -2;44484 -1;44539 -1;44681 -2;44727 -2;44764 -1;44782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12241 B14400.142;43652 B14400.212;43804 B14400.171;44085 B14400.221;44115 B14400.172;44085 B14\
    400.208;44115 B14400.173;44473 B14400.196;44528 B14400.174;44090 B14400.213;44122 B14400.175;4\
    4474 B14400.197;44529 B14400.176;44474 B14400.209;44529 B14400.177;44680 B14400.198;44726 B144\
    00.178;44090 B14400.214;44122 B14400.179;44474 B14400.199;44529 B14400.180;44474 B14400.210;44\
    529 B14400.181;44680 B14400.200;44726 B14400.182;44484 B14400.215;44539 B14400.183;44681 B1440\
    0.201;44727 B14400.184;44681 B14400.211;44727 B14400.185;44764 B14400.202;44782 B14400.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-94273) 16777216, degreeTerms% "12245 1;12249 -\
    1;21612 -1;23451 -1;23458 -3;31250 -3;31260 -3;38109 -3;38116 -1;43722 -1;43799 -1;44116 -1;44\
    123 -3;44530 -3;44540 -3;44728 -3;44737 -1;44783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12249 B14400.142;21612 B14400.155;23451 B14400.156;23458 B14400.157;31250 B14400.158;23458 B14\
    400.159;31250 B14400.160;31260 B14400.161;38109 B14400.162;23458 B14400.163;31250 B14400.164;3\
    1260 B14400.165;38109 B14400.166;31260 B14400.167;38109 B14400.168;38116 B14400.169;43722 B144\
    00.170;43799 B14400.171;44116 B14400.172;44123 B14400.173;44530 B14400.174;44123 B14400.175;44\
    530 B14400.176;44540 B14400.177;44728 B14400.178;44123 B14400.179;44530 B14400.180;44540 B1440\
    0.181;44728 B14400.182;44540 B14400.183;44728 B14400.184;44737 B14400.185;44783 B14400.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14448
end
end

/- ENReplay.Batches.Degree.B0226 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14464


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-403179) 67108864, degreeTerms% "12245 1;12248 -\
    1;23184 -1;23451 -1;30830 -3;31250 -3;37982 -3;38109 -3;43705 -1;43722 -1;44086 -1;44116 -1;44\
    475 -3;44530 -3;44682 -3;44728 -3;44765 -1;44783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12248 B14400.142;23184 B14400.187;23451 B14400.156;30830 B14400.188;31250 B14400.158;30830 B14\
    400.189;31250 B14400.160;37982 B14400.190;38109 B14400.162;30830 B14400.191;31250 B14400.164;3\
    7982 B14400.192;38109 B14400.166;37982 B14400.193;38109 B14400.168;43705 B14400.194;43722 B144\
    00.170;44086 B14400.221;44116 B14400.172;44475 B14400.196;44530 B14400.174;44475 B14400.197;44\
    530 B14400.176;44682 B14400.198;44728 B14400.178;44475 B14400.199;44530 B14400.180;44682 B1440\
    0.200;44728 B14400.182;44682 B14400.201;44728 B14400.184;44765 B14400.202;44783 B14400.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-41883) 67108864, degreeTerms% "12245 1;1224\
    7 -1;23188 -1;23458 -1;30830 -1;31250 -1;30839 -2;31260 -2;37982 -2;38109 -2;37990 -1;3811\
    6 -1;43705 -1;43722 -1;44091 -1;44123 -1;44475 -1;44530 -1;44485 -2;44540 -2;44682 -2;4472\
    8 -2;44691 -1;44737 -1;44765 -1;44783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12247 B14400.203;23188 B14400.204;23458 B14400.157;30830 B14400.188;31250 B14400.158;30839 B14\
    400.205;31260 B14400.161;37982 B14400.190;38109 B14400.162;30839 B14400.206;31260 B14400.165;3\
    7982 B14400.192;38109 B14400.166;37990 B14400.207;38116 B14400.169;43705 B14400.194;43722 B144\
    00.170;44091 B14400.208;44123 B14400.173;44475 B14400.196;44530 B14400.174;44485 B14400.209;44\
    540 B14400.177;44682 B14400.198;44728 B14400.178;44485 B14400.210;44540 B14400.181;44682 B1440\
    0.200;44728 B14400.182;44691 B14400.211;44737 B14400.185;44765 B14400.202;44783 B14400.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-41883) 67108864, degreeTerms% "12245 1;1224\
    7 -1;23188 -1;23458 -1;30830 -1;31250 -1;30839 -2;31260 -2;37982 -2;38109 -2;37990 -1;3811\
    6 -1;43705 -1;43722 -1;44091 -1;44123 -1;44475 -1;44530 -1;44485 -2;44540 -2;44682 -2;4472\
    8 -2;44691 -1;44737 -1;44765 -1;44783 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-41883) 67108864, degreeTerms% "12245 1;1224\
    7 -1;23188 -1;23458 -1;30830 -1;31250 -1;30839 -2;31260 -2;37982 -2;38109 -2;37990 -1;3811\
    6 -1;43705 -1;43722 -1;44091 -1;44123 -1;44475 -1;44530 -1;44485 -2;44540 -2;44682 -2;4472\
    8 -2;44691 -1;44737 -1;44765 -1;44783 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-109659) 4194304, degreeTerms% "12245 1;1224\
    6 -1;43646 -1;43799 -1;44086 -1;44116 -1;44091 -3;44123 -3;44475 -3;44530 -3;44485 -3;4454\
    0 -3;44682 -3;44728 -3;44691 -1;44737 -1;44765 -1;44783 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12246 B14400.142;43646 B14400.212;43799 B14400.171;44086 B14400.221;44116 B14400.172;44091 B14\
    400.208;44123 B14400.173;44475 B14400.196;44530 B14400.174;44091 B14400.213;44123 B14400.175;4\
    4475 B14400.197;44530 B14400.176;44485 B14400.209;44540 B14400.177;44682 B14400.198;44728 B144\
    00.178;44091 B14400.214;44123 B14400.179;44475 B14400.199;44530 B14400.180;44485 B14400.210;44\
    540 B14400.181;44682 B14400.200;44728 B14400.182;44485 B14400.215;44540 B14400.183;44682 B1440\
    0.201;44728 B14400.184;44691 B14400.211;44737 B14400.185;44765 B14400.202;44783 B14400.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-238419) 16777216, degreeTerms% "03771 1;03773 -\
    1;12255 -1;14407 -1;14441 -1;15707 -1;14459 -2;15714 -2;15760 -2;15894 -2;15778 -1;15900 -1;15\
    924 -1;15934 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03773 B14400.125;12255 B14400.151;14407 B14400.143;14441 B14400.128;15707 B14400.129;14459 B14\
    400.152;15714 B14400.145;15760 B14400.132;15894 B14400.133;14459 B14400.153;15714 B14400.147;1\
    5760 B14400.136;15894 B14400.137;15778 B14400.154;15900 B14400.149;15924 B14400.140;15934 B144\
    00.141"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1098799) 67108864, degreeTerms% "03771 1;03777 \
    -1;12243 -1;14407 -1;14406 -1;15707 -1;14428 -2;15714 -2;15712 -2;15894 -2;15746 -1;15900 -1;1\
    5898 -1;15934 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03777 B14400.125;12243 B14400.142;14406 B14400.127;14407 B14400.143;15707 B14400.129;14428 B14\
    400.144;15712 B14400.131;15714 B14400.145;15894 B14400.133;14428 B14400.146;15712 B14400.135;1\
    5714 B14400.147;15894 B14400.137;15746 B14400.148;15898 B14400.139;15900 B14400.149;15934 B144\
    00.141"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-355569) 33554432, degreeTerms% "03771 1;03774 -\
    1;12253 -1;14441 -1;14406 -1;15707 -1;14456 -2;15760 -2;15712 -2;15894 -2;15775 -1;15924 -1;15\
    898 -1;15934 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03774 B14400.125;12253 B14400.126;14406 B14400.127;14441 B14400.128;15707 B14400.129;14456 B14\
    400.130;15712 B14400.131;15760 B14400.132;15894 B14400.133;14456 B14400.134;15712 B14400.135;1\
    5760 B14400.136;15894 B14400.137;15775 B14400.138;15898 B14400.139;15924 B14400.140;15934 B144\
    00.141"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-327687) 16777216, degreeTerms% "03771 1;03772 -\
    1;12279 -1;14459 -1;14428 -1;15714 -1;14456 -1;15760 -1;15712 -1;15894 -1;14488 -1;15778 -1;15\
    746 -1;15900 -1;15775 -1;15924 -1;15898 -1;15934 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03772 B14400.217;12279 B14400.218;14428 B14400.144;14456 B14400.130;15712 B14400.131;14459 B14\
    400.152;15714 B14400.145;15760 B14400.132;15894 B14400.133;14488 B14400.219;15746 B14400.148;1\
    5775 B14400.138;15898 B14400.139;15778 B14400.154;15900 B14400.149;15924 B14400.140;15934 B144\
    00.141"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-327687) 16777216, degreeTerms% "03771 1;03772 -\
    1;12279 -1;14459 -1;14428 -1;15714 -1;14456 -1;15760 -1;15712 -1;15894 -1;14488 -1;15778 -1;15\
    746 -1;15900 -1;15775 -1;15924 -1;15898 -1;15934 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-323235) 67108864, degreeTerms% "12250 1;12255 \
    -1;21613 -1;23452 -1;23459 -1;31251 -1;23462 -2;31252 -2;31262 -2;38110 -2;31265 -1;38111 -1;3\
    8118 -1;43723 -1;43806 -1;44119 -1;44126 -1;44534 -1;44128 -2;44535 -2;44544 -2;44732 -2;4454\
    6 -1;44733 -1;44741 -1;44787 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12255 B14400.142;21613 B14400.155;23452 B14400.156;23459 B14400.157;31251 B14400.158;23462 B14\
    400.159;31252 B14400.160;31262 B14400.161;38110 B14400.162;23462 B14400.163;31252 B14400.164;3\
    1262 B14400.165;38110 B14400.166;31265 B14400.167;38111 B14400.168;38118 B14400.169;43723 B144\
    00.170;43806 B14400.171;44119 B14400.172;44126 B14400.173;44534 B14400.174;44128 B14400.175;44\
    535 B14400.176;44544 B14400.177;44732 B14400.178;44128 B14400.179;44535 B14400.180;44544 B1440\
    0.181;44732 B14400.182;44546 B14400.183;44733 B14400.184;44741 B14400.185;44787 B14400.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (8787) 16777216, degreeTerms% "12250 1;1225\
    4 -1;23183 -1;23452 -1;30831 -1;31251 -1;30832 -2;31252 -2;37983 -2;38110 -2;37984 -1;3811\
    1 -1;43706 -1;43723 -1;44085 -1;44119 -1;44479 -1;44534 -1;44480 -2;44535 -2;44686 -2;4473\
    2 -2;44687 -1;44733 -1;44769 -1;44787 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12254 B14400.142;23183 B14400.225;23452 B14400.156;30831 B14400.188;31251 B14400.158;30832 B14\
    400.189;31252 B14400.160;37983 B14400.190;38110 B14400.162;30832 B14400.191;31252 B14400.164;3\
    7983 B14400.192;38110 B14400.166;37984 B14400.193;38111 B14400.168;43706 B14400.194;43723 B144\
    00.170;44085 B14400.195;44119 B14400.172;44479 B14400.196;44534 B14400.174;44480 B14400.197;44\
    535 B14400.176;44686 B14400.198;44732 B14400.178;44480 B14400.199;44535 B14400.180;44686 B1440\
    0.200;44732 B14400.182;44687 B14400.201;44733 B14400.184;44769 B14400.202;44787 B14400.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-159861) 67108864, degreeTerms% "12250 1;12253 \
    -1;23189 -1;23459 -1;30831 -1;31251 -1;30841 -2;31262 -2;37983 -2;38110 -2;37992 -1;38118 -1;4\
    3706 -1;43723 -1;44094 -1;44126 -1;44479 -1;44534 -1;44489 -2;44544 -2;44686 -2;44732 -2;4469\
    5 -1;44741 -1;44769 -1;44787 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12253 B14400.142;23189 B14400.204;23459 B14400.157;30831 B14400.188;31251 B14400.158;30841 B14\
    400.205;31262 B14400.161;37983 B14400.190;38110 B14400.162;30841 B14400.206;31262 B14400.165;3\
    7983 B14400.192;38110 B14400.166;37992 B14400.207;38118 B14400.169;43706 B14400.194;43723 B144\
    00.170;44094 B14400.226;44126 B14400.173;44479 B14400.196;44534 B14400.174;44489 B14400.209;44\
    544 B14400.177;44686 B14400.198;44732 B14400.178;44489 B14400.210;44544 B14400.181;44686 B1440\
    0.200;44732 B14400.182;44695 B14400.211;44741 B14400.185;44769 B14400.202;44787 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-678673) 67108864, degreeTerms% "12250 1;12\
    252 -1;23192 -1;23462 -1;30832 -1;31252 -1;30841 -1;31262 -1;37983 -1;38110 -1;30844 -1;31\
    265 -1;37984 -1;38111 -1;37992 -1;38118 -1;43706 -1;43723 -1;44096 -1;44128 -1;44480 -1;44\
    535 -1;44489 -1;44544 -1;44686 -1;44732 -1;44491 -1;44546 -1;44687 -1;44733 -1;44695 -1;44\
    741 -1;44769 -1;44787 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12252 B14400.222;23192 B14400.223;23462 B14400.159;30832 B14400.189;31252 B14400.160;30841 B14\
    400.205;31262 B14400.161;37983 B14400.190;38110 B14400.162;30844 B14400.224;31265 B14400.167;3\
    7984 B14400.193;38111 B14400.168;37992 B14400.207;38118 B14400.169;43706 B14400.194;43723 B144\
    00.170;44096 B14400.213;44128 B14400.175;44480 B14400.197;44535 B14400.176;44489 B14400.209;44\
    544 B14400.177;44686 B14400.198;44732 B14400.178;44491 B14400.215;44546 B14400.183;44687 B1440\
    0.201;44733 B14400.184;44695 B14400.211;44741 B14400.185;44769 B14400.202;44787 B14400.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-678673) 67108864, degreeTerms% "12250 1;12\
    252 -1;23192 -1;23462 -1;30832 -1;31252 -1;30841 -1;31262 -1;37983 -1;38110 -1;30844 -1;31\
    265 -1;37984 -1;38111 -1;37992 -1;38118 -1;43706 -1;43723 -1;44096 -1;44128 -1;44480 -1;44\
    535 -1;44489 -1;44544 -1;44686 -1;44732 -1;44491 -1;44546 -1;44687 -1;44733 -1;44695 -1;44\
    741 -1;44769 -1;44787 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-90855) 8388608, degreeTerms% "12250 1;1225\
    1 -1;43653 -1;43806 -1;44085 -1;44119 -1;44094 -1;44126 -1;44479 -1;44534 -1;44096 -2;4412\
    8 -2;44480 -2;44535 -2;44489 -2;44544 -2;44686 -2;44732 -2;44491 -1;44546 -1;44687 -1;4473\
    3 -1;44695 -1;44741 -1;44769 -1;44787 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12251 B14400.142;43653 B14400.212;43806 B14400.171;44085 B14400.195;44119 B14400.172;44094 B14\
    400.226;44126 B14400.173;44479 B14400.196;44534 B14400.174;44096 B14400.213;44128 B14400.175;4\
    4480 B14400.197;44535 B14400.176;44489 B14400.209;44544 B14400.177;44686 B14400.198;44732 B144\
    00.178;44096 B14400.214;44128 B14400.179;44480 B14400.199;44535 B14400.180;44489 B14400.210;44\
    544 B14400.181;44686 B14400.200;44732 B14400.182;44491 B14400.215;44546 B14400.183;44687 B1440\
    0.201;44733 B14400.184;44695 B14400.211;44741 B14400.185;44769 B14400.202;44787 B14400.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14480


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1384539) 33554432, degreeTerms% "03782 1;03784 \
    -1;12261 -1;14418 -1;14446 -2;15727 -2;15726 -1;15904 -1;14465 -1;15737 -1;15765 -2;15910 -2;1\
    5909 -1;15938 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03784 B14400.125;12261 B14400.227;14446 B14400.144;14446 B14400.130;15726 B14400.131;14418 B14\
    400.152;15727 B14400.228;15727 B14400.229;15904 B14400.133;14465 B14400.230;15765 B14400.148;1\
    5765 B14400.138;15909 B14400.139;15737 B14400.154;15910 B14400.231;15910 B14400.232;15938 B144\
    00.141"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2925541) 67108864, degreeTerms% "03782 1;03785 \
    -1;12260 -1;14418 -1;14445 -2;15727 -2;15725 -1;15904 -1;14463 -1;15737 -1;15763 -2;15910 -2;1\
    5907 -1;15938 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03785 B14400.125;12260 B14400.233;14445 B14400.143;14445 B14400.128;15725 B14400.129;14418 B14\
    400.152;15727 B14400.228;15727 B14400.229;15904 B14400.133;14463 B14400.234;15763 B14400.147;1\
    5763 B14400.136;15907 B14400.137;15737 B14400.154;15910 B14400.231;15910 B14400.232;15938 B144\
    00.141"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-130449) 8388608, degreeTerms% "03782 1;0378\
    6 -1;12259 -1;14446 -1;14445 -1;15727 -1;14417 -1;15726 -1;15725 -1;15904 -1;14462 -1;1576\
    5 -1;15763 -1;15910 -1;15735 -1;15909 -1;15907 -1;15938 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03786 B14400.235;12259 B14400.142;14417 B14400.127;14445 B14400.143;15725 B14400.129;14446 B14\
    400.144;15726 B14400.131;15727 B14400.228;15904 B14400.133;14462 B14400.146;15735 B14400.135;1\
    5763 B14400.147;15907 B14400.137;15765 B14400.148;15909 B14400.139;15910 B14400.231;15938 B144\
    00.141"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-130449) 8388608, degreeTerms% "03782 1;0378\
    6 -1;12259 -1;14446 -1;14445 -1;15727 -1;14417 -1;15726 -1;15725 -1;15904 -1;14462 -1;1576\
    5 -1;15763 -1;15910 -1;15735 -1;15909 -1;15907 -1;15938 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-396631) 67108864, degreeTerms% "03782 1;03783 -\
    1;12284 -1;14465 -1;14463 -1;15737 -1;14462 -2;15765 -2;15763 -2;15910 -2;15735 -1;15909 -1;15\
    907 -1;15938 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03783 B14400.125;12284 B14400.236;14462 B14400.146;14462 B14400.134;15735 B14400.135;14463 B14\
    400.234;15763 B14400.147;15763 B14400.136;15907 B14400.137;14465 B14400.230;15765 B14400.148;1\
    5765 B14400.138;15909 B14400.139;15737 B14400.154;15910 B14400.231;15910 B14400.232;15938 B144\
    00.141"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2357) 67108864, degreeTerms% "12256 1;1226\
    1 -1;21614 -1;23454 -1;23460 -2;31254 -2;31261 -1;38112 -1;23463 -1;31256 -1;31263 -2;3811\
    3 -2;38117 -1;43724 -1;43807 -1;44120 -1;44127 -2;44536 -2;44543 -1;44734 -1;44129 -1;4453\
    7 -1;44545 -2;44735 -2;44740 -1;44788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12261 B14400.142;21614 B14400.155;23454 B14400.156;23460 B14400.157;31254 B14400.158;23460 B14\
    400.159;31254 B14400.160;31261 B14400.161;38112 B14400.162;23463 B14400.163;31256 B14400.164;3\
    1263 B14400.165;38113 B14400.166;31263 B14400.167;38113 B14400.168;38117 B14400.169;43724 B144\
    00.170;43807 B14400.171;44120 B14400.172;44127 B14400.173;44536 B14400.174;44127 B14400.175;44\
    536 B14400.176;44543 B14400.177;44734 B14400.178;44129 B14400.179;44537 B14400.180;44545 B1440\
    0.181;44735 B14400.182;44545 B14400.183;44735 B14400.184;44740 B14400.185;44788 B14400.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-338591) 67108864, degreeTerms% "12256 1;12260 -\
    1;23185 -1;23454 -1;30834 -2;31254 -2;37986 -1;38112 -1;30836 -1;31256 -1;37987 -2;38113 -2;43\
    708 -1;43724 -1;44088 -1;44120 -1;44481 -2;44536 -2;44688 -1;44734 -1;44482 -1;44537 -1;44689 \
    -2;44735 -2;44770 -1;44788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12260 B14400.142;23185 B14400.187;23454 B14400.156;30834 B14400.188;31254 B14400.158;30834 B14\
    400.189;31254 B14400.160;37986 B14400.190;38112 B14400.162;30836 B14400.191;31256 B14400.164;3\
    7987 B14400.192;38113 B14400.166;37987 B14400.193;38113 B14400.168;43708 B14400.194;43724 B144\
    00.170;44088 B14400.195;44120 B14400.172;44481 B14400.196;44536 B14400.174;44481 B14400.197;44\
    536 B14400.176;44688 B14400.198;44734 B14400.178;44482 B14400.199;44537 B14400.180;44689 B1440\
    0.200;44735 B14400.182;44689 B14400.201;44735 B14400.184;44770 B14400.202;44788 B14400.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-25421) 33554432, degreeTerms% "12256 1;1225\
    9 -1;23190 -1;23460 -1;30834 -1;31254 -1;30840 -1;31261 -1;37986 -1;38112 -1;30842 -1;3126\
    3 -1;37987 -1;38113 -1;37991 -1;38117 -1;43708 -1;43724 -1;44095 -1;44127 -1;44481 -1;4453\
    6 -1;44488 -1;44543 -1;44688 -1;44734 -1;44490 -1;44545 -1;44689 -1;44735 -1;44694 -1;4474\
    0 -1;44770 -1;44788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12259 B14400.237;23190 B14400.204;23460 B14400.157;30834 B14400.188;31254 B14400.158;30840 B14\
    400.205;31261 B14400.161;37986 B14400.190;38112 B14400.162;30842 B14400.206;31263 B14400.165;3\
    7987 B14400.192;38113 B14400.166;37991 B14400.207;38117 B14400.169;43708 B14400.194;43724 B144\
    00.170;44095 B14400.238;44127 B14400.173;44481 B14400.196;44536 B14400.174;44488 B14400.209;44\
    543 B14400.177;44688 B14400.198;44734 B14400.178;44490 B14400.210;44545 B14400.181;44689 B1440\
    0.200;44735 B14400.182;44694 B14400.211;44740 B14400.185;44770 B14400.202;44788 B14400.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-25421) 33554432, degreeTerms% "12256 1;1225\
    9 -1;23190 -1;23460 -1;30834 -1;31254 -1;30840 -1;31261 -1;37986 -1;38112 -1;30842 -1;3126\
    3 -1;37987 -1;38113 -1;37991 -1;38117 -1;43708 -1;43724 -1;44095 -1;44127 -1;44481 -1;4453\
    6 -1;44488 -1;44543 -1;44688 -1;44734 -1;44490 -1;44545 -1;44689 -1;44735 -1;44694 -1;4474\
    0 -1;44770 -1;44788 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-856113) 67108864, degreeTerms% "12256 1;12258 -\
    1;23193 -1;23463 -1;30836 -1;31256 -1;30842 -2;31263 -2;37987 -2;38113 -2;37991 -1;38117 -1;43\
    708 -1;43724 -1;44097 -1;44129 -1;44482 -1;44537 -1;44490 -2;44545 -2;44689 -2;44735 -2;44694 \
    -1;44740 -1;44770 -1;44788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12258 B14400.142;23193 B14400.239;23463 B14400.163;30836 B14400.191;31256 B14400.164;30842 B14\
    400.206;31263 B14400.165;37987 B14400.192;38113 B14400.166;30842 B14400.224;31263 B14400.167;3\
    7987 B14400.193;38113 B14400.168;37991 B14400.207;38117 B14400.169;43708 B14400.194;43724 B144\
    00.170;44097 B14400.214;44129 B14400.179;44482 B14400.199;44537 B14400.180;44490 B14400.210;44\
    545 B14400.181;44689 B14400.200;44735 B14400.182;44490 B14400.215;44545 B14400.183;44689 B1440\
    0.201;44735 B14400.184;44694 B14400.211;44740 B14400.185;44770 B14400.202;44788 B14400.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (59879) 8388608, degreeTerms% "12256 1;1225\
    7 -1;43654 -1;43807 -1;44088 -1;44120 -1;44095 -2;44127 -2;44481 -2;44536 -2;44488 -1;4454\
    3 -1;44688 -1;44734 -1;44097 -1;44129 -1;44482 -1;44537 -1;44490 -2;44545 -2;44689 -2;4473\
    5 -2;44694 -1;44740 -1;44770 -1;44788 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12257 B14400.142;43654 B14400.212;43807 B14400.171;44088 B14400.195;44120 B14400.172;44095 B14\
    400.238;44127 B14400.173;44481 B14400.196;44536 B14400.174;44095 B14400.240;44127 B14400.175;4\
    4481 B14400.197;44536 B14400.176;44488 B14400.209;44543 B14400.177;44688 B14400.198;44734 B144\
    00.178;44097 B14400.214;44129 B14400.179;44482 B14400.199;44537 B14400.180;44490 B14400.210;44\
    545 B14400.181;44689 B14400.200;44735 B14400.182;44490 B14400.215;44545 B14400.183;44689 B1440\
    0.201;44735 B14400.184;44694 B14400.211;44740 B14400.185;44770 B14400.202;44788 B14400.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12262 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (19295) 1048576, degreeTerms% "12262 1;12265 -1;\
    21615 -1;23469 -4;31272 -6;38120 -4;43725 -1;43798 -1;44130 -4;44547 -6;44742 -4;44789 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12265 B14400.142;21615 B14400.155;23469 B14400.156;23469 B14400.157;31272 B14400.158;23469 B14\
    400.159;31272 B14400.160;31272 B14400.161;38120 B14400.162;23469 B14400.163;31272 B14400.164;3\
    1272 B14400.165;38120 B14400.166;31272 B14400.167;38120 B14400.168;38120 B14400.169;43725 B144\
    00.170;43798 B14400.171;44130 B14400.172;44130 B14400.173;44547 B14400.174;44130 B14400.175;44\
    547 B14400.176;44547 B14400.177;44742 B14400.178;44130 B14400.179;44547 B14400.180;44547 B1440\
    0.181;44742 B14400.182;44547 B14400.183;44742 B14400.184;44742 B14400.185;44789 B14400.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12262 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-378869) 67108864, degreeTerms% "12262 1;12264 \
    -1;23194 -1;23469 -1;30845 -3;31272 -3;37994 -3;38120 -3;43710 -1;43725 -1;44098 -1;44130 -1;4\
    4492 -3;44547 -3;44696 -3;44742 -3;44771 -1;44789 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12264 B14400.241;23194 B14400.187;23469 B14400.156;30845 B14400.188;31272 B14400.158;30845 B14\
    400.189;31272 B14400.160;37994 B14400.190;38120 B14400.162;30845 B14400.191;31272 B14400.164;3\
    7994 B14400.192;38120 B14400.166;37994 B14400.193;38120 B14400.168;43710 B14400.194;43725 B144\
    00.170;44098 B14400.221;44130 B14400.172;44492 B14400.196;44547 B14400.174;44492 B14400.197;44\
    547 B14400.176;44696 B14400.198;44742 B14400.178;44492 B14400.199;44547 B14400.180;44696 B1440\
    0.200;44742 B14400.182;44696 B14400.201;44742 B14400.184;44771 B14400.202;44789 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-378869) 67108864, degreeTerms% "12262 1;12264 \
    -1;23194 -1;23469 -1;30845 -3;31272 -3;37994 -3;38120 -3;43710 -1;43725 -1;44098 -1;44130 -1;4\
    4492 -3;44547 -3;44696 -3;44742 -3;44771 -1;44789 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-378869) 67108864, degreeTerms% "12262 1;12264 \
    -1;23194 -1;23469 -1;30845 -3;31272 -3;37994 -3;38120 -3;43710 -1;43725 -1;44098 -1;44130 -1;4\
    4492 -3;44547 -3;44696 -3;44742 -3;44771 -1;44789 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-378869) 67108864, degreeTerms% "12262 1;12264 \
    -1;23194 -1;23469 -1;30845 -3;31272 -3;37994 -3;38120 -3;43710 -1;43725 -1;44098 -1;44130 -1;4\
    4492 -3;44547 -3;44696 -3;44742 -3;44771 -1;44789 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows14480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14496


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12262 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2124241) 67108864, degreeTerms% "12262 1;12263 \
    -1;43644 -1;43798 -1;44098 -4;44130 -4;44492 -6;44547 -6;44696 -4;44742 -4;44771 -1;44789 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12263 B14400.142;43644 B14400.212;43798 B14400.171;44098 B14400.221;44130 B14400.172;44098 B14\
    400.208;44130 B14400.173;44492 B14400.196;44547 B14400.174;44098 B14400.213;44130 B14400.175;4\
    4492 B14400.197;44547 B14400.176;44492 B14400.209;44547 B14400.177;44696 B14400.198;44742 B144\
    00.178;44098 B14400.214;44130 B14400.179;44492 B14400.199;44547 B14400.180;44492 B14400.210;44\
    547 B14400.181;44696 B14400.200;44742 B14400.182;44492 B14400.215;44547 B14400.183;44696 B1440\
    0.201;44742 B14400.184;44696 B14400.211;44742 B14400.185;44771 B14400.202;44789 B14400.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-484733) 67108864, degreeTerms% "12266 1;12270 -\
    1;21617 -1;23470 -2;31273 -1;23472 -2;31274 -4;38121 -2;31276 -1;38122 -2;43726 -1;43802 -1;44\
    133 -2;44550 -1;44134 -2;44551 -4;44745 -2;44552 -1;44746 -2;44791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12270 B14400.142;21617 B14400.155;23470 B14400.156;23470 B14400.157;31273 B14400.158;23472 B14\
    400.159;31274 B14400.160;31274 B14400.161;38121 B14400.162;23472 B14400.163;31274 B14400.164;3\
    1274 B14400.165;38121 B14400.166;31276 B14400.167;38122 B14400.168;38122 B14400.169;43726 B144\
    00.170;43802 B14400.171;44133 B14400.172;44133 B14400.173;44550 B14400.174;44134 B14400.175;44\
    551 B14400.176;44551 B14400.177;44745 B14400.178;44134 B14400.179;44551 B14400.180;44551 B1440\
    0.181;44745 B14400.182;44552 B14400.183;44746 B14400.184;44746 B14400.185;44791 B14400.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-111717) 33554432, degreeTerms% "12266 1;12269 -\
    1;23191 -1;23470 -1;30846 -1;31273 -1;30847 -2;31274 -2;37995 -2;38121 -2;37996 -1;38122 -1;43\
    711 -1;43726 -1;44092 -1;44133 -1;44495 -1;44550 -1;44496 -2;44551 -2;44699 -2;44745 -2;44700 \
    -1;44746 -1;44773 -1;44791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12269 B14400.220;23191 B14400.225;23470 B14400.156;30846 B14400.188;31273 B14400.158;30847 B14\
    400.189;31274 B14400.160;37995 B14400.190;38121 B14400.162;30847 B14400.191;31274 B14400.164;3\
    7995 B14400.192;38121 B14400.166;37996 B14400.193;38122 B14400.168;43711 B14400.194;43726 B144\
    00.170;44092 B14400.195;44133 B14400.172;44495 B14400.196;44550 B14400.174;44496 B14400.197;44\
    551 B14400.176;44699 B14400.198;44745 B14400.178;44496 B14400.199;44551 B14400.180;44699 B1440\
    0.200;44745 B14400.182;44700 B14400.201;44746 B14400.184;44773 B14400.202;44791 B14400.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-111717) 33554432, degreeTerms% "12266 1;12269 -\
    1;23191 -1;23470 -1;30846 -1;31273 -1;30847 -2;31274 -2;37995 -2;38121 -2;37996 -1;38122 -1;43\
    711 -1;43726 -1;44092 -1;44133 -1;44495 -1;44550 -1;44496 -2;44551 -2;44699 -2;44745 -2;44700 \
    -1;44746 -1;44773 -1;44791 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (118377) 33554432, degreeTerms% "12266 1;1226\
    8 -1;23196 -1;23472 -1;30847 -2;31274 -2;37995 -1;38121 -1;30849 -1;31276 -1;37996 -2;3812\
    2 -2;43711 -1;43726 -1;44101 -1;44134 -1;44496 -2;44551 -2;44699 -1;44745 -1;44497 -1;4455\
    2 -1;44700 -2;44746 -2;44773 -1;44791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12268 B14400.222;23196 B14400.223;23472 B14400.159;30847 B14400.189;31274 B14400.160;30847 B14\
    400.205;31274 B14400.161;37995 B14400.190;38121 B14400.162;30849 B14400.224;31276 B14400.167;3\
    7996 B14400.193;38122 B14400.168;37996 B14400.207;38122 B14400.169;43711 B14400.194;43726 B144\
    00.170;44101 B14400.213;44134 B14400.175;44496 B14400.197;44551 B14400.176;44496 B14400.209;44\
    551 B14400.177;44699 B14400.198;44745 B14400.178;44497 B14400.215;44552 B14400.183;44700 B1440\
    0.201;44746 B14400.184;44700 B14400.211;44746 B14400.185;44773 B14400.202;44791 B14400.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (118377) 33554432, degreeTerms% "12266 1;1226\
    8 -1;23196 -1;23472 -1;30847 -2;31274 -2;37995 -1;38121 -1;30849 -1;31276 -1;37996 -2;3812\
    2 -2;43711 -1;43726 -1;44101 -1;44134 -1;44496 -2;44551 -2;44699 -1;44745 -1;44497 -1;4455\
    2 -1;44700 -2;44746 -2;44773 -1;44791 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (99365) 16777216, degreeTerms% "12266 1;12267 -1;\
    43647 -1;43802 -1;44092 -2;44133 -2;44495 -1;44550 -1;44101 -2;44134 -2;44496 -4;44551 -4;4469\
    9 -2;44745 -2;44497 -1;44552 -1;44700 -2;44746 -2;44773 -1;44791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12267 B14400.142;43647 B14400.212;43802 B14400.171;44092 B14400.195;44133 B14400.172;44092 B14\
    400.226;44133 B14400.173;44495 B14400.196;44550 B14400.174;44101 B14400.213;44134 B14400.175;4\
    4496 B14400.197;44551 B14400.176;44496 B14400.209;44551 B14400.177;44699 B14400.198;44745 B144\
    00.178;44101 B14400.214;44134 B14400.179;44496 B14400.199;44551 B14400.180;44496 B14400.210;44\
    551 B14400.181;44699 B14400.200;44745 B14400.182;44497 B14400.215;44552 B14400.183;44700 B1440\
    0.201;44746 B14400.184;44700 B14400.211;44746 B14400.185;44773 B14400.202;44791 B14400.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03760 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-7654715) 67108864, degreeTerms% "03760 1;03761 \
    -1;12275 -1;14423 -2;15702 -1;14485 -2;15742 -4;15889 -2;15797 -1;15914 -2;15930 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03761 B14400.125;12275 B14400.236;14423 B14400.146;14423 B14400.134;15702 B14400.135;14485 B14\
    400.153;15742 B14400.147;15742 B14400.136;15889 B14400.137;14485 B14400.219;15742 B14400.148;1\
    5742 B14400.138;15889 B14400.139;15797 B14400.154;15914 B14400.149;15914 B14400.140;15930 B144\
    00.242"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03760 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1159419) 67108864, degreeTerms% "03760 1;03764 \
    -1;12237 -1;14423 -1;14401 -1;15702 -1;14421 -2;15742 -2;15701 -2;15889 -2;15740 -1;15914 -1;1\
    5888 -1;15930 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03764 B14400.235;12237 B14400.142;14401 B14400.127;14421 B14400.143;15701 B14400.129;14421 B14\
    400.144;15701 B14400.131;15740 B14400.145;15888 B14400.243;14423 B14400.146;15702 B14400.135;1\
    5742 B14400.147;15889 B14400.137;15742 B14400.148;15889 B14400.139;15914 B14400.149;15930 B144\
    00.242"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1159419) 67108864, degreeTerms% "03760 1;03764 \
    -1;12237 -1;14423 -1;14401 -1;15702 -1;14421 -2;15742 -2;15701 -2;15889 -2;15740 -1;15914 -1;1\
    5888 -1;15930 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03760 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-916055) 67108864, degreeTerms% "03760 1;03762 \
    -1;12273 -1;14485 -1;14421 -2;15742 -2;15701 -1;15889 -1;14483 -1;15797 -1;15740 -2;15914 -2;1\
    5888 -1;15930 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03762 B14400.244;12273 B14400.151;14421 B14400.143;14421 B14400.128;15701 B14400.129;14483 B14\
    400.152;15740 B14400.145;15740 B14400.132;15888 B14400.243;14485 B14400.153;15742 B14400.147;1\
    5742 B14400.136;15889 B14400.137;15797 B14400.154;15914 B14400.149;15914 B14400.140;15930 B144\
    00.242"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-916055) 67108864, degreeTerms% "03760 1;03762 \
    -1;12273 -1;14485 -1;14421 -2;15742 -2;15701 -1;15889 -1;14483 -1;15797 -1;15740 -2;15914 -2;1\
    5888 -1;15930 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1468431) 16777216, degreeTerms% "12271 1;1\
    2275 -1;21618 -1;23473 -2;31277 -1;23480 -2;31281 -4;38123 -2;31291 -1;38127 -2;43727 -1;4\
    3810 -1;44142 -2;44564 -1;44146 -2;44567 -4;44757 -2;44572 -1;44761 -2;44792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12275 B14400.142;21618 B14400.155;23473 B14400.156;23473 B14400.157;31277 B14400.158;23480 B14\
    400.159;31281 B14400.160;31281 B14400.161;38123 B14400.162;23480 B14400.163;31281 B14400.164;3\
    1281 B14400.165;38123 B14400.166;31291 B14400.167;38127 B14400.168;38127 B14400.169;43727 B144\
    00.170;43810 B14400.171;44142 B14400.172;44142 B14400.173;44564 B14400.174;44146 B14400.175;44\
    567 B14400.176;44567 B14400.177;44757 B14400.178;44146 B14400.179;44567 B14400.180;44567 B1440\
    0.181;44757 B14400.182;44572 B14400.183;44761 B14400.184;44761 B14400.185;44792 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (748105) 67108864, degreeTerms% "12271 1;12274 -\
    1;23186 -1;23473 -1;30850 -1;31277 -1;30854 -2;31281 -2;37998 -2;38123 -2;38004 -1;38127 -1;43\
    713 -1;43727 -1;44089 -1;44142 -1;44509 -1;44564 -1;44512 -2;44567 -2;44711 -2;44757 -2;44715 \
    -1;44761 -1;44774 -1;44792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12274 B14400.220;23186 B14400.225;23473 B14400.156;30850 B14400.188;31277 B14400.158;30854 B14\
    400.189;31281 B14400.160;37998 B14400.190;38123 B14400.162;30854 B14400.191;31281 B14400.164;3\
    7998 B14400.192;38123 B14400.166;38004 B14400.193;38127 B14400.168;43713 B14400.194;43727 B144\
    00.170;44089 B14400.195;44142 B14400.172;44509 B14400.196;44564 B14400.174;44512 B14400.197;44\
    567 B14400.176;44711 B14400.198;44757 B14400.178;44512 B14400.199;44567 B14400.180;44711 B1440\
    0.200;44757 B14400.182;44715 B14400.201;44761 B14400.184;44774 B14400.202;44792 B14400.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (748105) 67108864, degreeTerms% "12271 1;12274 -\
    1;23186 -1;23473 -1;30850 -1;31277 -1;30854 -2;31281 -2;37998 -2;38123 -2;38004 -1;38127 -1;43\
    713 -1;43727 -1;44089 -1;44142 -1;44509 -1;44564 -1;44512 -2;44567 -2;44711 -2;44757 -2;44715 \
    -1;44761 -1;44774 -1;44792 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (504179) 67108864, degreeTerms% "12271 1;12273 -\
    1;23197 -1;23480 -1;30854 -2;31281 -2;37998 -1;38123 -1;30864 -1;31291 -1;38004 -2;38127 -2;43\
    713 -1;43727 -1;44104 -1;44146 -1;44512 -2;44567 -2;44711 -1;44757 -1;44517 -1;44572 -1;44715 \
    -2;44761 -2;44774 -1;44792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12273 B14400.222;23197 B14400.223;23480 B14400.159;30854 B14400.189;31281 B14400.160;30854 B14\
    400.205;31281 B14400.161;37998 B14400.190;38123 B14400.162;30864 B14400.224;31291 B14400.167;3\
    8004 B14400.193;38127 B14400.168;38004 B14400.207;38127 B14400.169;43713 B14400.194;43727 B144\
    00.170;44104 B14400.245;44146 B14400.175;44512 B14400.197;44567 B14400.176;44512 B14400.209;44\
    567 B14400.177;44711 B14400.198;44757 B14400.178;44517 B14400.215;44572 B14400.183;44715 B1440\
    0.201;44761 B14400.184;44715 B14400.211;44761 B14400.185;44774 B14400.202;44792 B14400.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14512


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (504179) 67108864, degreeTerms% "12271 1;1227\
    3 -1;23197 -1;23480 -1;30854 -2;31281 -2;37998 -1;38123 -1;30864 -1;31291 -1;38004 -2;3812\
    7 -2;43713 -1;43727 -1;44104 -1;44146 -1;44512 -2;44567 -2;44711 -1;44757 -1;44517 -1;4457\
    2 -1;44715 -2;44761 -2;44774 -1;44792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12273 B14400.222;23197 B14400.223;23480 B14400.159;30854 B14400.189;31281 B14400.160;30854 B14\
    400.205;31281 B14400.161;37998 B14400.190;38123 B14400.162;30864 B14400.224;31291 B14400.167;3\
    8004 B14400.193;38127 B14400.168;38004 B14400.207;38127 B14400.169;43713 B14400.194;43727 B144\
    00.170;44104 B14400.245;44146 B14400.175;44512 B14400.197;44567 B14400.176;44512 B14400.209;44\
    567 B14400.177;44711 B14400.198;44757 B14400.178;44517 B14400.215;44572 B14400.183;44715 B1440\
    0.201;44761 B14400.184;44715 B14400.211;44761 B14400.185;44774 B14400.202;44792 B14400.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-94011) 33554432, degreeTerms% "12271 1;1227\
    2 -1;43655 -1;43810 -1;44089 -2;44142 -2;44509 -1;44564 -1;44104 -2;44146 -2;44512 -4;4456\
    7 -4;44711 -2;44757 -2;44517 -1;44572 -1;44715 -2;44761 -2;44774 -1;44792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12272 B14400.142;43655 B14400.212;43810 B14400.171;44089 B14400.195;44142 B14400.172;44089 B14\
    400.226;44142 B14400.173;44509 B14400.196;44564 B14400.174;44104 B14400.245;44146 B14400.175;4\
    4512 B14400.197;44567 B14400.176;44512 B14400.209;44567 B14400.177;44711 B14400.198;44757 B144\
    00.178;44104 B14400.246;44146 B14400.179;44512 B14400.199;44567 B14400.180;44512 B14400.210;44\
    567 B14400.181;44711 B14400.200;44757 B14400.182;44517 B14400.215;44572 B14400.183;44715 B1440\
    0.201;44761 B14400.184;44715 B14400.211;44761 B14400.185;44774 B14400.202;44792 B14400.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-823893) 67108864, degreeTerms% "03768 1;03769 -\
    1;12281 -1;14429 -1;14458 -2;15713 -2;15759 -1;15893 -1;14490 -1;15747 -1;15777 -2;15899 -2;15\
    923 -1;15933 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03769 B14400.125;12281 B14400.236;14429 B14400.146;14458 B14400.134;15713 B14400.135;14458 B14\
    400.153;15713 B14400.147;15759 B14400.136;15893 B14400.137;14490 B14400.219;15747 B14400.148;1\
    5777 B14400.138;15899 B14400.139;15777 B14400.154;15899 B14400.149;15923 B14400.140;15933 B144\
    00.242"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-115887) 16777216, degreeTerms% "03768 1;03776 -\
    1;12242 -1;14429 -1;14405 -2;15713 -2;15706 -1;15893 -1;14427 -1;15747 -1;15711 -2;15899 -2;15\
    892 -1;15933 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03776 B14400.125;12242 B14400.142;14405 B14400.127;14405 B14400.143;15706 B14400.129;14427 B14\
    400.144;15711 B14400.131;15711 B14400.145;15892 B14400.243;14429 B14400.146;15713 B14400.135;1\
    5713 B14400.147;15893 B14400.137;15747 B14400.148;15899 B14400.139;15899 B14400.149;15933 B144\
    00.242"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-54471) 8388608, degreeTerms% "03768 1;03772 -1;\
    12252 -1;14458 -1;14405 -1;15713 -1;14439 -1;15759 -1;15706 -1;15893 -1;14455 -1;15777 -1;1571\
    1 -1;15899 -1;15757 -1;15923 -1;15892 -1;15933 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03772 B14400.216;12252 B14400.126;14405 B14400.127;14439 B14400.128;15706 B14400.129;14455 B14\
    400.130;15711 B14400.131;15757 B14400.132;15892 B14400.243;14458 B14400.134;15713 B14400.135;1\
    5759 B14400.136;15893 B14400.137;15777 B14400.138;15899 B14400.139;15923 B14400.140;15933 B144\
    00.242"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-54471) 8388608, degreeTerms% "03768 1;03772 -1;\
    12252 -1;14458 -1;14405 -1;15713 -1;14439 -1;15759 -1;15706 -1;15893 -1;14455 -1;15777 -1;1571\
    1 -1;15899 -1;15757 -1;15923 -1;15892 -1;15933 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1498619) 67108864, degreeTerms% "03768 1;03770 \
    -1;12278 -1;14490 -1;14427 -1;15747 -1;14455 -2;15777 -2;15711 -2;15899 -2;15757 -1;15923 -1;1\
    5892 -1;15933 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03770 B14400.125;12278 B14400.218;14427 B14400.144;14455 B14400.130;15711 B14400.131;14455 B14\
    400.152;15711 B14400.145;15757 B14400.132;15892 B14400.243;14490 B14400.219;15747 B14400.148;1\
    5777 B14400.138;15899 B14400.139;15777 B14400.154;15899 B14400.149;15923 B14400.140;15933 B144\
    00.242"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1363881) 67108864, degreeTerms% "12276 1;12281 \
    -1;21619 -1;23474 -1;23476 -2;31278 -2;31284 -1;38124 -1;23481 -1;31282 -1;31287 -2;38125 -2;3\
    8129 -1;43728 -1;43811 -1;44143 -1;44144 -2;44565 -2;44569 -1;44758 -1;44147 -1;44568 -1;4457\
    1 -2;44759 -2;44762 -1;44793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12281 B14400.142;21619 B14400.155;23474 B14400.156;23476 B14400.157;31278 B14400.158;23476 B14\
    400.159;31278 B14400.160;31284 B14400.161;38124 B14400.162;23481 B14400.163;31282 B14400.164;3\
    1287 B14400.165;38125 B14400.166;31287 B14400.167;38125 B14400.168;38129 B14400.169;43728 B144\
    00.170;43811 B14400.171;44143 B14400.172;44144 B14400.173;44565 B14400.174;44144 B14400.175;44\
    565 B14400.176;44569 B14400.177;44758 B14400.178;44147 B14400.179;44568 B14400.180;44571 B1440\
    0.181;44759 B14400.182;44571 B14400.183;44759 B14400.184;44762 B14400.185;44793 B14400.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1011757) 67108864, degreeTerms% "12276 1;12280 \
    -1;23187 -1;23474 -1;30851 -2;31278 -2;37999 -1;38124 -1;30855 -1;31282 -1;38000 -2;38125 -2;4\
    3714 -1;43728 -1;44090 -1;44143 -1;44510 -2;44565 -2;44712 -1;44758 -1;44513 -1;44568 -1;4471\
    3 -2;44759 -2;44775 -1;44793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12280 B14400.142;23187 B14400.225;23474 B14400.156;30851 B14400.188;31278 B14400.158;30851 B14\
    400.189;31278 B14400.160;37999 B14400.190;38124 B14400.162;30855 B14400.191;31282 B14400.164;3\
    8000 B14400.192;38125 B14400.166;38000 B14400.193;38125 B14400.168;43714 B14400.194;43728 B144\
    00.170;44090 B14400.195;44143 B14400.172;44510 B14400.196;44565 B14400.174;44510 B14400.197;44\
    565 B14400.176;44712 B14400.198;44758 B14400.178;44513 B14400.199;44568 B14400.180;44713 B1440\
    0.200;44759 B14400.182;44713 B14400.201;44759 B14400.184;44775 B14400.202;44793 B14400.186"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-515597) 67108864, degreeTerms% "12276 1;12279 -\
    1;23192 -1;23476 -1;30851 -1;31278 -1;30857 -1;31284 -1;37999 -1;38124 -1;30860 -1;31287 -1;38\
    000 -1;38125 -1;38006 -1;38129 -1;43714 -1;43728 -1;44096 -1;44144 -1;44510 -1;44565 -1;44514 \
    -1;44569 -1;44712 -1;44758 -1;44516 -1;44571 -1;44713 -1;44759 -1;44716 -1;44762 -1;44775 -1;4\
    4793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12279 B14400.237;23192 B14400.247;23476 B14400.157;30851 B14400.188;31278 B14400.158;30857 B14\
    400.205;31284 B14400.161;37999 B14400.190;38124 B14400.162;30860 B14400.206;31287 B14400.165;3\
    8000 B14400.192;38125 B14400.166;38006 B14400.207;38129 B14400.169;43714 B14400.194;43728 B144\
    00.170;44096 B14400.226;44144 B14400.173;44510 B14400.196;44565 B14400.174;44514 B14400.209;44\
    569 B14400.177;44712 B14400.198;44758 B14400.178;44516 B14400.210;44571 B14400.181;44713 B1440\
    0.200;44759 B14400.182;44716 B14400.211;44762 B14400.185;44775 B14400.202;44793 B14400.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-515597) 67108864, degreeTerms% "12276 1;12\
    279 -1;23192 -1;23476 -1;30851 -1;31278 -1;30857 -1;31284 -1;37999 -1;38124 -1;30860 -1;31\
    287 -1;38000 -1;38125 -1;38006 -1;38129 -1;43714 -1;43728 -1;44096 -1;44144 -1;44510 -1;44\
    565 -1;44514 -1;44569 -1;44712 -1;44758 -1;44516 -1;44571 -1;44713 -1;44759 -1;44716 -1;44\
    762 -1;44775 -1;44793 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-780205) 33554432, degreeTerms% "12276 1;12278 \
    -1;23198 -1;23481 -1;30855 -1;31282 -1;30860 -2;31287 -2;38000 -2;38125 -2;38006 -1;38129 -1;4\
    3714 -1;43728 -1;44105 -1;44147 -1;44513 -1;44568 -1;44516 -2;44571 -2;44713 -2;44759 -2;4471\
    6 -1;44762 -1;44775 -1;44793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12278 B14400.142;23198 B14400.239;23481 B14400.163;30855 B14400.191;31282 B14400.164;30860 B14\
    400.206;31287 B14400.165;38000 B14400.192;38125 B14400.166;30860 B14400.224;31287 B14400.167;3\
    8000 B14400.193;38125 B14400.168;38006 B14400.207;38129 B14400.169;43714 B14400.194;43728 B144\
    00.170;44105 B14400.246;44147 B14400.179;44513 B14400.199;44568 B14400.180;44516 B14400.210;44\
    571 B14400.181;44713 B14400.200;44759 B14400.182;44516 B14400.215;44571 B14400.183;44713 B1440\
    0.201;44759 B14400.184;44716 B14400.211;44762 B14400.185;44775 B14400.202;44793 B14400.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1570705) 67108864, degreeTerms% "12276 1;1\
    2277 -1;43656 -1;43811 -1;44090 -1;44143 -1;44096 -2;44144 -2;44510 -2;44565 -2;44514 -1;4\
    4569 -1;44712 -1;44758 -1;44105 -1;44147 -1;44513 -1;44568 -1;44516 -2;44571 -2;44713 -2;4\
    4759 -2;44716 -1;44762 -1;44775 -1;44793 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12277 B14400.142;43656 B14400.212;43811 B14400.171;44090 B14400.195;44143 B14400.172;44096 B14\
    400.226;44144 B14400.173;44510 B14400.196;44565 B14400.174;44096 B14400.245;44144 B14400.175;4\
    4510 B14400.197;44565 B14400.176;44514 B14400.209;44569 B14400.177;44712 B14400.198;44758 B144\
    00.178;44105 B14400.246;44147 B14400.179;44513 B14400.199;44568 B14400.180;44516 B14400.210;44\
    571 B14400.181;44713 B14400.200;44759 B14400.182;44516 B14400.215;44571 B14400.183;44713 B1440\
    0.201;44759 B14400.184;44716 B14400.211;44762 B14400.185;44775 B14400.202;44793 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03780 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-576335) 67108864, degreeTerms% "03780 1;03781 \
    -1;12285 -1;14464 -4;15736 -2;15764 -4;15908 -4;15937 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03781 B14400.125;12285 B14400.236;14464 B14400.146;14464 B14400.134;15736 B14400.135;14464 B14\
    400.234;15764 B14400.147;15764 B14400.136;15908 B14400.137;14464 B14400.230;15764 B14400.148;1\
    5764 B14400.138;15908 B14400.139;15736 B14400.154;15908 B14400.248;15908 B14400.249;15937 B144\
    00.242"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03780 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-154749) 33554432, degreeTerms% "03780 1;03783 \
    -1;12258 -1;14464 -1;14416 -1;15736 -1;14444 -2;15764 -2;15724 -3;15908 -3;15903 -1;15937 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03783 B14400.250;12258 B14400.142;14416 B14400.127;14444 B14400.143;15724 B14400.129;14444 B14\
    400.144;15724 B14400.131;15724 B14400.251;15903 B14400.243;14464 B14400.146;15736 B14400.135;1\
    5764 B14400.147;15908 B14400.137;15764 B14400.148;15908 B14400.139;15908 B14400.248;15937 B144\
    00.242"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-154749) 33554432, degreeTerms% "03780 1;03783 \
    -1;12258 -1;14464 -1;14416 -1;15736 -1;14444 -2;15764 -2;15724 -3;15908 -3;15903 -1;15937 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14512
end
end

/- ENReplay.Batches.Degree.B0227 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14528


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03780 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-154749) 33554432, degreeTerms% "03780 1;03783 -\
    1;12258 -1;14464 -1;14444 -2;15764 -2;15724 -3;15908 -3;14416 -1;15736 -1;15903 -1;15937 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03783 B14400.250;12258 B14400.142;14416 B14400.127;14444 B14400.143;15724 B14400.129;14444 B14\
    400.144;15724 B14400.131;15724 B14400.251;15903 B14400.243;14464 B14400.146;15736 B14400.135;1\
    5764 B14400.147;15908 B14400.137;15764 B14400.148;15908 B14400.139;15908 B14400.248;15937 B144\
    00.242"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-154749) 33554432, degreeTerms% "03780 1;03783 -\
    1;12258 -1;14464 -1;14444 -2;15764 -2;15724 -3;15908 -3;14416 -1;15736 -1;15903 -1;15937 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12282 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-24015) 4194304, degreeTerms% "12282 1;12285 -1;\
    21620 -1;23477 -4;31280 -2;31285 -4;38126 -4;43729 -1;43812 -1;44145 -4;44566 -2;44570 -4;4476\
    0 -4;44794 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12285 B14400.142;21620 B14400.155;23477 B14400.156;23477 B14400.157;31280 B14400.158;23477 B14\
    400.252;31285 B14400.160;31285 B14400.161;38126 B14400.162;23477 B14400.253;31285 B14400.164;3\
    1285 B14400.165;38126 B14400.166;31280 B14400.167;38126 B14400.254;38126 B14400.255;43729 B144\
    00.170;43812 B14400.171;44145 B14400.172;44145 B14400.173;44566 B14400.174;44145 B14400.256;44\
    570 B14400.176;44570 B14400.177;44760 B14400.178;44145 B14400.257;44570 B14400.180;44570 B1440\
    0.181;44760 B14400.182;44566 B14400.183;44760 B14400.258;44760 B14400.259;44794 B14400.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12282 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (143675) 67108864, degreeTerms% "12282 1;1228\
    4 -1;23193 -1;23477 -1;30853 -1;31280 -1;30858 -2;31285 -2;38002 -3;38126 -3;43716 -1;4372\
    9 -1;44097 -1;44145 -1;44511 -1;44566 -1;44515 -2;44570 -2;44714 -3;44760 -3;44776 -1;4479\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12284 B14400.260;23193 B14400.225;23477 B14400.156;30853 B14400.188;31280 B14400.158;30858 B14\
    400.189;31285 B14400.160;38002 B14400.190;38126 B14400.162;30858 B14400.191;31285 B14400.164;3\
    8002 B14400.192;38126 B14400.166;38002 B14400.261;38126 B14400.254;43716 B14400.194;43729 B144\
    00.170;44097 B14400.195;44145 B14400.172;44511 B14400.196;44566 B14400.174;44515 B14400.197;44\
    570 B14400.176;44714 B14400.198;44760 B14400.178;44515 B14400.199;44570 B14400.180;44714 B1440\
    0.200;44760 B14400.182;44714 B14400.262;44760 B14400.258;44776 B14400.202;44794 B14400.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (143675) 67108864, degreeTerms% "12282 1;1228\
    4 -1;23193 -1;23477 -1;30853 -1;31280 -1;30858 -2;31285 -2;38002 -3;38126 -3;43716 -1;4372\
    9 -1;44097 -1;44145 -1;44511 -1;44566 -1;44515 -2;44570 -2;44714 -3;44760 -3;44776 -1;4479\
    4 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12282 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (143675) 67108864, degreeTerms% "12282 1;1228\
    4 -1;23193 -1;23477 -1;30858 -2;31285 -2;38002 -3;38126 -3;30853 -1;31280 -1;43716 -1;4372\
    9 -1;44097 -1;44145 -1;44515 -2;44570 -2;44714 -3;44760 -3;44511 -1;44566 -1;44776 -1;4479\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12284 B14400.260;23193 B14400.225;23477 B14400.156;30853 B14400.188;31280 B14400.158;30858 B14\
    400.189;31285 B14400.160;38002 B14400.190;38126 B14400.162;30858 B14400.191;31285 B14400.164;3\
    8002 B14400.192;38126 B14400.166;38002 B14400.261;38126 B14400.254;43716 B14400.194;43729 B144\
    00.170;44097 B14400.195;44145 B14400.172;44511 B14400.196;44566 B14400.174;44515 B14400.197;44\
    570 B14400.176;44714 B14400.198;44760 B14400.178;44515 B14400.199;44570 B14400.180;44714 B1440\
    0.200;44760 B14400.182;44714 B14400.262;44760 B14400.258;44776 B14400.202;44794 B14400.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (143675) 67108864, degreeTerms% "12282 1;1228\
    4 -1;23193 -1;23477 -1;30858 -2;31285 -2;38002 -3;38126 -3;30853 -1;31280 -1;43716 -1;4372\
    9 -1;44097 -1;44145 -1;44515 -2;44570 -2;44714 -3;44760 -3;44511 -1;44566 -1;44776 -1;4479\
    4 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12282 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-515211) 67108864, degreeTerms% "12282 1;12283 -\
    1;43657 -1;43812 -1;44097 -4;44145 -4;44511 -2;44566 -2;44515 -4;44570 -4;44714 -4;44760 -4;44\
    776 -1;44794 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12283 B14400.142;43657 B14400.212;43812 B14400.171;44097 B14400.195;44145 B14400.172;44097 B14\
    400.226;44145 B14400.173;44511 B14400.196;44566 B14400.174;44097 B14400.263;44145 B14400.256;4\
    4515 B14400.197;44570 B14400.176;44515 B14400.209;44570 B14400.177;44714 B14400.198;44760 B144\
    00.178;44097 B14400.264;44145 B14400.257;44515 B14400.199;44570 B14400.180;44515 B14400.210;44\
    570 B14400.181;44714 B14400.200;44760 B14400.182;44511 B14400.215;44566 B14400.183;44714 B1440\
    0.262;44760 B14400.258;44714 B14400.265;44760 B14400.259;44776 B14400.202;44794 B14400.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-15311) 262144, degreeTerms% "12286 1;12291 \
    -1;21685 -1;23501 -1;25142 -1;32082 -1;25155 -2;32155 -2;32121 -2;38146 -2;34778 -1;38446 \
    -1;43749 -1;43863 -1;23512 -1;43743 -1;32106 -1;43770 -1;32182 -2;43857 -2;38170 -2;43917 \
    -2;38470 -1;44848 -1;43890 -1;44883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12291 B14400.266;21685 B14400.267;23501 B14400.268;25142 B14400.269;32082 B14400.270;25155 B14\
    400.271;32155 B14400.272;32121 B14400.273;38146 B14400.274;25155 B14400.275;32155 B14400.276;3\
    2121 B14400.277;38146 B14400.278;34778 B14400.279;38446 B14400.280;43749 B14400.281;43863 B144\
    00.282;23512 B14400.283;43743 B14400.284;32106 B14400.285;43770 B14400.286;32182 B14400.287;43\
    857 B14400.288;38170 B14400.289;43917 B14400.290;32182 B14400.291;43857 B14400.292;38170 B1440\
    0.293;43917 B14400.294;38470 B14400.295;44848 B14400.296;43890 B14400.297;44883 B14400.298"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-833899) 67108864, degreeTerms% "12286 1;12290 -\
    1;22050 -1;23501 -1;25177 -1;32082 -1;28256 -2;32155 -2;32200 -2;38146 -2;38233 -1;38446 -1;43\
    834 -1;43863 -1;32038 -1;43743 -1;34793 -1;43770 -1;38252 -2;43857 -2;38492 -2;43917 -2;44813 \
    -1;44848 -1;44861 -1;44883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12290 B14400.266;22050 B14400.299;23501 B14400.268;25177 B14400.300;32082 B14400.270;28256 B14\
    400.301;32155 B14400.272;32200 B14400.302;38146 B14400.274;28256 B14400.303;32155 B14400.276;3\
    2200 B14400.304;38146 B14400.278;38233 B14400.305;38446 B14400.280;43834 B14400.306;43863 B144\
    00.282;32038 B14400.307;43743 B14400.284;34793 B14400.308;43770 B14400.286;38252 B14400.309;43\
    857 B14400.288;38492 B14400.310;43917 B14400.290;38252 B14400.311;43857 B14400.292;38492 B1440\
    0.312;43917 B14400.294;44813 B14400.313;44848 B14400.296;44861 B14400.314;44883 B14400.298"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2151701) 67108864, degreeTerms% "12286 1;1\
    2289 -1;21704 -1;25142 -1;25177 -1;32082 -1;23522 -2;32121 -2;32200 -2;38146 -2;43730 -1;4\
    3749 -1;43834 -1;43863 -1;25191 -1;32106 -1;34793 -1;43770 -1;32209 -2;38170 -2;38492 -2;4\
    3917 -2;43848 -1;43890 -1;44861 -1;44883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12289 B14400.266;21704 B14400.315;25142 B14400.269;25177 B14400.300;32082 B14400.270;23522 B14\
    400.316;32121 B14400.273;32200 B14400.302;38146 B14400.274;23522 B14400.317;32121 B14400.277;3\
    2200 B14400.304;38146 B14400.278;43730 B14400.318;43749 B14400.281;43834 B14400.306;43863 B144\
    00.282;25191 B14400.319;32106 B14400.285;34793 B14400.308;43770 B14400.286;32209 B14400.320;38\
    170 B14400.289;38492 B14400.310;43917 B14400.290;32209 B14400.321;38170 B14400.293;38492 B1440\
    0.312;43917 B14400.294;43848 B14400.322;43890 B14400.297;44861 B14400.314;44883 B14400.298"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-490447) 16777216, degreeTerms% "12286 1;12\
    288 -1;22075 -1;25155 -1;28256 -1;32155 -1;23522 -1;32121 -1;32200 -1;38146 -1;32050 -1;34\
    778 -1;38233 -1;38446 -1;43730 -1;43749 -1;43834 -1;43863 -1;28279 -1;32182 -1;38252 -1;43\
    857 -1;32209 -1;38170 -1;38492 -1;43917 -1;38245 -1;38470 -1;44813 -1;44848 -1;43848 -1;43\
    890 -1;44861 -1;44883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12288 B14400.323;22075 B14400.324;25155 B14400.271;28256 B14400.301;32155 B14400.272;23522 B14\
    400.316;32121 B14400.273;32200 B14400.302;38146 B14400.274;32050 B14400.325;34778 B14400.279;3\
    8233 B14400.305;38446 B14400.280;43730 B14400.318;43749 B14400.281;43834 B14400.306;43863 B144\
    00.282;28279 B14400.326;32182 B14400.287;38252 B14400.309;43857 B14400.288;32209 B14400.320;38\
    170 B14400.289;38492 B14400.310;43917 B14400.290;38245 B14400.327;38470 B14400.295;44813 B1440\
    0.313;44848 B14400.296;43848 B14400.322;43890 B14400.297;44861 B14400.314;44883 B14400.298"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-490447) 16777216, degreeTerms% "12286 1;12\
    288 -1;22075 -1;25155 -1;28256 -1;32155 -1;23522 -1;32121 -1;32200 -1;38146 -1;32050 -1;34\
    778 -1;38233 -1;38446 -1;43730 -1;43749 -1;43834 -1;43863 -1;28279 -1;32182 -1;38252 -1;43\
    857 -1;32209 -1;38170 -1;38492 -1;43917 -1;38245 -1;38470 -1;44813 -1;44848 -1;43848 -1;43\
    890 -1;44861 -1;44883 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-293827) 8388608, degreeTerms% "12286 1;12287 -\
    1;22072 -1;23512 -1;32038 -1;43743 -1;25191 -1;32106 -1;34793 -1;43770 -1;28279 -2;32182 -2;38\
    252 -2;43857 -2;32209 -2;38170 -2;38492 -2;43917 -2;38245 -1;38470 -1;44813 -1;44848 -1;43848 \
    -1;43890 -1;44861 -1;44883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12287 B14400.266;22072 B14400.328;23512 B14400.283;32038 B14400.307;43743 B14400.284;25191 B14\
    400.319;32106 B14400.285;34793 B14400.308;43770 B14400.286;28279 B14400.326;32182 B14400.287;3\
    8252 B14400.309;43857 B14400.288;32209 B14400.320;38170 B14400.289;38492 B14400.310;43917 B144\
    00.290;28279 B14400.329;32182 B14400.291;38252 B14400.311;43857 B14400.292;32209 B14400.321;38\
    170 B14400.293;38492 B14400.312;43917 B14400.294;38245 B14400.327;38470 B14400.295;44813 B1440\
    0.313;44848 B14400.296;43848 B14400.322;43890 B14400.297;44861 B14400.314;44883 B14400.298"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-270477) 8388608, degreeTerms% "12292 1;12297 -\
    1;21686 -1;23502 -1;25139 -1;32083 -1;25156 -2;32156 -2;32096 -2;38147 -2;34780 -1;38448 -1;43\
    750 -1;43865 -1;23508 -1;43738 -1;32093 -1;43760 -1;32167 -2;43846 -2;38159 -2;43888 -2;38464 \
    -1;44849 -1;43883 -1;44884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12297 B14400.266;21686 B14400.267;23502 B14400.268;25139 B14400.269;32083 B14400.270;25156 B14\
    400.271;32156 B14400.272;32096 B14400.273;38147 B14400.274;25156 B14400.275;32156 B14400.276;3\
    2096 B14400.277;38147 B14400.278;34780 B14400.279;38448 B14400.280;43750 B14400.281;43865 B144\
    00.282;23508 B14400.283;43738 B14400.284;32093 B14400.285;43760 B14400.286;32167 B14400.287;43\
    846 B14400.330;38159 B14400.289;43888 B14400.290;32167 B14400.291;43846 B14400.331;38159 B1440\
    0.293;43888 B14400.294;38464 B14400.295;44849 B14400.296;43883 B14400.297;44884 B14400.298"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (530921) 67108864, degreeTerms% "12292 1;12296 -\
    1;22053 -1;23502 -1;25166 -1;32083 -1;28262 -2;32156 -2;32170 -2;38147 -2;38234 -1;38448 -1;43\
    835 -1;43865 -1;32043 -1;43738 -1;34787 -1;43760 -1;38244 -2;43846 -2;38469 -2;43888 -2;44814 \
    -1;44849 -1;44856 -1;44884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12296 B14400.266;22053 B14400.299;23502 B14400.268;25166 B14400.300;32083 B14400.270;28262 B14\
    400.301;32156 B14400.272;32170 B14400.302;38147 B14400.274;28262 B14400.303;32156 B14400.276;3\
    2170 B14400.304;38147 B14400.278;38234 B14400.305;38448 B14400.280;43835 B14400.306;43865 B144\
    00.282;32043 B14400.307;43738 B14400.284;34787 B14400.308;43760 B14400.286;38244 B14400.332;43\
    846 B14400.330;38469 B14400.310;43888 B14400.290;38244 B14400.333;43846 B14400.331;38469 B1440\
    0.312;43888 B14400.294;44814 B14400.313;44849 B14400.296;44856 B14400.314;44884 B14400.298"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14544


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3191251) 67108864, degreeTerms% "12292 1;12295 \
    -1;21695 -1;25139 -1;25166 -1;32083 -1;23510 -2;32096 -2;32170 -2;38147 -2;43731 -1;43750 -1;4\
    3835 -1;43865 -1;25170 -1;32093 -1;34787 -1;43760 -1;32173 -2;38159 -2;38469 -2;43888 -2;4384\
    1 -1;43883 -1;44856 -1;44884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12295 B14400.266;21695 B14400.315;25139 B14400.269;25166 B14400.300;32083 B14400.270;23510 B14\
    400.316;32096 B14400.273;32170 B14400.302;38147 B14400.274;23510 B14400.317;32096 B14400.277;3\
    2170 B14400.304;38147 B14400.278;43731 B14400.318;43750 B14400.281;43835 B14400.306;43865 B144\
    00.282;25170 B14400.319;32093 B14400.285;34787 B14400.308;43760 B14400.286;32173 B14400.320;38\
    159 B14400.289;38469 B14400.310;43888 B14400.290;32173 B14400.321;38159 B14400.293;38469 B1440\
    0.312;43888 B14400.294;43841 B14400.322;43883 B14400.297;44856 B14400.314;44884 B14400.298"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1454561) 67108864, degreeTerms% "12292 1;12\
    294 -1;22070 -1;25156 -1;28262 -1;32156 -1;23510 -1;32096 -1;32170 -1;38147 -1;32052 -1;34\
    780 -1;38234 -1;38448 -1;43731 -1;43750 -1;43835 -1;43865 -1;28278 -1;32167 -1;38244 -1;43\
    846 -1;32173 -1;38159 -1;38469 -1;43888 -1;38239 -1;38464 -1;44814 -1;44849 -1;43841 -1;43\
    883 -1;44856 -1;44884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12294 B14400.323;22070 B14400.324;25156 B14400.271;28262 B14400.301;32156 B14400.272;23510 B14\
    400.316;32096 B14400.273;32170 B14400.302;38147 B14400.274;32052 B14400.325;34780 B14400.279;3\
    8234 B14400.305;38448 B14400.280;43731 B14400.318;43750 B14400.281;43835 B14400.306;43865 B144\
    00.282;28278 B14400.326;32167 B14400.287;38244 B14400.332;43846 B14400.330;32173 B14400.320;38\
    159 B14400.289;38469 B14400.310;43888 B14400.290;38239 B14400.327;38464 B14400.295;44814 B1440\
    0.313;44849 B14400.296;43841 B14400.322;43883 B14400.297;44856 B14400.314;44884 B14400.298"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1454561) 67108864, degreeTerms% "12292 1;12\
    294 -1;22070 -1;25156 -1;28262 -1;32156 -1;23510 -1;32096 -1;32170 -1;38147 -1;32052 -1;34\
    780 -1;38234 -1;38448 -1;43731 -1;43750 -1;43835 -1;43865 -1;28278 -1;32167 -1;38244 -1;43\
    846 -1;32173 -1;38159 -1;38469 -1;43888 -1;38239 -1;38464 -1;44814 -1;44849 -1;43841 -1;43\
    883 -1;44856 -1;44884 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2198903) 67108864, degreeTerms% "12292 1;12293 \
    -1;22069 -1;23508 -1;32043 -1;43738 -1;25170 -1;32093 -1;34787 -1;43760 -1;28278 -2;32167 -2;3\
    8244 -2;43846 -2;32173 -2;38159 -2;38469 -2;43888 -2;38239 -1;38464 -1;44814 -1;44849 -1;4384\
    1 -1;43883 -1;44856 -1;44884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12293 B14400.266;22069 B14400.328;23508 B14400.283;32043 B14400.307;43738 B14400.284;25170 B14\
    400.319;32093 B14400.285;34787 B14400.308;43760 B14400.286;28278 B14400.326;32167 B14400.287;3\
    8244 B14400.332;43846 B14400.330;32173 B14400.320;38159 B14400.289;38469 B14400.310;43888 B144\
    00.290;28278 B14400.329;32167 B14400.291;38244 B14400.333;43846 B14400.331;32173 B14400.321;38\
    159 B14400.293;38469 B14400.312;43888 B14400.294;38239 B14400.327;38464 B14400.295;44814 B1440\
    0.313;44849 B14400.296;43841 B14400.322;43883 B14400.297;44856 B14400.314;44884 B14400.298"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-490171) 8388608, degreeTerms% "12298 1;1230\
    2 -1;21687 -1;23503 -2;25143 -1;32085 -2;25157 -2;32158 -4;32122 -2;38149 -4;34779 -1;3844\
    9 -2;43751 -1;43866 -2;43744 -1;43771 -1;43858 -2;43918 -2;44850 -1;44885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12302 B14400.266;21687 B14400.267;23503 B14400.268;25143 B14400.269;32085 B14400.270;25157 B14\
    400.271;32158 B14400.272;32122 B14400.273;38149 B14400.274;25157 B14400.275;32158 B14400.276;3\
    2122 B14400.277;38149 B14400.278;34779 B14400.279;38449 B14400.280;43751 B14400.281;43866 B144\
    00.282;23503 B14400.283;43744 B14400.284;32085 B14400.285;43771 B14400.286;32158 B14400.287;43\
    858 B14400.288;38149 B14400.289;43918 B14400.290;32158 B14400.291;43858 B14400.292;38149 B1440\
    0.293;43918 B14400.294;38449 B14400.295;44850 B14400.296;43866 B14400.297;44885 B14400.298"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (56807) 67108864, degreeTerms% "12298 1;1229\
    9 -1;22054 -1;23503 -1;25181 -1;32085 -1;28263 -2;32158 -2;32203 -2;38149 -2;38235 -1;3844\
    9 -1;43836 -1;43866 -1;32040 -1;43744 -1;34795 -1;43771 -1;38254 -2;43858 -2;38493 -2;4391\
    8 -2;44815 -1;44850 -1;44862 -1;44885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12299 B14400.334;22054 B14400.299;23503 B14400.268;25181 B14400.300;32085 B14400.270;28263 B14\
    400.301;32158 B14400.272;32203 B14400.302;38149 B14400.274;28263 B14400.303;32158 B14400.276;3\
    2203 B14400.304;38149 B14400.278;38235 B14400.305;38449 B14400.280;43836 B14400.306;43866 B144\
    00.282;32040 B14400.307;43744 B14400.284;34795 B14400.308;43771 B14400.286;38254 B14400.309;43\
    858 B14400.288;38493 B14400.310;43918 B14400.290;38254 B14400.311;43858 B14400.292;38493 B1440\
    0.312;43918 B14400.294;44815 B14400.313;44850 B14400.296;44862 B14400.314;44885 B14400.298"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3620125) 67108864, degreeTerms% "12298 1;12301 \
    -1;21705 -1;25143 -1;25181 -2;32085 -2;23523 -2;32122 -2;32203 -4;38149 -4;43732 -1;43751 -1;4\
    3836 -2;43866 -2;34795 -1;43771 -1;38493 -2;43918 -2;44862 -1;44885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12301 B14400.266;21705 B14400.315;25143 B14400.269;25181 B14400.300;32085 B14400.270;23523 B14\
    400.316;32122 B14400.273;32203 B14400.302;38149 B14400.274;23523 B14400.317;32122 B14400.277;3\
    2203 B14400.304;38149 B14400.278;43732 B14400.318;43751 B14400.281;43836 B14400.306;43866 B144\
    00.282;25181 B14400.319;32085 B14400.285;34795 B14400.308;43771 B14400.286;32203 B14400.320;38\
    149 B14400.289;38493 B14400.310;43918 B14400.290;32203 B14400.321;38149 B14400.293;38493 B1440\
    0.312;43918 B14400.294;43836 B14400.322;43866 B14400.297;44862 B14400.314;44885 B14400.298"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (31301) 16777216, degreeTerms% "12298 1;1230\
    0 -1;22076 -1;25157 -1;28263 -2;32158 -2;23523 -1;32122 -1;32203 -2;38149 -2;32051 -1;3477\
    9 -1;38235 -2;38449 -2;43732 -1;43751 -1;43836 -2;43866 -2;38254 -1;43858 -1;38493 -1;4391\
    8 -1;44815 -1;44850 -1;44862 -1;44885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12300 B14400.323;22076 B14400.324;25157 B14400.271;28263 B14400.301;32158 B14400.272;23523 B14\
    400.316;32122 B14400.273;32203 B14400.302;38149 B14400.274;32051 B14400.325;34779 B14400.279;3\
    8235 B14400.305;38449 B14400.280;43732 B14400.318;43751 B14400.281;43836 B14400.306;43866 B144\
    00.282;28263 B14400.326;32158 B14400.287;38254 B14400.309;43858 B14400.288;32203 B14400.320;38\
    149 B14400.289;38493 B14400.310;43918 B14400.290;38235 B14400.327;38449 B14400.295;44815 B1440\
    0.313;44850 B14400.296;43836 B14400.322;43866 B14400.297;44862 B14400.314;44885 B14400.298"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (31301) 16777216, degreeTerms% "12298 1;1230\
    0 -1;22076 -1;25157 -1;28263 -2;32158 -2;23523 -1;32122 -1;32203 -2;38149 -2;32051 -1;3477\
    9 -1;38235 -2;38449 -2;43732 -1;43751 -1;43836 -2;43866 -2;38254 -1;43858 -1;38493 -1;4391\
    8 -1;44815 -1;44850 -1;44862 -1;44885 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (56807) 67108864, degreeTerms% "12298 1;1229\
    9 -1;22054 -1;23503 -1;32040 -1;43744 -1;25181 -1;32085 -1;34795 -1;43771 -1;28263 -2;3215\
    8 -2;38254 -2;43858 -2;32203 -2;38149 -2;38493 -2;43918 -2;38235 -1;38449 -1;44815 -1;4485\
    0 -1;43836 -1;43866 -1;44862 -1;44885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12299 B14400.334;22054 B14400.299;23503 B14400.268;25181 B14400.300;32085 B14400.270;28263 B14\
    400.301;32158 B14400.272;32203 B14400.302;38149 B14400.274;28263 B14400.303;32158 B14400.276;3\
    2203 B14400.304;38149 B14400.278;38235 B14400.305;38449 B14400.280;43836 B14400.306;43866 B144\
    00.282;32040 B14400.307;43744 B14400.284;34795 B14400.308;43771 B14400.286;38254 B14400.309;43\
    858 B14400.288;38493 B14400.310;43918 B14400.290;38254 B14400.311;43858 B14400.292;38493 B1440\
    0.312;43918 B14400.294;44815 B14400.313;44850 B14400.296;44862 B14400.314;44885 B14400.298"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1186821) 67108864, degreeTerms% "12303 1;1\
    2308 -1;21689 -1;23504 -1;25147 -1;32087 -1;25162 -2;32160 -2;32124 -2;38151 -2;34783 -1;3\
    8451 -1;43752 -1;43868 -1;23514 -1;43745 -1;32108 -1;43774 -1;32184 -2;43861 -2;38172 -2;4\
    3919 -2;38472 -1;44851 -1;43892 -1;44886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12308 B14400.266;21689 B14400.267;23504 B14400.268;25147 B14400.269;32087 B14400.270;25162 B14\
    400.271;32160 B14400.272;32124 B14400.273;38151 B14400.274;25162 B14400.275;32160 B14400.276;3\
    2124 B14400.277;38151 B14400.278;34783 B14400.279;38451 B14400.280;43752 B14400.281;43868 B144\
    00.282;23514 B14400.283;43745 B14400.284;32108 B14400.285;43774 B14400.286;32184 B14400.287;43\
    861 B14400.288;38172 B14400.289;43919 B14400.290;32184 B14400.291;43861 B14400.292;38172 B1440\
    0.293;43919 B14400.294;38472 B14400.295;44851 B14400.296;43892 B14400.297;44886 B14400.298"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (469423) 33554432, degreeTerms% "12303 1;12307 -\
    1;22051 -1;23504 -1;25178 -1;32087 -1;28257 -2;32160 -2;32201 -2;38151 -2;38235 -1;38451 -1;43\
    836 -1;43868 -1;32033 -1;43745 -1;34791 -1;43774 -1;38251 -2;43861 -2;38487 -2;43919 -2;44816 \
    -1;44851 -1;44863 -1;44886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12307 B14400.266;22051 B14400.299;23504 B14400.268;25178 B14400.300;32087 B14400.270;28257 B14\
    400.301;32160 B14400.272;32201 B14400.302;38151 B14400.274;28257 B14400.303;32160 B14400.276;3\
    2201 B14400.304;38151 B14400.278;38235 B14400.335;38451 B14400.280;43836 B14400.336;43868 B144\
    00.282;32033 B14400.307;43745 B14400.284;34791 B14400.308;43774 B14400.286;38251 B14400.309;43\
    861 B14400.288;38487 B14400.310;43919 B14400.290;38251 B14400.311;43861 B14400.292;38487 B1440\
    0.312;43919 B14400.294;44816 B14400.313;44851 B14400.296;44863 B14400.314;44886 B14400.298"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-674433) 67108864, degreeTerms% "12303 1;12306 \
    -1;21706 -1;25147 -1;25178 -1;32087 -1;23524 -2;32124 -2;32201 -2;38151 -2;43733 -1;43752 -1;4\
    3836 -1;43868 -1;25185 -1;32108 -1;34791 -1;43774 -1;32206 -2;38172 -2;38487 -2;43919 -2;4384\
    9 -1;43892 -1;44863 -1;44886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12306 B14400.266;21706 B14400.315;25147 B14400.269;25178 B14400.300;32087 B14400.270;23524 B14\
    400.316;32124 B14400.273;32201 B14400.302;38151 B14400.274;23524 B14400.317;32124 B14400.277;3\
    2201 B14400.304;38151 B14400.278;43733 B14400.318;43752 B14400.281;43836 B14400.336;43868 B144\
    00.282;25185 B14400.319;32108 B14400.285;34791 B14400.308;43774 B14400.286;32206 B14400.320;38\
    172 B14400.289;38487 B14400.310;43919 B14400.290;32206 B14400.321;38172 B14400.293;38487 B1440\
    0.312;43919 B14400.294;43849 B14400.322;43892 B14400.297;44863 B14400.314;44886 B14400.298"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (248095) 67108864, degreeTerms% "12303 1;12305 -\
    1;22077 -1;25162 -1;28257 -1;32160 -1;23524 -1;32124 -1;32201 -1;38151 -1;32053 -1;34783 -1;38\
    235 -1;38451 -1;43733 -1;43752 -1;43836 -1;43868 -1;28270 -1;32184 -1;38251 -1;43861 -1;32206 \
    -1;38172 -1;38487 -1;43919 -1;38246 -1;38472 -1;44816 -1;44851 -1;43849 -1;43892 -1;44863 -1;4\
    4886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12305 B14400.323;22077 B14400.324;25162 B14400.271;28257 B14400.301;32160 B14400.272;23524 B14\
    400.316;32124 B14400.273;32201 B14400.302;38151 B14400.274;32053 B14400.325;34783 B14400.279;3\
    8235 B14400.335;38451 B14400.280;43733 B14400.318;43752 B14400.281;43836 B14400.336;43868 B144\
    00.282;28270 B14400.326;32184 B14400.287;38251 B14400.309;43861 B14400.288;32206 B14400.320;38\
    172 B14400.289;38487 B14400.310;43919 B14400.290;38246 B14400.327;38472 B14400.295;44816 B1440\
    0.313;44851 B14400.296;43849 B14400.322;43892 B14400.297;44863 B14400.314;44886 B14400.298"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (248095) 67108864, degreeTerms% "12303 1;12305 -\
    1;22077 -1;25162 -1;28257 -1;32160 -1;23524 -1;32124 -1;32201 -1;38151 -1;32053 -1;34783 -1;38\
    235 -1;38451 -1;43733 -1;43752 -1;43836 -1;43868 -1;28270 -1;32184 -1;38251 -1;43861 -1;32206 \
    -1;38172 -1;38487 -1;43919 -1;38246 -1;38472 -1;44816 -1;44851 -1;43849 -1;43892 -1;44863 -1;4\
    4886 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-74939) 8388608, degreeTerms% "12303 1;1230\
    4 -1;22060 -1;23514 -1;32033 -1;43745 -1;25185 -1;32108 -1;34791 -1;43774 -1;28270 -2;3218\
    4 -2;38251 -2;43861 -2;32206 -2;38172 -2;38487 -2;43919 -2;38246 -1;38472 -1;44816 -1;4485\
    1 -1;43849 -1;43892 -1;44863 -1;44886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12304 B14400.266;22060 B14400.328;23514 B14400.283;32033 B14400.307;43745 B14400.284;25185 B14\
    400.319;32108 B14400.285;34791 B14400.308;43774 B14400.286;28270 B14400.326;32184 B14400.287;3\
    8251 B14400.309;43861 B14400.288;32206 B14400.320;38172 B14400.289;38487 B14400.310;43919 B144\
    00.290;28270 B14400.329;32184 B14400.291;38251 B14400.311;43861 B14400.292;32206 B14400.321;38\
    172 B14400.293;38487 B14400.312;43919 B14400.294;38246 B14400.327;38472 B14400.295;44816 B1440\
    0.313;44851 B14400.296;43849 B14400.322;43892 B14400.297;44863 B14400.314;44886 B14400.298"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14560


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2212915) 67108864, degreeTerms% "12309 1;12312 \
    -1;21690 -1;23505 -1;25145 -1;32088 -2;25159 -1;32161 -1;38152 -1;25163 -1;32164 -1;32109 -2;3\
    8154 -2;34782 -1;38454 -1;43754 -2;43871 -2;23516 -1;43734 -1;32185 -1;43838 -1;32188 -1;4385\
    2 -1;38173 -1;43895 -2;38475 -1;44852 -1;44887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12312 B14400.337;21690 B14400.267;23505 B14400.268;25145 B14400.269;32088 B14400.270;25159 B14\
    400.271;32161 B14400.272;32088 B14400.273;38152 B14400.274;25163 B14400.275;32164 B14400.276;3\
    2109 B14400.277;38154 B14400.278;34782 B14400.279;38454 B14400.280;43754 B14400.281;43871 B144\
    00.282;23516 B14400.283;43734 B14400.284;32109 B14400.285;43754 B14400.286;32185 B14400.287;43\
    838 B14400.288;38154 B14400.338;43871 B14400.290;32188 B14400.291;43852 B14400.331;38173 B1440\
    0.339;43895 B14400.294;38475 B14400.295;44852 B14400.296;43895 B14400.297;44887 B14400.298"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-653515) 67108864, degreeTerms% "12309 1;12311 -\
    1;22055 -1;23505 -1;25159 -1;32088 -1;28259 -1;32161 -2;38152 -1;28264 -1;32164 -1;32185 -1;38\
    154 -1;38237 -2;38454 -2;43838 -2;43871 -2;32042 -1;43734 -1;34782 -1;43754 -1;38249 -1;43852 \
    -1;38475 -1;43895 -1;44817 -1;44852 -2;44887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12311 B14400.337;22055 B14400.299;23505 B14400.268;25159 B14400.300;32088 B14400.270;28259 B14\
    400.301;32161 B14400.272;32161 B14400.302;38152 B14400.274;28264 B14400.303;32164 B14400.276;3\
    2185 B14400.304;38154 B14400.278;38237 B14400.335;38454 B14400.280;43838 B14400.336;43871 B144\
    00.282;32042 B14400.307;43734 B14400.284;34782 B14400.308;43754 B14400.286;38237 B14400.309;43\
    838 B14400.288;38454 B14400.310;43871 B14400.290;38249 B14400.333;43852 B14400.331;38475 B1440\
    0.312;43895 B14400.294;44817 B14400.313;44852 B14400.296;44852 B14400.314;44887 B14400.298"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2212915) 67108864, degreeTerms% "12309 1;12312 \
    -1;21690 -1;25145 -1;25159 -1;32088 -2;23505 -1;32161 -1;38152 -1;23516 -1;32109 -2;32185 -1;3\
    8154 -2;43734 -1;43754 -2;43838 -1;43871 -2;25163 -1;34782 -1;32164 -1;38454 -1;32188 -1;3817\
    3 -1;38475 -1;43895 -2;43852 -1;44852 -1;44887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12312 B14400.337;21690 B14400.267;23505 B14400.268;25145 B14400.269;32088 B14400.270;25159 B14\
    400.271;32161 B14400.272;32088 B14400.273;38152 B14400.274;25163 B14400.275;32164 B14400.276;3\
    2109 B14400.277;38154 B14400.278;34782 B14400.279;38454 B14400.280;43754 B14400.281;43871 B144\
    00.282;23516 B14400.283;43734 B14400.284;32109 B14400.285;43754 B14400.286;32185 B14400.287;43\
    838 B14400.288;38154 B14400.338;43871 B14400.290;32188 B14400.291;43852 B14400.331;38173 B1440\
    0.339;43895 B14400.294;38475 B14400.295;44852 B14400.296;43895 B14400.297;44887 B14400.298"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-653515) 67108864, degreeTerms% "12309 1;12311 -\
    1;22055 -1;25159 -1;28259 -1;32161 -2;23505 -1;32088 -1;38152 -1;32042 -1;34782 -1;38237 -2;38\
    454 -2;43734 -1;43754 -1;43838 -2;43871 -2;28264 -1;32185 -1;32164 -1;38154 -1;38249 -1;38475 \
    -1;44817 -1;44852 -2;43852 -1;43895 -1;44887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12311 B14400.337;22055 B14400.299;23505 B14400.268;25159 B14400.300;32088 B14400.270;28259 B14\
    400.301;32161 B14400.272;32161 B14400.302;38152 B14400.274;28264 B14400.303;32164 B14400.276;3\
    2185 B14400.304;38154 B14400.278;38237 B14400.335;38454 B14400.280;43838 B14400.336;43871 B144\
    00.282;32042 B14400.307;43734 B14400.284;34782 B14400.308;43754 B14400.286;38237 B14400.309;43\
    838 B14400.288;38454 B14400.310;43871 B14400.290;38249 B14400.333;43852 B14400.331;38475 B1440\
    0.312;43895 B14400.294;44817 B14400.313;44852 B14400.296;44852 B14400.314;44887 B14400.298"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5849) 524288, degreeTerms% "12309 1;12310 -1;22\
    073 -1;25163 -1;28264 -1;32164 -1;23516 -1;32109 -1;32185 -1;38154 -1;32042 -1;34782 -1;38237 \
    -1;38454 -1;43734 -1;43754 -1;43838 -1;43871 -1;28280 -1;32188 -2;38249 -2;43852 -2;38173 -1;3\
    8475 -2;43895 -2;44817 -1;44852 -2;44887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12310 B14400.337;22073 B14400.340;25163 B14400.275;28264 B14400.303;32164 B14400.276;23516 B14\
    400.317;32109 B14400.277;32185 B14400.304;38154 B14400.278;32042 B14400.325;34782 B14400.279;3\
    8237 B14400.335;38454 B14400.280;43734 B14400.318;43754 B14400.281;43838 B14400.336;43871 B144\
    00.282;28280 B14400.341;32188 B14400.291;38249 B14400.333;43852 B14400.331;32188 B14400.321;38\
    173 B14400.339;38475 B14400.312;43895 B14400.294;38249 B14400.327;38475 B14400.295;44817 B1440\
    0.313;44852 B14400.296;43852 B14400.322;43895 B14400.297;44852 B14400.314;44887 B14400.298"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5849) 524288, degreeTerms% "12309 1;12310 -1;22\
    073 -1;23516 -1;32042 -1;43734 -1;25163 -1;32109 -1;34782 -1;43754 -1;28264 -1;32185 -1;38237 \
    -1;43838 -1;32164 -1;38154 -1;38454 -1;43871 -1;28280 -1;32188 -2;38249 -2;43852 -2;38173 -1;3\
    8475 -2;43895 -2;44817 -1;44852 -2;44887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12310 B14400.337;22073 B14400.340;25163 B14400.275;28264 B14400.303;32164 B14400.276;23516 B14\
    400.317;32109 B14400.277;32185 B14400.304;38154 B14400.278;32042 B14400.325;34782 B14400.279;3\
    8237 B14400.335;38454 B14400.280;43734 B14400.318;43754 B14400.281;43838 B14400.336;43871 B144\
    00.282;28280 B14400.341;32188 B14400.291;38249 B14400.333;43852 B14400.331;32188 B14400.321;38\
    173 B14400.339;38475 B14400.312;43895 B14400.294;38249 B14400.327;38475 B14400.295;44817 B1440\
    0.313;44852 B14400.296;43852 B14400.322;43895 B14400.297;44852 B14400.314;44887 B14400.298"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-213681) 16777216, degreeTerms% "12313 1;12318 -\
    1;21691 -1;23506 -1;25148 -1;32090 -1;25160 -2;32162 -2;32118 -2;38156 -2;34781 -1;38452 -1;43\
    755 -1;43872 -1;23517 -1;43741 -1;32111 -1;43765 -1;32186 -2;43851 -2;38175 -2;43906 -2;38473 \
    -1;44853 -1;43896 -1;44888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12318 B14400.266;21691 B14400.267;23506 B14400.268;25148 B14400.269;32090 B14400.270;25160 B14\
    400.271;32162 B14400.272;32118 B14400.273;38156 B14400.274;25160 B14400.275;32162 B14400.276;3\
    2118 B14400.277;38156 B14400.278;34781 B14400.279;38452 B14400.280;43755 B14400.281;43872 B144\
    00.282;23517 B14400.283;43741 B14400.284;32111 B14400.285;43765 B14400.286;32186 B14400.287;43\
    851 B14400.288;38175 B14400.289;43906 B14400.290;32186 B14400.291;43851 B14400.292;38175 B1440\
    0.293;43906 B14400.294;38473 B14400.295;44853 B14400.296;43896 B14400.297;44888 B14400.298"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (115569) 67108864, degreeTerms% "12313 1;1231\
    7 -1;22056 -1;23506 -1;25180 -1;32090 -1;28260 -2;32162 -2;32196 -2;38156 -2;38236 -1;3845\
    2 -1;43839 -1;43872 -1;32044 -1;43741 -1;34797 -1;43765 -1;38248 -2;43851 -2;38484 -2;4390\
    6 -2;44818 -1;44853 -1;44859 -1;44888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12317 B14400.266;22056 B14400.299;23506 B14400.268;25180 B14400.300;32090 B14400.270;28260 B14\
    400.301;32162 B14400.272;32196 B14400.302;38156 B14400.274;28260 B14400.303;32162 B14400.276;3\
    2196 B14400.304;38156 B14400.278;38236 B14400.305;38452 B14400.280;43839 B14400.306;43872 B144\
    00.282;32044 B14400.307;43741 B14400.284;34797 B14400.308;43765 B14400.286;38248 B14400.309;43\
    851 B14400.288;38484 B14400.310;43906 B14400.290;38248 B14400.311;43851 B14400.292;38484 B1440\
    0.312;43906 B14400.294;44818 B14400.313;44853 B14400.296;44859 B14400.314;44888 B14400.298"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (168857) 67108864, degreeTerms% "12313 1;1231\
    6 -1;21702 -1;25148 -1;25180 -1;32090 -1;23520 -2;32118 -2;32196 -2;38156 -2;43735 -1;4375\
    5 -1;43839 -1;43872 -1;25190 -1;32111 -1;34797 -1;43765 -1;32199 -2;38175 -2;38484 -2;4390\
    6 -2;43853 -1;43896 -1;44859 -1;44888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12316 B14400.266;21702 B14400.315;25148 B14400.269;25180 B14400.300;32090 B14400.270;23520 B14\
    400.316;32118 B14400.273;32196 B14400.302;38156 B14400.274;23520 B14400.317;32118 B14400.277;3\
    2196 B14400.304;38156 B14400.278;43735 B14400.318;43755 B14400.281;43839 B14400.306;43872 B144\
    00.282;25190 B14400.319;32111 B14400.285;34797 B14400.308;43765 B14400.286;32199 B14400.320;38\
    175 B14400.289;38484 B14400.310;43906 B14400.290;32199 B14400.321;38175 B14400.293;38484 B1440\
    0.312;43906 B14400.294;43853 B14400.322;43896 B14400.297;44859 B14400.314;44888 B14400.298"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-23591) 2097152, degreeTerms% "12313 1;1231\
    5 -1;22061 -1;25160 -1;28260 -1;32162 -1;23520 -1;32118 -1;32196 -1;38156 -1;32035 -1;3478\
    1 -1;38236 -1;38452 -1;43735 -1;43755 -1;43839 -1;43872 -1;28271 -1;32186 -1;38248 -1;4385\
    1 -1;32199 -1;38175 -1;38484 -1;43906 -1;38247 -1;38473 -1;44818 -1;44853 -1;43853 -1;4389\
    6 -1;44859 -1;44888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12315 B14400.323;22061 B14400.324;25160 B14400.271;28260 B14400.301;32162 B14400.272;23520 B14\
    400.316;32118 B14400.273;32196 B14400.302;38156 B14400.274;32035 B14400.325;34781 B14400.279;3\
    8236 B14400.305;38452 B14400.280;43735 B14400.318;43755 B14400.281;43839 B14400.306;43872 B144\
    00.282;28271 B14400.342;32186 B14400.287;38248 B14400.309;43851 B14400.288;32199 B14400.320;38\
    175 B14400.289;38484 B14400.310;43906 B14400.290;38247 B14400.327;38473 B14400.295;44818 B1440\
    0.313;44853 B14400.296;43853 B14400.322;43896 B14400.297;44859 B14400.314;44888 B14400.298"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-23591) 2097152, degreeTerms% "12313 1;1231\
    5 -1;22061 -1;25160 -1;28260 -1;32162 -1;23520 -1;32118 -1;32196 -1;38156 -1;32035 -1;3478\
    1 -1;38236 -1;38452 -1;43735 -1;43755 -1;43839 -1;43872 -1;28271 -1;32186 -1;38248 -1;4385\
    1 -1;32199 -1;38175 -1;38484 -1;43906 -1;38247 -1;38473 -1;44818 -1;44853 -1;43853 -1;4389\
    6 -1;44859 -1;44888 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (161733) 16777216, degreeTerms% "12313 1;12314 -\
    1;22074 -1;23517 -1;32044 -1;43741 -1;25190 -1;32111 -1;34797 -1;43765 -1;28271 -2;32186 -2;38\
    248 -2;43851 -2;32199 -2;38175 -2;38484 -2;43906 -2;38247 -1;38473 -1;44818 -1;44853 -1;43853 \
    -1;43896 -1;44859 -1;44888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12314 B14400.266;22074 B14400.328;23517 B14400.283;32044 B14400.307;43741 B14400.284;25190 B14\
    400.319;32111 B14400.285;34797 B14400.308;43765 B14400.286;28271 B14400.342;32186 B14400.287;3\
    8248 B14400.309;43851 B14400.288;32199 B14400.320;38175 B14400.289;38484 B14400.310;43906 B144\
    00.290;28271 B14400.341;32186 B14400.291;38248 B14400.311;43851 B14400.292;32199 B14400.321;38\
    175 B14400.293;38484 B14400.312;43906 B14400.294;38247 B14400.327;38473 B14400.295;44818 B1440\
    0.313;44853 B14400.296;43853 B14400.322;43896 B14400.297;44859 B14400.314;44888 B14400.298"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-55215) 2097152, degreeTerms% "12319 1;1232\
    1 -1;21692 -1;23507 -2;25138 -1;32091 -4;25164 -2;32165 -4;38157 -4;34784 -1;38463 -2;4375\
    6 -2;43882 -4;43736 -1;43840 -2;44854 -1;44889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12321 B14400.337;21692 B14400.267;23507 B14400.268;25138 B14400.269;32091 B14400.270;25164 B14\
    400.271;32165 B14400.272;32091 B14400.273;38157 B14400.274;25164 B14400.275;32165 B14400.276;3\
    2091 B14400.277;38157 B14400.278;34784 B14400.279;38463 B14400.280;43756 B14400.281;43882 B144\
    00.282;23507 B14400.283;43736 B14400.284;32091 B14400.285;43756 B14400.286;32165 B14400.287;43\
    840 B14400.330;38157 B14400.338;43882 B14400.290;32165 B14400.291;43840 B14400.331;38157 B1440\
    0.339;43882 B14400.294;38463 B14400.295;44854 B14400.296;43882 B14400.297;44889 B14400.298"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1365003) 67108864, degreeTerms% "12319 1;1\
    2320 -1;22068 -1;23507 -1;25164 -1;32091 -1;28277 -2;32165 -4;38157 -2;38238 -3;38463 -3;4\
    3840 -3;43882 -3;32054 -1;43736 -1;34784 -1;43756 -1;44819 -1;44854 -2;44889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12320 B14400.334;22068 B14400.299;23507 B14400.268;25164 B14400.300;32091 B14400.270;28277 B14\
    400.301;32165 B14400.272;32165 B14400.302;38157 B14400.274;28277 B14400.303;32165 B14400.276;3\
    2165 B14400.304;38157 B14400.278;38238 B14400.305;38463 B14400.280;43840 B14400.306;43882 B144\
    00.282;32054 B14400.307;43736 B14400.284;34784 B14400.308;43756 B14400.286;38238 B14400.332;43\
    840 B14400.330;38463 B14400.310;43882 B14400.290;38238 B14400.333;43840 B14400.331;38463 B1440\
    0.312;43882 B14400.294;44819 B14400.313;44854 B14400.296;44854 B14400.314;44889 B14400.298"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-55215) 2097152, degreeTerms% "12319 1;1232\
    1 -1;21692 -1;25138 -1;25164 -2;32091 -4;23507 -2;32165 -4;38157 -4;43736 -1;43756 -2;4384\
    0 -2;43882 -4;34784 -1;38463 -2;44854 -1;44889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12321 B14400.337;21692 B14400.267;23507 B14400.268;25138 B14400.269;32091 B14400.270;25164 B14\
    400.271;32165 B14400.272;32091 B14400.273;38157 B14400.274;25164 B14400.275;32165 B14400.276;3\
    2091 B14400.277;38157 B14400.278;34784 B14400.279;38463 B14400.280;43756 B14400.281;43882 B144\
    00.282;23507 B14400.283;43736 B14400.284;32091 B14400.285;43756 B14400.286;32165 B14400.287;43\
    840 B14400.330;38157 B14400.338;43882 B14400.290;32165 B14400.291;43840 B14400.331;38157 B1440\
    0.339;43882 B14400.294;38463 B14400.295;44854 B14400.296;43882 B14400.297;44889 B14400.298"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1365003) 67108864, degreeTerms% "12319 1;1\
    2320 -1;22068 -1;25164 -1;28277 -2;32165 -4;23507 -1;32091 -1;38157 -2;32054 -1;34784 -1;3\
    8238 -3;38463 -3;43736 -1;43756 -1;43840 -3;43882 -3;44819 -1;44854 -2;44889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12320 B14400.334;22068 B14400.299;23507 B14400.268;25164 B14400.300;32091 B14400.270;28277 B14\
    400.301;32165 B14400.272;32165 B14400.302;38157 B14400.274;28277 B14400.303;32165 B14400.276;3\
    2165 B14400.304;38157 B14400.278;38238 B14400.305;38463 B14400.280;43840 B14400.306;43882 B144\
    00.282;32054 B14400.307;43736 B14400.284;34784 B14400.308;43756 B14400.286;38238 B14400.332;43\
    840 B14400.330;38463 B14400.310;43882 B14400.290;38238 B14400.333;43840 B14400.331;38463 B1440\
    0.312;43882 B14400.294;44819 B14400.313;44854 B14400.296;44854 B14400.314;44889 B14400.298"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14576


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1365003) 67108864, degreeTerms% "12319 1;12320 \
    -1;22068 -1;25164 -1;28277 -2;32165 -4;23507 -1;32091 -1;38157 -2;32054 -1;34784 -1;38238 -3;3\
    8463 -3;43736 -1;43756 -1;43840 -3;43882 -3;44819 -1;44854 -2;44889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12320 B14400.334;22068 B14400.299;23507 B14400.268;25164 B14400.300;32091 B14400.270;28277 B14\
    400.301;32165 B14400.272;32165 B14400.302;38157 B14400.274;28277 B14400.303;32165 B14400.276;3\
    2165 B14400.304;38157 B14400.278;38238 B14400.305;38463 B14400.280;43840 B14400.306;43882 B144\
    00.282;32054 B14400.307;43736 B14400.284;34784 B14400.308;43756 B14400.286;38238 B14400.332;43\
    840 B14400.330;38463 B14400.310;43882 B14400.290;38238 B14400.333;43840 B14400.331;38463 B1440\
    0.312;43882 B14400.294;44819 B14400.313;44854 B14400.296;44854 B14400.314;44889 B14400.298"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1365003) 67108864, degreeTerms% "12319 1;12320 \
    -1;22068 -1;23507 -1;32054 -1;43736 -1;25164 -1;32091 -1;34784 -1;43756 -1;28277 -2;32165 -4;3\
    8238 -3;43840 -3;38157 -2;38463 -3;43882 -3;44819 -1;44854 -2;44889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12320 B14400.334;22068 B14400.299;23507 B14400.268;25164 B14400.300;32091 B14400.270;28277 B14\
    400.301;32165 B14400.272;32165 B14400.302;38157 B14400.274;28277 B14400.303;32165 B14400.276;3\
    2165 B14400.304;38157 B14400.278;38238 B14400.305;38463 B14400.280;43840 B14400.306;43882 B144\
    00.282;32054 B14400.307;43736 B14400.284;34784 B14400.308;43756 B14400.286;38238 B14400.332;43\
    840 B14400.330;38463 B14400.310;43882 B14400.290;38238 B14400.333;43840 B14400.331;38463 B1440\
    0.312;43882 B14400.294;44819 B14400.313;44854 B14400.296;44854 B14400.314;44889 B14400.298"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-250143) 33554432, degreeTerms% "12322 1;12326 -\
    1;21694 -1;23509 -2;25141 -1;32095 -2;25169 -2;32169 -4;32098 -2;38161 -4;34789 -1;38466 -2;43\
    758 -1;43885 -2;43739 -1;43762 -1;43847 -2;43889 -2;44855 -1;44890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12326 B14400.266;21694 B14400.267;23509 B14400.268;25141 B14400.269;32095 B14400.270;25169 B14\
    400.271;32169 B14400.272;32098 B14400.273;38161 B14400.274;25169 B14400.275;32169 B14400.276;3\
    2098 B14400.277;38161 B14400.278;34789 B14400.279;38466 B14400.280;43758 B14400.281;43885 B144\
    00.282;23509 B14400.283;43739 B14400.284;32095 B14400.285;43762 B14400.286;32169 B14400.287;43\
    847 B14400.330;38161 B14400.289;43889 B14400.290;32169 B14400.291;43847 B14400.331;38161 B1440\
    0.293;43889 B14400.294;38466 B14400.295;44855 B14400.296;43885 B14400.297;44890 B14400.298"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (110289) 67108864, degreeTerms% "12322 1;1232\
    3 -1;22059 -1;23509 -1;25167 -1;32095 -1;28269 -2;32169 -2;32171 -2;38161 -2;38241 -1;3846\
    6 -1;43843 -1;43885 -1;32036 -1;43739 -1;34786 -1;43762 -1;38242 -2;43847 -2;38467 -2;4388\
    9 -2;44820 -1;44855 -1;44857 -1;44890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12323 B14400.334;22059 B14400.299;23509 B14400.268;25167 B14400.300;32095 B14400.270;28269 B14\
    400.301;32169 B14400.272;32171 B14400.302;38161 B14400.274;28269 B14400.303;32169 B14400.276;3\
    2171 B14400.304;38161 B14400.278;38241 B14400.305;38466 B14400.280;43843 B14400.306;43885 B144\
    00.282;32036 B14400.307;43739 B14400.284;34786 B14400.308;43762 B14400.286;38242 B14400.332;43\
    847 B14400.330;38467 B14400.310;43889 B14400.290;38242 B14400.333;43847 B14400.331;38467 B1440\
    0.312;43889 B14400.294;44820 B14400.313;44855 B14400.296;44857 B14400.314;44890 B14400.298"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (602595) 67108864, degreeTerms% "12322 1;1232\
    5 -1;21696 -1;25141 -1;25167 -2;32095 -2;23511 -2;32098 -2;32171 -4;38161 -4;43737 -1;4375\
    8 -1;43843 -2;43885 -2;34786 -1;43762 -1;38467 -2;43889 -2;44857 -1;44890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12325 B14400.266;21696 B14400.315;25141 B14400.269;25167 B14400.300;32095 B14400.270;23511 B14\
    400.316;32098 B14400.273;32171 B14400.302;38161 B14400.274;23511 B14400.317;32098 B14400.277;3\
    2171 B14400.304;38161 B14400.278;43737 B14400.318;43758 B14400.281;43843 B14400.306;43885 B144\
    00.282;25167 B14400.319;32095 B14400.285;34786 B14400.308;43762 B14400.286;32171 B14400.320;38\
    161 B14400.289;38467 B14400.310;43889 B14400.290;32171 B14400.321;38161 B14400.293;38467 B1440\
    0.312;43889 B14400.294;43843 B14400.322;43885 B14400.297;44857 B14400.314;44890 B14400.298"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-78139) 8388608, degreeTerms% "12322 1;1232\
    4 -1;22071 -1;25169 -1;28269 -2;32169 -2;23511 -1;32098 -1;32171 -2;38161 -2;32055 -1;3478\
    9 -1;38241 -2;38466 -2;43737 -1;43758 -1;43843 -2;43885 -2;38242 -1;43847 -1;38467 -1;4388\
    9 -1;44820 -1;44855 -1;44857 -1;44890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12324 B14400.323;22071 B14400.324;25169 B14400.271;28269 B14400.301;32169 B14400.272;23511 B14\
    400.316;32098 B14400.273;32171 B14400.302;38161 B14400.274;32055 B14400.325;34789 B14400.279;3\
    8241 B14400.305;38466 B14400.280;43737 B14400.318;43758 B14400.281;43843 B14400.306;43885 B144\
    00.282;28269 B14400.326;32169 B14400.287;38242 B14400.332;43847 B14400.330;32171 B14400.320;38\
    161 B14400.289;38467 B14400.310;43889 B14400.290;38241 B14400.327;38466 B14400.295;44820 B1440\
    0.313;44855 B14400.296;43843 B14400.322;43885 B14400.297;44857 B14400.314;44890 B14400.298"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-78139) 8388608, degreeTerms% "12322 1;1232\
    4 -1;22071 -1;25169 -1;28269 -2;32169 -2;23511 -1;32098 -1;32171 -2;38161 -2;32055 -1;3478\
    9 -1;38241 -2;38466 -2;43737 -1;43758 -1;43843 -2;43885 -2;38242 -1;43847 -1;38467 -1;4388\
    9 -1;44820 -1;44855 -1;44857 -1;44890 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (110289) 67108864, degreeTerms% "12322 1;1232\
    3 -1;22059 -1;23509 -1;32036 -1;43739 -1;25167 -1;32095 -1;34786 -1;43762 -1;28269 -2;3216\
    9 -2;38242 -2;43847 -2;32171 -2;38161 -2;38467 -2;43889 -2;38241 -1;38466 -1;44820 -1;4485\
    5 -1;43843 -1;43885 -1;44857 -1;44890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12323 B14400.334;22059 B14400.299;23509 B14400.268;25167 B14400.300;32095 B14400.270;28269 B14\
    400.301;32169 B14400.272;32171 B14400.302;38161 B14400.274;28269 B14400.303;32169 B14400.276;3\
    2171 B14400.304;38161 B14400.278;38241 B14400.305;38466 B14400.280;43843 B14400.306;43885 B144\
    00.282;32036 B14400.307;43739 B14400.284;34786 B14400.308;43762 B14400.286;38242 B14400.332;43\
    847 B14400.330;38467 B14400.310;43889 B14400.290;38242 B14400.333;43847 B14400.331;38467 B1440\
    0.312;43889 B14400.294;44820 B14400.313;44855 B14400.296;44857 B14400.314;44890 B14400.298"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-493393) 33554432, degreeTerms% "12327 1;12331 -\
    1;21701 -1;23518 -2;25153 -1;32117 -2;25189 -2;32195 -4;32127 -2;38180 -4;34798 -1;38481 -2;43\
    763 -1;43903 -2;43747 -1;43775 -1;43862 -2;43920 -2;44858 -1;44891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12331 B14400.266;21701 B14400.267;23518 B14400.268;25153 B14400.269;32117 B14400.270;25189 B14\
    400.271;32195 B14400.272;32127 B14400.273;38180 B14400.274;25189 B14400.275;32195 B14400.276;3\
    2127 B14400.277;38180 B14400.278;34798 B14400.279;38481 B14400.280;43763 B14400.281;43903 B144\
    00.282;23518 B14400.283;43747 B14400.284;32117 B14400.285;43775 B14400.286;32195 B14400.287;43\
    862 B14400.330;38180 B14400.289;43920 B14400.290;32195 B14400.291;43862 B14400.331;38180 B1440\
    0.293;43920 B14400.294;38481 B14400.295;44858 B14400.296;43903 B14400.297;44891 B14400.298"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-559985) 67108864, degreeTerms% "12327 1;12328 -\
    1;22057 -1;23518 -1;25182 -1;32117 -1;28265 -2;32195 -2;32204 -2;38180 -2;38245 -1;38481 -1;43\
    848 -1;43903 -1;32032 -1;43747 -1;34790 -1;43775 -1;38250 -2;43862 -2;38485 -2;43920 -2;44821 \
    -1;44858 -1;44864 -1;44891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12328 B14400.334;22057 B14400.299;23518 B14400.268;25182 B14400.300;32117 B14400.270;28265 B14\
    400.301;32195 B14400.272;32204 B14400.302;38180 B14400.274;28265 B14400.303;32195 B14400.276;3\
    2204 B14400.304;38180 B14400.278;38245 B14400.335;38481 B14400.280;43848 B14400.336;43903 B144\
    00.282;32032 B14400.307;43747 B14400.284;34790 B14400.308;43775 B14400.286;38250 B14400.332;43\
    862 B14400.330;38485 B14400.310;43920 B14400.290;38250 B14400.333;43862 B14400.331;38485 B1440\
    0.312;43920 B14400.294;44821 B14400.313;44858 B14400.296;44864 B14400.314;44891 B14400.298"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-529301) 33554432, degreeTerms% "12327 1;12330 \
    -1;21707 -1;25153 -1;25182 -2;32117 -2;23525 -2;32127 -2;32204 -4;38180 -4;43740 -1;43763 -1;4\
    3848 -2;43903 -2;34790 -1;43775 -1;38485 -2;43920 -2;44864 -1;44891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12330 B14400.266;21707 B14400.315;25153 B14400.269;25182 B14400.300;32117 B14400.270;23525 B14\
    400.316;32127 B14400.273;32204 B14400.302;38180 B14400.274;23525 B14400.317;32127 B14400.277;3\
    2204 B14400.304;38180 B14400.278;43740 B14400.318;43763 B14400.281;43848 B14400.336;43903 B144\
    00.282;25182 B14400.319;32117 B14400.285;34790 B14400.308;43775 B14400.286;32204 B14400.320;38\
    180 B14400.289;38485 B14400.310;43920 B14400.290;32204 B14400.321;38180 B14400.293;38485 B1440\
    0.312;43920 B14400.294;43848 B14400.343;43903 B14400.297;44864 B14400.314;44891 B14400.298"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (58719) 67108864, degreeTerms% "12327 1;1232\
    9 -1;22078 -1;25189 -1;28265 -2;32195 -2;23525 -1;32127 -1;32204 -2;38180 -2;32056 -1;3479\
    8 -1;38245 -2;38481 -2;43740 -1;43763 -1;43848 -2;43903 -2;38250 -1;43862 -1;38485 -1;4392\
    0 -1;44821 -1;44858 -1;44864 -1;44891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12329 B14400.323;22078 B14400.324;25189 B14400.271;28265 B14400.301;32195 B14400.272;23525 B14\
    400.316;32127 B14400.273;32204 B14400.302;38180 B14400.274;32056 B14400.325;34798 B14400.279;3\
    8245 B14400.335;38481 B14400.280;43740 B14400.318;43763 B14400.281;43848 B14400.336;43903 B144\
    00.282;28265 B14400.326;32195 B14400.287;38250 B14400.332;43862 B14400.330;32204 B14400.320;38\
    180 B14400.289;38485 B14400.310;43920 B14400.290;38245 B14400.344;38481 B14400.295;44821 B1440\
    0.313;44858 B14400.296;43848 B14400.343;43903 B14400.297;44864 B14400.314;44891 B14400.298"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (58719) 67108864, degreeTerms% "12327 1;1232\
    9 -1;22078 -1;25189 -1;28265 -2;32195 -2;23525 -1;32127 -1;32204 -2;38180 -2;32056 -1;3479\
    8 -1;38245 -2;38481 -2;43740 -1;43763 -1;43848 -2;43903 -2;38250 -1;43862 -1;38485 -1;4392\
    0 -1;44821 -1;44858 -1;44864 -1;44891 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-559985) 67108864, degreeTerms% "12327 1;12328 \
    -1;22057 -1;23518 -1;32032 -1;43747 -1;25182 -1;32117 -1;34790 -1;43775 -1;28265 -2;32195 -2;3\
    8250 -2;43862 -2;32204 -2;38180 -2;38485 -2;43920 -2;38245 -1;38481 -1;44821 -1;44858 -1;4384\
    8 -1;43903 -1;44864 -1;44891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12328 B14400.334;22057 B14400.299;23518 B14400.268;25182 B14400.300;32117 B14400.270;28265 B14\
    400.301;32195 B14400.272;32204 B14400.302;38180 B14400.274;28265 B14400.303;32195 B14400.276;3\
    2204 B14400.304;38180 B14400.278;38245 B14400.335;38481 B14400.280;43848 B14400.336;43903 B144\
    00.282;32032 B14400.307;43747 B14400.284;34790 B14400.308;43775 B14400.286;38250 B14400.332;43\
    862 B14400.330;38485 B14400.310;43920 B14400.290;38250 B14400.333;43862 B14400.331;38485 B1440\
    0.312;43920 B14400.294;44821 B14400.313;44858 B14400.296;44864 B14400.314;44891 B14400.298"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12332 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-475889) 33554432, degreeTerms% "12332 1;12334 \
    -1;21703 -1;23521 -2;25154 -1;32120 -4;25184 -2;32197 -4;38181 -4;34792 -1;38482 -2;43766 -2;4\
    3907 -4;43742 -1;43853 -2;44860 -1;44892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12334 B14400.337;21703 B14400.267;23521 B14400.268;25154 B14400.269;32120 B14400.270;25184 B14\
    400.271;32197 B14400.272;32120 B14400.273;38181 B14400.274;25184 B14400.275;32197 B14400.276;3\
    2120 B14400.277;38181 B14400.278;34792 B14400.279;38482 B14400.280;43766 B14400.281;43907 B144\
    00.282;23521 B14400.283;43742 B14400.284;32120 B14400.285;43766 B14400.286;32197 B14400.287;43\
    853 B14400.288;38181 B14400.338;43907 B14400.290;32197 B14400.291;43853 B14400.292;38181 B1440\
    0.339;43907 B14400.294;38482 B14400.295;44860 B14400.296;43907 B14400.297;44892 B14400.298"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12332 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-164133) 67108864, degreeTerms% "12332 1;12333 \
    -1;22062 -1;23521 -1;25184 -1;32120 -1;28267 -2;32197 -4;38181 -2;38247 -3;38482 -3;43853 -3;4\
    3907 -3;32037 -1;43742 -1;34792 -1;43766 -1;44822 -1;44860 -2;44892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12333 B14400.334;22062 B14400.299;23521 B14400.268;25184 B14400.300;32120 B14400.270;28267 B14\
    400.301;32197 B14400.272;32197 B14400.302;38181 B14400.274;28267 B14400.303;32197 B14400.276;3\
    2197 B14400.304;38181 B14400.278;38247 B14400.335;38482 B14400.280;43853 B14400.336;43907 B144\
    00.282;32037 B14400.307;43742 B14400.284;34792 B14400.308;43766 B14400.286;38247 B14400.309;43\
    853 B14400.288;38482 B14400.310;43907 B14400.290;38247 B14400.311;43853 B14400.292;38482 B1440\
    0.312;43907 B14400.294;44822 B14400.313;44860 B14400.296;44860 B14400.314;44892 B14400.298"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14576
end
end
end
