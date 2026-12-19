/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.Degree.B0216.FirstHalf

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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows13824
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P067

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section
section
section
section
end
end

/- ENReplay.Batches.Degree.B0219 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14016


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1985651) 67108864, degreeTerms% "00706 1;00709 \
    -1;02334 -1;03301 -1;03399 -1;03661 -1;03449 -1;03680 -1;03733 -1;03775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00709 B14016.0;02334 B14016.1;03301 B14016.2;03399 B14016.3;03661 B14016.4;03449 B14016.5;0368\
    0 B14016.6;03733 B14016.7;03775 B14016.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1985651) 67108864, degreeTerms% "00706 1;00709 \
    -1;02334 -1;03301 -1;03399 -1;03661 -1;03449 -1;03680 -1;03733 -1;03775 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1127715) 33554432, degreeTerms% "00706 1;00707 \
    -1;02411 -1;03367 -1;03449 -2;03680 -2;03733 -1;03775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00707 B14016.9;02411 B14016.10;03367 B14016.11;03449 B14016.5;03680 B14016.6;03449 B14016.12;0\
    3680 B14016.13;03733 B14016.7;03775 B14016.8"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02293 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2075575) 67108864, degreeTerms% "02293 1;02294 \
    -1;11993 -1;12477 -1;13035 -2;13196 -2;13834 -1;14110 -1;13063 -1;13241 -1;13840 -2;14116 -2;1\
    4334 -1;14426 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02294 B14016.14;11993 B14016.15;12477 B14016.16;13035 B14016.17;13196 B14016.18;13035 B14016.1\
    9;13196 B14016.20;13834 B14016.21;14110 B14016.22;13063 B14016.23;13241 B14016.24;13840 B14016\
    .25;14116 B14016.26;13840 B14016.27;14116 B14016.28;14334 B14016.29;14426 B14016.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02293 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (354263) 67108864, degreeTerms% "02293 1;0230\
    4 -1;04648 -1;12477 -1;06818 -2;13196 -2;09365 -1;14110 -1;06863 -1;13241 -1;09370 -2;1411\
    6 -2;12241 -1;14426 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02304 B14016.14;04648 B14016.31;06818 B14016.32;06818 B14016.33;09365 B14016.34;06863 B14016.3\
    5;09370 B14016.36;09370 B14016.37;12241 B14016.38;12477 B14016.16;13196 B14016.18;13196 B14016\
    .20;14110 B14016.22;13241 B14016.24;14116 B14016.26;14116 B14016.28;14426 B14016.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02293 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-270569) 67108864, degreeTerms% "02293 1;02299 -\
    1;05889 -1;13035 -1;06818 -1;13196 -1;08916 -1;13834 -1;09365 -1;14110 -1;08922 -1;13840 -1;09\
    370 -1;14116 -1;12144 -1;14334 -1;12241 -1;14426 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02299 B14016.39;05889 B14016.40;06818 B14016.32;08916 B14016.41;09365 B14016.34;08922 B14016.4\
    2;09370 B14016.36;12144 B14016.43;12241 B14016.38;13035 B14016.17;13196 B14016.18;13834 B14016\
    .21;14110 B14016.22;13840 B14016.25;14116 B14016.26;14334 B14016.29;14426 B14016.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-270569) 67108864, degreeTerms% "02293 1;02299 -\
    1;05889 -1;13035 -1;06818 -1;13196 -1;08916 -1;13834 -1;09365 -1;14110 -1;08922 -1;13840 -1;09\
    370 -1;14116 -1;12144 -1;14334 -1;12241 -1;14426 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02293 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (126181) 67108864, degreeTerms% "02293 1;0229\
    6 -1;05913 -1;13063 -1;06863 -1;13241 -1;08922 -2;13840 -2;09370 -2;14116 -2;12144 -1;1433\
    4 -1;12241 -1;14426 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02296 B14016.14;05913 B14016.44;06863 B14016.35;08922 B14016.42;09370 B14016.36;08922 B14016.4\
    5;09370 B14016.37;12144 B14016.43;12241 B14016.38;13063 B14016.23;13241 B14016.24;13840 B14016\
    .25;14116 B14016.26;13840 B14016.27;14116 B14016.28;14334 B14016.29;14426 B14016.30"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-6178393) 67108864, degreeTerms% "11988 1;11993 \
    -1;21567 -1;23233 -1;23265 -2;30916 -2;31004 -1;37898 -1;23277 -1;30922 -1;31007 -2;37900 -2;3\
    8025 -1;43673 -1;43744 -1;43829 -1;43855 -2;43909 -2;43960 -1;44021 -1;43858 -1;43913 -1;4396\
    1 -2;44022 -2;44079 -1;44143 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11993 B14016.46;21567 B14016.47;23233 B14016.48;23265 B14016.49;30916 B14016.50;23265 B14016.5\
    1;30916 B14016.52;31004 B14016.53;37898 B14016.54;23277 B14016.55;30922 B14016.56;31007 B14016\
    .57;37900 B14016.58;31007 B14016.59;37900 B14016.60;38025 B14016.61;43673 B14016.62;43744 B140\
    16.63;43829 B14016.64;43855 B14016.65;43909 B14016.66;43855 B14016.67;43909 B14016.68;43960 B1\
    4016.69;44021 B14016.70;43858 B14016.71;43913 B14016.72;43961 B14016.73;44022 B14016.74;43961 \
    B14016.75;44022 B14016.76;44079 B14016.77;44143 B14016.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (696393) 33554432, degreeTerms% "11988 1;1199\
    2 -1;21673 -1;23233 -1;25088 -2;30916 -2;34751 -1;37898 -1;25102 -1;30922 -1;34753 -2;3790\
    0 -2;43652 -1;43673 -1;23575 -1;43829 -1;32419 -2;43909 -2;38611 -1;44021 -1;32428 -1;4391\
    3 -1;38613 -2;44022 -2;44090 -1;44143 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11992 B14016.46;21673 B14016.79;23233 B14016.48;25088 B14016.80;30916 B14016.50;25088 B14016.8\
    1;30916 B14016.52;34751 B14016.82;37898 B14016.54;25102 B14016.83;30922 B14016.56;34753 B14016\
    .84;37900 B14016.58;34753 B14016.85;37900 B14016.60;43652 B14016.86;43673 B14016.62;23575 B140\
    16.87;43829 B14016.64;32419 B14016.88;43909 B14016.66;32419 B14016.89;43909 B14016.68;38611 B1\
    4016.90;44021 B14016.70;32428 B14016.91;43913 B14016.72;38613 B14016.92;44022 B14016.74;38613 \
    B14016.93;44022 B14016.76;44090 B14016.94;44143 B14016.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-14211) 2097152, degreeTerms% "11988 1;1199\
    1 -1;21963 -1;23265 -1;25088 -1;30916 -1;28111 -1;31004 -1;34751 -1;37898 -1;28116 -1;3100\
    7 -1;34753 -1;37900 -1;37869 -1;38025 -1;43652 -1;43673 -1;31636 -1;43855 -1;32419 -1;4390\
    9 -1;38354 -1;43960 -1;38611 -1;44021 -1;38355 -1;43961 -1;38613 -1;44022 -1;44034 -1;4407\
    9 -1;44090 -1;44143 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11991 B14016.95;21963 B14016.96;23265 B14016.49;25088 B14016.80;30916 B14016.50;28111 B14016.9\
    7;31004 B14016.53;34751 B14016.82;37898 B14016.54;28116 B14016.98;31007 B14016.57;34753 B14016\
    .84;37900 B14016.58;37869 B14016.99;38025 B14016.61;43652 B14016.86;43673 B14016.62;31636 B140\
    16.100;43855 B14016.65;32419 B14016.88;43909 B14016.66;38354 B14016.101;43960 B14016.69;38611 \
    B14016.90;44021 B14016.70;38355 B14016.102;43961 B14016.73;38613 B14016.92;44022 B14016.74;440\
    34 B14016.103;44079 B14016.77;44090 B14016.94;44143 B14016.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-14211) 2097152, degreeTerms% "11988 1;1199\
    1 -1;21963 -1;23265 -1;25088 -1;30916 -1;28111 -1;31004 -1;34751 -1;37898 -1;28116 -1;3100\
    7 -1;34753 -1;37900 -1;37869 -1;38025 -1;43652 -1;43673 -1;31636 -1;43855 -1;32419 -1;4390\
    9 -1;38354 -1;43960 -1;38611 -1;44021 -1;38355 -1;43961 -1;38613 -1;44022 -1;44034 -1;4407\
    9 -1;44090 -1;44143 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (32677) 8388608, degreeTerms% "11988 1;1199\
    0 -1;21986 -1;23277 -1;25102 -1;30922 -1;28116 -2;31007 -2;34753 -2;37900 -2;37869 -1;3802\
    5 -1;43652 -1;43673 -1;31640 -1;43858 -1;32428 -1;43913 -1;38355 -2;43961 -2;38613 -2;4402\
    2 -2;44034 -1;44079 -1;44090 -1;44143 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11990 B14016.46;21986 B14016.104;23277 B14016.55;25102 B14016.83;30922 B14016.56;28116 B14016.\
    98;31007 B14016.57;34753 B14016.84;37900 B14016.58;28116 B14016.105;31007 B14016.59;34753 B140\
    16.85;37900 B14016.60;37869 B14016.99;38025 B14016.61;43652 B14016.86;43673 B14016.62;31640 B1\
    4016.106;43858 B14016.71;32428 B14016.91;43913 B14016.72;38355 B14016.102;43961 B14016.73;3861\
    3 B14016.92;44022 B14016.74;38355 B14016.107;43961 B14016.75;38613 B14016.93;44022 B14016.76;4\
    4034 B14016.103;44079 B14016.77;44090 B14016.94;44143 B14016.78"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5718815) 33554432, degreeTerms% "11988 1;1\
    1989 -1;23209 -1;43744 -1;23575 -1;43829 -1;31636 -2;43855 -2;32419 -2;43909 -2;38354 -1;4\
    3960 -1;38611 -1;44021 -1;31640 -1;43858 -1;32428 -1;43913 -1;38355 -2;43961 -2;38613 -2;4\
    4022 -2;44034 -1;44079 -1;44090 -1;44143 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11989 B14016.46;23209 B14016.108;43744 B14016.63;23575 B14016.87;43829 B14016.64;31636 B1\
      4016.100;43855 B14016.65;32419 B14016.88;43909 B14016.66;31636 B14016.109;43855 B14016.6\
      7;32419 B14016.89;43909 B14016.68;38354 B14016.101;43960 B14016.69;38611 B14016.90;4402\
      1 B14016.70;31640 B14016.106;43858 B14016.71;32428 B14016.91;43913 B14016.72;38355 B1401\
      6.102;43961 B14016.73;38613 B14016.92;44022 B14016.74;38355 B14016.107;43961 B14016.75;3\
      8613 B14016.93;44022 B14016.76;44034 B14016.103;44079 B14016.77;44090 B14016.94;44143 B1\
      4016.78"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2495453) 67108864, degreeTerms% "00697 1;0070\
    0 -1;02339 -1;03296 -1;03403 -1;03657 -1;03458 -1;03675 -1;03740 -1;03771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00700 B14016.9;02339 B14016.110;03296 B14016.111;03403 B14016.3;03657 B14016.4;03458 B140\
      16.12;03675 B14016.13;03740 B14016.7;03771 B14016.8"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-714949) 33554432, degreeTerms% "00697 1;00709 \
    -1;02298 -1;03296 -1;03292 -1;03657 -1;03359 -1;03675 -1;03668 -1;03771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00709 B14016.9;02298 B14016.14;03292 B14016.2;03296 B14016.111;03657 B14016.4;03359 B14016.11;\
    03668 B14016.6;03675 B14016.13;03771 B14016.8"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14032


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-660113) 33554432, degreeTerms% "00697 1;00703 -\
    1;02330 -1;03403 -1;03292 -1;03657 -1;03446 -1;03740 -1;03668 -1;03771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00703 B14016.9;02330 B14016.1;03292 B14016.2;03403 B14016.3;03657 B14016.4;03446 B14016.5;0366\
    8 B14016.6;03740 B14016.7;03771 B14016.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2847295) 67108864, degreeTerms% "00697 1;00698 \
    -1;02407 -1;03458 -1;03359 -1;03675 -1;03446 -1;03740 -1;03668 -1;03771 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00698 B14016.9;02407 B14016.10;03359 B14016.11;03446 B14016.5;03668 B14016.6;03458 B14016.12;0\
    3675 B14016.13;03740 B14016.7;03771 B14016.8"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1106493) 67108864, degreeTerms% "02325 1;02326 \
    -1;12000 -1;12487 -1;13039 -1;13221 -1;13090 -1;13268 -1;13875 -1;14151 -1;13099 -1;13282 -1;1\
    3882 -1;14158 -1;13927 -1;14203 -1;14362 -1;14454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02326 B14016.14;12000 B14016.15;12487 B14016.16;13039 B14016.112;13221 B14016.18;13090 B14016.\
    19;13268 B14016.20;13875 B14016.21;14151 B14016.22;13099 B14016.23;13282 B14016.24;13882 B1401\
    6.25;14158 B14016.26;13927 B14016.27;14203 B14016.28;14362 B14016.29;14454 B14016.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (74639) 16777216, degreeTerms% "02325 1;02340 -1;\
    04659 -1;12487 -1;06837 -1;13221 -1;06883 -1;13268 -1;09383 -1;14151 -1;06904 -1;13282 -1;0938\
    9 -1;14158 -1;09426 -1;14203 -1;12251 -1;14454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02340 B14016.14;04659 B14016.31;06837 B14016.32;06883 B14016.33;09383 B14016.34;06904 B14016.3\
    5;09389 B14016.36;09426 B14016.37;12251 B14016.38;12487 B14016.16;13221 B14016.18;13268 B14016\
    .20;14151 B14016.22;13282 B14016.24;14158 B14016.26;14203 B14016.28;14454 B14016.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-48199) 8388608, degreeTerms% "02325 1;02335 -1;\
    05890 -1;13039 -1;06837 -1;13221 -1;08936 -1;13875 -1;09383 -1;14151 -1;08943 -1;13882 -1;0938\
    9 -1;14158 -1;12156 -1;14362 -1;12251 -1;14454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02335 B14016.14;05890 B14016.113;06837 B14016.32;08936 B14016.41;09383 B14016.34;08943 B14016.\
    42;09389 B14016.36;12156 B14016.43;12251 B14016.38;13039 B14016.112;13221 B14016.18;13875 B140\
    16.21;14151 B14016.22;13882 B14016.25;14158 B14016.26;14362 B14016.29;14454 B14016.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-42695) 8388608, degreeTerms% "02325 1;02331 -1;\
    05926 -1;13090 -1;06883 -1;13268 -1;08936 -1;13875 -1;09383 -1;14151 -1;08989 -1;13927 -1;0942\
    6 -1;14203 -1;12156 -1;14362 -1;12251 -1;14454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02331 B14016.14;05926 B14016.114;06883 B14016.33;08936 B14016.41;09383 B14016.34;08989 B14016.\
    45;09426 B14016.37;12156 B14016.43;12251 B14016.38;13090 B14016.19;13268 B14016.20;13875 B1401\
    6.21;14151 B14016.22;13927 B14016.27;14203 B14016.28;14362 B14016.29;14454 B14016.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-356961) 67108864, degreeTerms% "02325 1;02328 -\
    1;05942 -1;13099 -1;06904 -1;13282 -1;08943 -1;13882 -1;09389 -1;14158 -1;08989 -1;13927 -1;09\
    426 -1;14203 -1;12156 -1;14362 -1;12251 -1;14454 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02328 B14016.14;05942 B14016.44;06904 B14016.35;08943 B14016.42;09389 B14016.36;08989 B14016.4\
    5;09426 B14016.37;12156 B14016.43;12251 B14016.38;13099 B14016.23;13282 B14016.24;13882 B14016\
    .25;14158 B14016.26;13927 B14016.27;14203 B14016.28;14362 B14016.29;14454 B14016.30"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-68427) 4194304, degreeTerms% "11994 1;1200\
    0 -1;21568 -1;23235 -1;23263 -1;30918 -1;23270 -1;30924 -1;30997 -1;37901 -1;23278 -1;3092\
    7 -1;31002 -1;37903 -1;31012 -1;37914 -1;38021 -1;43676 -1;43745 -1;43830 -1;43855 -1;4391\
    0 -1;43859 -1;43914 -1;43962 -1;44023 -1;43861 -1;43916 -1;43963 -1;44024 -1;43967 -1;4402\
    8 -1;44080 -1;44144 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12000 B14016.46;21568 B14016.47;23235 B14016.48;23263 B14016.49;30918 B14016.50;23270 B14016.5\
    1;30924 B14016.52;30997 B14016.53;37901 B14016.54;23278 B14016.55;30927 B14016.56;31002 B14016\
    .57;37903 B14016.58;31012 B14016.59;37914 B14016.60;38021 B14016.61;43676 B14016.62;43745 B140\
    16.63;43830 B14016.64;43855 B14016.115;43910 B14016.66;43859 B14016.116;43914 B14016.68;43962 \
    B14016.69;44023 B14016.70;43861 B14016.71;43916 B14016.72;43963 B14016.73;44024 B14016.74;4396\
    7 B14016.75;44028 B14016.76;44080 B14016.77;44144 B14016.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (77835) 16777216, degreeTerms% "11994 1;1199\
    9 -1;21676 -1;23235 -1;25090 -1;30918 -1;25104 -1;30924 -1;34754 -1;37901 -1;25108 -1;3092\
    7 -1;34755 -1;37903 -1;34766 -1;37914 -1;43653 -1;43676 -1;23578 -1;43830 -1;32424 -1;4391\
    0 -1;32433 -1;43914 -1;38617 -1;44023 -1;32436 -1;43916 -1;38619 -1;44024 -1;38636 -1;4402\
    8 -1;44096 -1;44144 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11999 B14016.46;21676 B14016.79;23235 B14016.48;25090 B14016.80;30918 B14016.50;25104 B14016.8\
    1;30924 B14016.52;34754 B14016.82;37901 B14016.54;25108 B14016.83;30927 B14016.56;34755 B14016\
    .84;37903 B14016.58;34766 B14016.85;37914 B14016.60;43653 B14016.86;43676 B14016.62;23578 B140\
    16.87;43830 B14016.64;32424 B14016.88;43910 B14016.66;32433 B14016.89;43914 B14016.68;38617 B1\
    4016.90;44023 B14016.70;32436 B14016.91;43916 B14016.72;38619 B14016.92;44024 B14016.74;38636 \
    B14016.93;44028 B14016.76;44096 B14016.94;44144 B14016.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (652375) 67108864, degreeTerms% "11994 1;1199\
    8 -1;21959 -1;23263 -1;25090 -1;30918 -1;28102 -1;30997 -1;34754 -1;37901 -1;28109 -1;3100\
    2 -1;34755 -1;37903 -1;37863 -1;38021 -1;43653 -1;43676 -1;31636 -1;43855 -1;32424 -1;4391\
    0 -1;38359 -1;43962 -1;38617 -1;44023 -1;38361 -1;43963 -1;38619 -1;44024 -1;44040 -1;4408\
    0 -1;44096 -1;44144 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11998 B14016.46;21959 B14016.96;23263 B14016.49;25090 B14016.80;30918 B14016.50;28102 B14016.9\
    7;30997 B14016.53;34754 B14016.82;37901 B14016.54;28109 B14016.98;31002 B14016.57;34755 B14016\
    .84;37903 B14016.58;37863 B14016.99;38021 B14016.61;43653 B14016.86;43676 B14016.62;31636 B140\
    16.117;43855 B14016.115;32424 B14016.88;43910 B14016.66;38359 B14016.101;43962 B14016.69;3861\
    7 B14016.90;44023 B14016.70;38361 B14016.102;43963 B14016.73;38619 B14016.92;44024 B14016.74;4\
    4040 B14016.103;44080 B14016.77;44096 B14016.94;44144 B14016.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-60295) 16777216, degreeTerms% "11994 1;11997 -\
    1;21970 -1;23270 -1;25104 -1;30924 -1;28102 -1;30997 -1;34754 -1;37901 -1;28123 -1;31012 -1;34\
    766 -1;37914 -1;37863 -1;38021 -1;43653 -1;43676 -1;31642 -1;43859 -1;32433 -1;43914 -1;38359 \
    -1;43962 -1;38617 -1;44023 -1;38370 -1;43967 -1;38636 -1;44028 -1;44040 -1;44080 -1;44096 -1;4\
    4144 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11997 B14016.46;21970 B14016.118;23270 B14016.51;25104 B14016.81;30924 B14016.52;28102 B14016.\
    97;30997 B14016.53;34754 B14016.82;37901 B14016.54;28123 B14016.105;31012 B14016.59;34766 B140\
    16.85;37914 B14016.60;37863 B14016.99;38021 B14016.61;43653 B14016.86;43676 B14016.62;31642 B1\
    4016.109;43859 B14016.116;32433 B14016.89;43914 B14016.68;38359 B14016.101;43962 B14016.69;386\
    17 B14016.90;44023 B14016.70;38370 B14016.107;43967 B14016.75;38636 B14016.93;44028 B14016.76;\
    44040 B14016.103;44080 B14016.77;44096 B14016.94;44144 B14016.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (90851) 16777216, degreeTerms% "11994 1;1199\
    6 -1;21987 -1;23278 -1;25108 -1;30927 -1;28109 -1;31002 -1;34755 -1;37903 -1;28123 -1;3101\
    2 -1;34766 -1;37914 -1;37863 -1;38021 -1;43653 -1;43676 -1;31645 -1;43861 -1;32436 -1;4391\
    6 -1;38361 -1;43963 -1;38619 -1;44024 -1;38370 -1;43967 -1;38636 -1;44028 -1;44040 -1;4408\
    0 -1;44096 -1;44144 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11996 B14016.46;21987 B14016.104;23278 B14016.55;25108 B14016.83;30927 B14016.56;28109 B14016.\
    98;31002 B14016.57;34755 B14016.84;37903 B14016.58;28123 B14016.105;31012 B14016.59;34766 B140\
    16.85;37914 B14016.60;37863 B14016.99;38021 B14016.61;43653 B14016.86;43676 B14016.62;31645 B1\
    4016.106;43861 B14016.71;32436 B14016.91;43916 B14016.72;38361 B14016.102;43963 B14016.73;3861\
    9 B14016.92;44024 B14016.74;38370 B14016.107;43967 B14016.75;38636 B14016.93;44028 B14016.76;4\
    4040 B14016.103;44080 B14016.77;44096 B14016.94;44144 B14016.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-42969) 4194304, degreeTerms% "11994 1;1199\
    5 -1;23211 -1;43745 -1;23578 -1;43830 -1;31636 -1;43855 -1;32424 -1;43910 -1;31642 -1;4385\
    9 -1;32433 -1;43914 -1;38359 -1;43962 -1;38617 -1;44023 -1;31645 -1;43861 -1;32436 -1;4391\
    6 -1;38361 -1;43963 -1;38619 -1;44024 -1;38370 -1;43967 -1;38636 -1;44028 -1;44040 -1;4408\
    0 -1;44096 -1;44144 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11995 B14016.46;23211 B14016.108;43745 B14016.63;23578 B14016.87;43830 B14016.64;31636 B14016.\
    117;43855 B14016.115;32424 B14016.88;43910 B14016.66;31642 B14016.109;43859 B14016.116;32433 B\
    14016.89;43914 B14016.68;38359 B14016.101;43962 B14016.69;38617 B14016.90;44023 B14016.70;3164\
    5 B14016.106;43861 B14016.71;32436 B14016.91;43916 B14016.72;38361 B14016.102;43963 B14016.73;\
    38619 B14016.92;44024 B14016.74;38370 B14016.107;43967 B14016.75;38636 B14016.93;44028 B14016.\
    76;44040 B14016.103;44080 B14016.77;44096 B14016.94;44144 B14016.78"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2362449) 16777216, degreeTerms% "00718 1;0071\
    9 -1;02356 -1;03330 -1;03416 -2;03696 -2;03692 -1;03782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00719 B14016.9;02356 B14016.119;03416 B14016.11;03416 B14016.5;03692 B14016.6;03330 B14016.12;\
    03696 B14016.120;03696 B14016.121;03782 B14016.8"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1108635) 4194304, degreeTerms% "00718 1;00721 \
    -1;02352 -1;03330 -1;03412 -2;03696 -2;03689 -1;03782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00721 B14016.9;02352 B14016.122;03412 B14016.111;03412 B14016.3;03689 B14016.4;03330 B140\
      16.12;03696 B14016.120;03696 B14016.121;03782 B14016.8"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (150831) 8388608, degreeTerms% "00718 1;0072\
    3 -1;02348 -1;03416 -1;03412 -1;03696 -1;03326 -1;03692 -1;03689 -1;03782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00723 B14016.123;02348 B14016.14;03326 B14016.2;03412 B14016.111;03689 B14016.4;03416 B14016.1\
    1;03692 B14016.6;03696 B14016.120;03782 B14016.8"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14048


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (150831) 8388608, degreeTerms% "00718 1;00723 -1;\
    02348 -1;03416 -1;03412 -1;03696 -1;03326 -1;03692 -1;03689 -1;03782 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00723 B14016.123;02348 B14016.14;03326 B14016.2;03412 B14016.111;03689 B14016.4;03416 B14016.1\
    1;03692 B14016.6;03696 B14016.120;03782 B14016.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02346 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1361343) 67108864, degreeTerms% "02346 1;02347 \
    -1;12006 -1;12493 -1;13052 -1;13228 -1;13095 -2;13275 -2;13889 -2;14165 -2;13921 -1;14197 -1;1\
    4369 -1;14461 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02347 B14016.14;12006 B14016.15;12493 B14016.16;13052 B14016.17;13228 B14016.18;13095 B14016.1\
    9;13275 B14016.20;13889 B14016.21;14165 B14016.22;13095 B14016.23;13275 B14016.24;13889 B14016\
    .25;14165 B14016.26;13921 B14016.27;14197 B14016.28;14369 B14016.29;14461 B14016.30"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02346 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1292089) 67108864, degreeTerms% "02346 1;02357 \
    -1;04665 -1;12493 -1;06850 -1;13228 -1;06890 -2;13275 -2;09396 -2;14165 -2;09420 -1;14197 -1;1\
    2257 -1;14461 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02357 B14016.14;04665 B14016.31;06850 B14016.32;06890 B14016.33;09396 B14016.34;06890 B14016.3\
    5;09396 B14016.36;09420 B14016.37;12257 B14016.38;12493 B14016.16;13228 B14016.18;13275 B14016\
    .20;14165 B14016.22;13275 B14016.24;14165 B14016.26;14197 B14016.28;14461 B14016.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02346 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (199233) 67108864, degreeTerms% "02346 1;0235\
    3 -1;05902 -1;13052 -1;06850 -1;13228 -1;08957 -2;13889 -2;09396 -2;14165 -2;12169 -1;1436\
    9 -1;12257 -1;14461 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02353 B14016.14;05902 B14016.40;06850 B14016.32;08957 B14016.41;09396 B14016.34;08957 B14016.4\
    2;09396 B14016.36;12169 B14016.43;12257 B14016.38;13052 B14016.17;13228 B14016.18;13889 B14016\
    .21;14165 B14016.22;13889 B14016.25;14165 B14016.26;14369 B14016.29;14461 B14016.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02346 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-470145) 67108864, degreeTerms% "02346 1;02349 -\
    1;05931 -1;13095 -1;06890 -1;13275 -1;08957 -1;13889 -1;09396 -1;14165 -1;08983 -1;13921 -1;09\
    420 -1;14197 -1;12169 -1;14369 -1;12257 -1;14461 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02349 B14016.124;05931 B14016.114;06890 B14016.33;08957 B14016.41;09396 B14016.34;08983 B14016\
    .45;09420 B14016.37;12169 B14016.43;12257 B14016.38;13095 B14016.19;13275 B14016.20;13889 B140\
    16.21;14165 B14016.22;13921 B14016.27;14197 B14016.28;14369 B14016.29;14461 B14016.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-470145) 67108864, degreeTerms% "02346 1;02349 -\
    1;05931 -1;13095 -1;06890 -1;13275 -1;08957 -1;13889 -1;09396 -1;14165 -1;08983 -1;13921 -1;09\
    420 -1;14197 -1;12169 -1;14369 -1;12257 -1;14461 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1713183) 67108864, degreeTerms% "12001 1;12006 \
    -1;21569 -1;23236 -1;23266 -1;30920 -1;23271 -2;30925 -2;31005 -2;37905 -2;31000 -1;37912 -1;3\
    8022 -1;43677 -1;43746 -1;43831 -1;43856 -1;43911 -1;43860 -2;43915 -2;43964 -2;44025 -2;4396\
    6 -1;44027 -1;44081 -1;44145 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12006 B14016.46;21569 B14016.47;23236 B14016.48;23266 B14016.49;30920 B14016.50;23271 B14016.1\
    25;30925 B14016.52;31005 B14016.53;37905 B14016.54;23271 B14016.126;30925 B14016.56;31005 B140\
    16.57;37905 B14016.58;31000 B14016.59;37912 B14016.60;38022 B14016.127;43677 B14016.62;43746 B\
    14016.63;43831 B14016.64;43856 B14016.115;43911 B14016.66;43860 B14016.128;43915 B14016.68;439\
    64 B14016.69;44025 B14016.70;43860 B14016.129;43915 B14016.72;43964 B14016.73;44025 B14016.74;\
    43966 B14016.75;44027 B14016.76;44081 B14016.77;44145 B14016.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (281931) 33554432, degreeTerms% "12001 1;1200\
    5 -1;21677 -1;23236 -1;25093 -1;30920 -1;25105 -2;30925 -2;34756 -2;37905 -2;34765 -1;3791\
    2 -1;43654 -1;43677 -1;23579 -1;43831 -1;32426 -1;43911 -1;32434 -2;43915 -2;38621 -2;4402\
    5 -2;38634 -1;44027 -1;44097 -1;44145 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12005 B14016.46;21677 B14016.79;23236 B14016.48;25093 B14016.80;30920 B14016.50;25105 B14016.8\
    1;30925 B14016.52;34756 B14016.82;37905 B14016.54;25105 B14016.83;30925 B14016.56;34756 B14016\
    .84;37905 B14016.58;34765 B14016.85;37912 B14016.60;43654 B14016.86;43677 B14016.62;23579 B140\
    16.87;43831 B14016.64;32426 B14016.88;43911 B14016.66;32434 B14016.89;43915 B14016.68;38621 B1\
    4016.90;44025 B14016.70;32434 B14016.91;43915 B14016.72;38621 B14016.92;44025 B14016.74;38634 \
    B14016.93;44027 B14016.76;44097 B14016.94;44145 B14016.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-59603) 8388608, degreeTerms% "12001 1;1200\
    4 -1;21964 -1;23266 -1;25093 -1;30920 -1;28112 -2;31005 -2;34756 -2;37905 -2;37865 -1;3802\
    2 -1;43654 -1;43677 -1;31638 -1;43856 -1;32426 -1;43911 -1;38363 -2;43964 -2;38621 -2;4402\
    5 -2;44041 -1;44081 -1;44097 -1;44145 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12004 B14016.46;21964 B14016.96;23266 B14016.49;25093 B14016.80;30920 B14016.50;28112 B14016.9\
    7;31005 B14016.53;34756 B14016.82;37905 B14016.54;28112 B14016.98;31005 B14016.57;34756 B14016\
    .84;37905 B14016.58;37865 B14016.130;38022 B14016.127;43654 B14016.86;43677 B14016.62;31638 B1\
    4016.100;43856 B14016.115;32426 B14016.88;43911 B14016.66;38363 B14016.101;43964 B14016.69;386\
    21 B14016.90;44025 B14016.70;38363 B14016.102;43964 B14016.73;38621 B14016.92;44025 B14016.74;\
    44041 B14016.103;44081 B14016.77;44097 B14016.94;44145 B14016.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-65857) 8388608, degreeTerms% "12001 1;1200\
    3 -1;21971 -1;23271 -1;25105 -1;30925 -1;28112 -1;31005 -1;34756 -1;37905 -1;28107 -1;3100\
    0 -1;34765 -1;37912 -1;37865 -1;38022 -1;43654 -1;43677 -1;31643 -1;43860 -1;32434 -1;4391\
    5 -1;38363 -1;43964 -1;38621 -1;44025 -1;38368 -1;43966 -1;38634 -1;44027 -1;44041 -1;4408\
    1 -1;44097 -1;44145 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12003 B14016.131;21971 B14016.132;23271 B14016.125;25105 B14016.81;30925 B14016.52;28112 \
      B14016.97;31005 B14016.53;34756 B14016.82;37905 B14016.54;28107 B14016.105;31000 B14016.\
      59;34765 B14016.85;37912 B14016.60;37865 B14016.130;38022 B14016.127;43654 B14016.86;436\
      77 B14016.62;31643 B14016.109;43860 B14016.128;32434 B14016.89;43915 B14016.68;38363 B14\
      016.101;43964 B14016.69;38621 B14016.90;44025 B14016.70;38368 B14016.107;43966 B14016.75\
      \x3b38634 B14016.93;44027 B14016.76;44041 B14016.103;44081 B14016.77;44097 B14016.94;441\
      45 B14016.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-65857) 8388608, degreeTerms% "12001 1;1200\
    3 -1;21971 -1;23271 -1;25105 -1;30925 -1;28112 -1;31005 -1;34756 -1;37905 -1;28107 -1;3100\
    0 -1;34765 -1;37912 -1;37865 -1;38022 -1;43654 -1;43677 -1;31643 -1;43860 -1;32434 -1;4391\
    5 -1;38363 -1;43964 -1;38621 -1;44025 -1;38368 -1;43966 -1;38634 -1;44027 -1;44041 -1;4408\
    1 -1;44097 -1;44145 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-403497) 8388608, degreeTerms% "12001 1;12002 -\
    1;23212 -1;43746 -1;23579 -1;43831 -1;31638 -1;43856 -1;32426 -1;43911 -1;31643 -2;43860 -2;32\
    434 -2;43915 -2;38363 -2;43964 -2;38621 -2;44025 -2;38368 -1;43966 -1;38634 -1;44027 -1;44041 \
    -1;44081 -1;44097 -1;44145 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12002 B14016.46;23212 B14016.108;43746 B14016.63;23579 B14016.87;43831 B14016.64;31638 B1\
      4016.100;43856 B14016.115;32426 B14016.88;43911 B14016.66;31643 B14016.109;43860 B14016.\
      128;32434 B14016.89;43915 B14016.68;38363 B14016.101;43964 B14016.69;38621 B14016.90;440\
      25 B14016.70;31643 B14016.106;43860 B14016.129;32434 B14016.91;43915 B14016.72;38363 B14\
      016.102;43964 B14016.73;38621 B14016.92;44025 B14016.74;38368 B14016.107;43966 B14016.75\
      \x3b38634 B14016.93;44027 B14016.76;44041 B14016.103;44081 B14016.77;44097 B14016.94;441\
      45 B14016.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-5309689) 67108864, degreeTerms% "00678 1;0067\
    9 -1;02399 -1;03345 -2;03645 -1;03515 -1;03708 -2;03760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00679 B14016.9;02399 B14016.10;03345 B14016.11;03345 B14016.5;03645 B14016.6;03515 B14016.12;0\
    3708 B14016.13;03708 B14016.7;03760 B14016.133"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-87411) 33554432, degreeTerms% "00678 1;00684 -\
    1;02279 -1;03345 -1;03277 -1;03645 -1;03338 -1;03708 -1;03642 -1;03760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00684 B14016.123;02279 B14016.14;03277 B14016.2;03338 B14016.111;03642 B14016.134;03345 B14016\
    .11;03645 B14016.6;03708 B14016.13;03760 B14016.133"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-87411) 33554432, degreeTerms% "00678 1;00684 -\
    1;02279 -1;03345 -1;03277 -1;03645 -1;03338 -1;03708 -1;03642 -1;03760 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3968169) 67108864, degreeTerms% "00678 1;0068\
    1 -1;02391 -1;03515 -1;03338 -2;03708 -2;03642 -1;03760 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00681 B14016.9;02391 B14016.110;03338 B14016.111;03338 B14016.3;03642 B14016.134;03515 B14016.\
    12;03708 B14016.13;03708 B14016.7;03760 B14016.133"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14064


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02389 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-377913) 67108864, degreeTerms% "02389 1;02390 -\
    1;12012 -1;12507 -1;13060 -2;13364 -2;14026 -1;14302 -1;13136 -1;13384 -1;14039 -2;14315 -2;14\
    390 -1;14482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02390 B14016.14;12012 B14016.15;12507 B14016.16;13060 B14016.112;13364 B14016.18;13060 B14016.\
    135;13364 B14016.20;14026 B14016.21;14302 B14016.22;13136 B14016.23;13384 B14016.24;14039 B140\
    16.25;14315 B14016.26;14039 B14016.27;14315 B14016.28;14390 B14016.29;14482 B14016.30"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02389 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-714663) 67108864, degreeTerms% "02389 1;02400 -\
    1;04685 -1;12507 -1;06967 -2;13364 -2;09457 -1;14302 -1;07006 -1;13384 -1;09469 -2;14315 -2;12\
    272 -1;14482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02400 B14016.14;04685 B14016.31;06967 B14016.32;06967 B14016.33;09457 B14016.34;07006 B14016.3\
    5;09469 B14016.36;09469 B14016.37;12272 B14016.38;12507 B14016.16;13364 B14016.18;13364 B14016\
    .20;14302 B14016.22;13384 B14016.24;14315 B14016.26;14315 B14016.28;14482 B14016.30"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02389 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (194631) 67108864, degreeTerms% "02389 1;0239\
    5 -1;05907 -1;13060 -1;06967 -1;13364 -1;09029 -1;14026 -1;09457 -1;14302 -1;09049 -1;1403\
    9 -1;09469 -1;14315 -1;12199 -1;14390 -1;12272 -1;14482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02395 B14016.39;05907 B14016.113;06967 B14016.32;09029 B14016.41;09457 B14016.34;09049 B14016.\
    42;09469 B14016.36;12199 B14016.43;12272 B14016.38;13060 B14016.112;13364 B14016.18;14026 B140\
    16.21;14302 B14016.22;14039 B14016.25;14315 B14016.26;14390 B14016.29;14482 B14016.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (194631) 67108864, degreeTerms% "02389 1;0239\
    5 -1;05907 -1;13060 -1;06967 -1;13364 -1;09029 -1;14026 -1;09457 -1;14302 -1;09049 -1;1403\
    9 -1;09469 -1;14315 -1;12199 -1;14390 -1;12272 -1;14482 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02389 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-571453) 67108864, degreeTerms% "02389 1;02392 -\
    1;05965 -1;13136 -1;07006 -1;13384 -1;09049 -2;14039 -2;09469 -2;14315 -2;12199 -1;14390 -1;12\
    272 -1;14482 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02392 B14016.14;05965 B14016.44;07006 B14016.35;09049 B14016.42;09469 B14016.36;09049 B14016.4\
    5;09469 B14016.37;12199 B14016.43;12272 B14016.38;13136 B14016.23;13384 B14016.24;14039 B14016\
    .25;14315 B14016.26;14039 B14016.27;14315 B14016.28;14390 B14016.29;14482 B14016.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1558665) 67108864, degreeTerms% "12007 1;12012 \
    -1;21570 -1;23239 -1;23267 -2;30932 -2;30996 -1;37915 -1;23279 -1;30938 -1;31008 -2;37922 -2;3\
    8019 -1;43678 -1;43747 -1;43832 -1;43857 -2;43917 -2;43968 -1;44029 -1;43862 -1;43920 -1;4397\
    0 -2;44031 -2;44082 -1;44146 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12012 B14016.46;21570 B14016.47;23239 B14016.48;23267 B14016.49;30932 B14016.50;23267 B14016.5\
    1;30932 B14016.52;30996 B14016.53;37915 B14016.54;23279 B14016.55;30938 B14016.56;31008 B14016\
    .57;37922 B14016.58;31008 B14016.59;37922 B14016.60;38019 B14016.61;43678 B14016.62;43747 B140\
    16.63;43832 B14016.64;43857 B14016.115;43917 B14016.66;43857 B14016.116;43917 B14016.68;43968 \
    B14016.69;44029 B14016.70;43862 B14016.136;43920 B14016.72;43970 B14016.73;44031 B14016.74;439\
    70 B14016.75;44031 B14016.76;44082 B14016.77;44146 B14016.78"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-586595) 33554432, degreeTerms% "12007 1;12011 -\
    1;21683 -1;23239 -1;25114 -2;30932 -2;34769 -1;37915 -1;25124 -1;30938 -1;34772 -2;37922 -2;43\
    655 -1;43678 -1;23588 -1;43832 -1;32459 -2;43917 -2;38652 -1;44029 -1;32465 -1;43920 -1;38659 \
    -2;44031 -2;44104 -1;44146 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12011 B14016.46;21683 B14016.79;23239 B14016.48;25114 B14016.80;30932 B14016.50;25114 B14016.8\
    1;30932 B14016.52;34769 B14016.82;37915 B14016.54;25124 B14016.83;30938 B14016.56;34772 B14016\
    .84;37922 B14016.58;34772 B14016.85;37922 B14016.60;43655 B14016.86;43678 B14016.62;23588 B140\
    16.87;43832 B14016.64;32459 B14016.88;43917 B14016.66;32459 B14016.89;43917 B14016.68;38652 B1\
    4016.90;44029 B14016.70;32465 B14016.91;43920 B14016.72;38659 B14016.92;44031 B14016.74;38659 \
    B14016.93;44031 B14016.76;44104 B14016.137;44146 B14016.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-14107) 4194304, degreeTerms% "12007 1;1201\
    0 -1;21965 -1;23267 -1;25114 -1;30932 -1;28101 -1;30996 -1;34769 -1;37915 -1;28117 -1;3100\
    8 -1;34772 -1;37922 -1;37861 -1;38019 -1;43655 -1;43678 -1;31639 -1;43857 -1;32459 -1;4391\
    7 -1;38386 -1;43968 -1;38652 -1;44029 -1;38393 -1;43970 -1;38659 -1;44031 -1;44048 -1;4408\
    2 -1;44104 -1;44146 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12010 B14016.95;21965 B14016.96;23267 B14016.49;25114 B14016.80;30932 B14016.50;28101 B14016.9\
    7;30996 B14016.53;34769 B14016.82;37915 B14016.54;28117 B14016.98;31008 B14016.57;34772 B14016\
    .84;37922 B14016.58;37861 B14016.99;38019 B14016.61;43655 B14016.86;43678 B14016.62;31639 B140\
    16.117;43857 B14016.115;32459 B14016.88;43917 B14016.66;38386 B14016.101;43968 B14016.69;3865\
    2 B14016.90;44029 B14016.70;38393 B14016.102;43970 B14016.73;38659 B14016.92;44031 B14016.74;4\
    4048 B14016.138;44082 B14016.77;44104 B14016.137;44146 B14016.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-14107) 4194304, degreeTerms% "12007 1;1201\
    0 -1;21965 -1;23267 -1;25114 -1;30932 -1;28101 -1;30996 -1;34769 -1;37915 -1;28117 -1;3100\
    8 -1;34772 -1;37922 -1;37861 -1;38019 -1;43655 -1;43678 -1;31639 -1;43857 -1;32459 -1;4391\
    7 -1;38386 -1;43968 -1;38652 -1;44029 -1;38393 -1;43970 -1;38659 -1;44031 -1;44048 -1;4408\
    2 -1;44104 -1;44146 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-199969) 67108864, degreeTerms% "12007 1;12009 -\
    1;21988 -1;23279 -1;25124 -1;30938 -1;28117 -2;31008 -2;34772 -2;37922 -2;37861 -1;38019 -1;43\
    655 -1;43678 -1;31649 -1;43862 -1;32465 -1;43920 -1;38393 -2;43970 -2;38659 -2;44031 -2;44048 \
    -1;44082 -1;44104 -1;44146 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12009 B14016.46;21988 B14016.104;23279 B14016.55;25124 B14016.83;30938 B14016.56;28117 B14016.\
    98;31008 B14016.57;34772 B14016.84;37922 B14016.58;28117 B14016.105;31008 B14016.59;34772 B140\
    16.85;37922 B14016.60;37861 B14016.99;38019 B14016.61;43655 B14016.86;43678 B14016.62;31649 B1\
    4016.106;43862 B14016.136;32465 B14016.91;43920 B14016.72;38393 B14016.102;43970 B14016.73;386\
    59 B14016.92;44031 B14016.74;38393 B14016.107;43970 B14016.75;38659 B14016.93;44031 B14016.76;\
    44048 B14016.138;44082 B14016.77;44104 B14016.137;44146 B14016.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-288379) 33554432, degreeTerms% "12007 1;12008 \
    -1;23215 -1;43747 -1;23588 -1;43832 -1;31639 -2;43857 -2;32459 -2;43917 -2;38386 -1;43968 -1;3\
    8652 -1;44029 -1;31649 -1;43862 -1;32465 -1;43920 -1;38393 -2;43970 -2;38659 -2;44031 -2;4404\
    8 -1;44082 -1;44104 -1;44146 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12008 B14016.46;23215 B14016.108;43747 B14016.63;23588 B14016.87;43832 B14016.64;31639 B1\
      4016.117;43857 B14016.115;32459 B14016.88;43917 B14016.66;31639 B14016.139;43857 B14016.\
      116;32459 B14016.89;43917 B14016.68;38386 B14016.101;43968 B14016.69;38652 B14016.90;440\
      29 B14016.70;31649 B14016.106;43862 B14016.136;32465 B14016.91;43920 B14016.72;38393 B14\
      016.102;43970 B14016.73;38659 B14016.92;44031 B14016.74;38393 B14016.107;43970 B14016.75\
      \x3b38659 B14016.93;44031 B14016.76;44048 B14016.138;44082 B14016.77;44104 B14016.137;44\
      146 B14016.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2004139) 33554432, degreeTerms% "00694 1;0069\
    5 -1;02415 -1;03363 -1;03453 -2;03671 -2;03736 -1;03768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00695 B14016.9;02415 B14016.10;03363 B14016.11;03453 B14016.5;03671 B14016.6;03453 B14016.12;0\
    3671 B14016.13;03736 B14016.7;03768 B14016.133"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1188133) 67108864, degreeTerms% "00694 1;0070\
    7 -1;02295 -1;03363 -1;03289 -2;03671 -2;03654 -1;03768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00707 B14016.9;02295 B14016.14;03289 B14016.2;03289 B14016.111;03654 B14016.134;03363 B14016.1\
    1;03671 B14016.6;03671 B14016.13;03768 B14016.133"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1288977) 67108864, degreeTerms% "00694 1;0069\
    8 -1;02327 -1;03453 -1;03289 -1;03671 -1;03396 -1;03736 -1;03654 -1;03768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00698 B14016.0;02327 B14016.1;03289 B14016.2;03396 B14016.3;03654 B14016.134;03453 B14016.5;03\
    671 B14016.6;03736 B14016.7;03768 B14016.133"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1288977) 67108864, degreeTerms% "00694 1;0069\
    8 -1;02327 -1;03453 -1;03289 -1;03671 -1;03396 -1;03736 -1;03654 -1;03768 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-247083) 2097152, degreeTerms% "02405 1;02406 -\
    1;12018 -1;12512 -1;13066 -1;13371 -1;13103 -2;13377 -2;14032 -2;14308 -2;14046 -1;14322 -1;14\
    395 -1;14487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02406 B14016.14;12018 B14016.15;12512 B14016.16;13066 B14016.112;13371 B14016.18;13103 B14016.\
    135;13377 B14016.20;14032 B14016.21;14308 B14016.22;13103 B14016.140;13377 B14016.24;14032 B14\
    016.25;14308 B14016.26;14046 B14016.27;14322 B14016.28;14395 B14016.29;14487 B14016.30"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14064
end
end
end

/- ENReplay.Batches.Degree.B0220 -/
section
/- ENReplay.Batches.Degree.B0220 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14080


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1310341) 67108864, degreeTerms% "02405 1;02416 \
    -1;04690 -1;12512 -1;06974 -1;13371 -1;06987 -2;13377 -2;09462 -2;14308 -2;09482 -1;14322 -1;1\
    2277 -1;14487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02416 B14016.14;04690 B14016.31;06974 B14016.32;06987 B14016.33;09462 B14016.34;06987 B14016.3\
    5;09462 B14016.36;09482 B14016.37;12277 B14016.38;12512 B14016.16;13371 B14016.18;13377 B14016\
    .20;14308 B14016.22;13377 B14016.24;14308 B14016.26;14322 B14016.28;14487 B14016.30"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-112129) 33554432, degreeTerms% "02405 1;02412 -\
    1;05914 -1;13066 -1;06974 -1;13371 -1;09035 -2;14032 -2;09462 -2;14308 -2;12205 -1;14395 -1;12\
    277 -1;14487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02412 B14016.14;05914 B14016.113;06974 B14016.32;09035 B14016.41;09462 B14016.34;09035 B14016.\
    42;09462 B14016.36;12205 B14016.43;12277 B14016.38;13066 B14016.112;13371 B14016.18;14032 B140\
    16.21;14308 B14016.22;14032 B14016.25;14308 B14016.26;14395 B14016.29;14487 B14016.30"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (648263) 67108864, degreeTerms% "02405 1;0240\
    8 -1;05943 -1;13103 -1;06987 -1;13377 -1;09035 -1;14032 -1;09462 -1;14308 -1;09063 -1;1404\
    6 -1;09482 -1;14322 -1;12205 -1;14395 -1;12277 -1;14487 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02408 B14016.124;05943 B14016.141;06987 B14016.33;09035 B14016.41;09462 B14016.34;09063 B14016\
    .45;09482 B14016.37;12205 B14016.43;12277 B14016.38;13103 B14016.135;13377 B14016.20;14032 B14\
    016.21;14308 B14016.22;14046 B14016.27;14322 B14016.28;14395 B14016.29;14487 B14016.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (648263) 67108864, degreeTerms% "02405 1;0240\
    8 -1;05943 -1;13103 -1;06987 -1;13377 -1;09035 -1;14032 -1;09462 -1;14308 -1;09063 -1;1404\
    6 -1;09482 -1;14322 -1;12205 -1;14395 -1;12277 -1;14487 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-493911) 67108864, degreeTerms% "12013 1;12018 -\
    1;21571 -1;23240 -1;23268 -1;30933 -1;23272 -2;30935 -2;30998 -2;37917 -2;31010 -1;37923 -1;38\
    020 -1;43679 -1;43748 -1;43833 -1;43858 -1;43918 -1;43861 -2;43919 -2;43969 -2;44030 -2;43971 \
    -1;44032 -1;44083 -1;44147 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12018 B14016.46;21571 B14016.47;23240 B14016.48;23268 B14016.49;30933 B14016.50;23272 B14016.5\
    1;30935 B14016.52;30998 B14016.53;37917 B14016.54;23272 B14016.55;30935 B14016.56;30998 B14016\
    .57;37917 B14016.58;31010 B14016.59;37923 B14016.60;38020 B14016.61;43679 B14016.62;43748 B140\
    16.63;43833 B14016.64;43858 B14016.115;43918 B14016.66;43861 B14016.116;43919 B14016.68;43969 \
    B14016.69;44030 B14016.70;43861 B14016.136;43919 B14016.72;43969 B14016.73;44030 B14016.74;439\
    71 B14016.75;44032 B14016.76;44083 B14016.77;44147 B14016.78"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (97553) 16777216, degreeTerms% "12013 1;1201\
    7 -1;21684 -1;23240 -1;25115 -1;30933 -1;25118 -2;30935 -2;34770 -2;37917 -2;34774 -1;3792\
    3 -1;43656 -1;43679 -1;23589 -1;43833 -1;32460 -1;43918 -1;32462 -2;43919 -2;38654 -2;4403\
    0 -2;38660 -1;44032 -1;44105 -1;44147 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12017 B14016.46;21684 B14016.79;23240 B14016.48;25115 B14016.80;30933 B14016.50;25118 B14016.8\
    1;30935 B14016.52;34770 B14016.82;37917 B14016.54;25118 B14016.83;30935 B14016.56;34770 B14016\
    .84;37917 B14016.58;34774 B14016.85;37923 B14016.60;43656 B14016.86;43679 B14016.62;23589 B140\
    16.87;43833 B14016.64;32460 B14016.88;43918 B14016.66;32462 B14016.89;43919 B14016.68;38654 B1\
    4016.90;44030 B14016.70;32462 B14016.91;43919 B14016.72;38654 B14016.92;44030 B14016.74;38660 \
    B14016.93;44032 B14016.76;44105 B14016.137;44147 B14016.78"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-146321) 67108864, degreeTerms% "12013 1;12016 -\
    1;21966 -1;23268 -1;25115 -1;30933 -1;28103 -2;30998 -2;34770 -2;37917 -2;37862 -1;38020 -1;43\
    656 -1;43679 -1;31640 -1;43858 -1;32460 -1;43918 -1;38388 -2;43969 -2;38654 -2;44030 -2;44049 \
    -1;44083 -1;44105 -1;44147 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12016 B14016.46;21966 B14016.96;23268 B14016.49;25115 B14016.80;30933 B14016.50;28103 B14016.9\
    7;30998 B14016.53;34770 B14016.82;37917 B14016.54;28103 B14016.98;30998 B14016.57;34770 B14016\
    .84;37917 B14016.58;37862 B14016.99;38020 B14016.61;43656 B14016.86;43679 B14016.62;31640 B140\
    16.117;43858 B14016.115;32460 B14016.88;43918 B14016.66;38388 B14016.101;43969 B14016.69;3865\
    4 B14016.90;44030 B14016.70;38388 B14016.102;43969 B14016.73;38654 B14016.92;44030 B14016.74;4\
    4049 B14016.138;44083 B14016.77;44105 B14016.137;44147 B14016.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-156247) 67108864, degreeTerms% "12013 1;12015 -\
    1;21972 -1;23272 -1;25118 -1;30935 -1;28103 -1;30998 -1;34770 -1;37917 -1;28119 -1;31010 -1;34\
    774 -1;37923 -1;37862 -1;38020 -1;43656 -1;43679 -1;31645 -1;43861 -1;32462 -1;43919 -1;38388 \
    -1;43969 -1;38654 -1;44030 -1;38394 -1;43971 -1;38660 -1;44032 -1;44049 -1;44083 -1;44105 -1;4\
    4147 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12015 B14016.131;21972 B14016.118;23272 B14016.51;25118 B14016.81;30935 B14016.52;28103 B\
      14016.97;30998 B14016.53;34770 B14016.82;37917 B14016.54;28119 B14016.105;31010 B14016.5\
      9;34774 B14016.85;37923 B14016.60;37862 B14016.99;38020 B14016.61;43656 B14016.86;43679 \
      B14016.62;31645 B14016.139;43861 B14016.116;32462 B14016.89;43919 B14016.68;38388 B14016\
      .101;43969 B14016.69;38654 B14016.90;44030 B14016.70;38394 B14016.107;43971 B14016.75;38\
      660 B14016.93;44032 B14016.76;44049 B14016.138;44083 B14016.77;44105 B14016.137;44147 B1\
      4016.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-156247) 67108864, degreeTerms% "12013 1;12015 -\
    1;21972 -1;23272 -1;25118 -1;30935 -1;28103 -1;30998 -1;34770 -1;37917 -1;28119 -1;31010 -1;34\
    774 -1;37923 -1;37862 -1;38020 -1;43656 -1;43679 -1;31645 -1;43861 -1;32462 -1;43919 -1;38388 \
    -1;43969 -1;38654 -1;44030 -1;38394 -1;43971 -1;38660 -1;44032 -1;44049 -1;44083 -1;44105 -1;4\
    4147 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-670895) 33554432, degreeTerms% "12013 1;12014 -\
    1;23216 -1;43748 -1;23589 -1;43833 -1;31640 -1;43858 -1;32460 -1;43918 -1;31645 -2;43861 -2;32\
    462 -2;43919 -2;38388 -2;43969 -2;38654 -2;44030 -2;38394 -1;43971 -1;38660 -1;44032 -1;44049 \
    -1;44083 -1;44105 -1;44147 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12014 B14016.46;23216 B14016.108;43748 B14016.63;23589 B14016.87;43833 B14016.64;31640 B1\
      4016.117;43858 B14016.115;32460 B14016.88;43918 B14016.66;31645 B14016.139;43861 B14016.\
      116;32462 B14016.89;43919 B14016.68;38388 B14016.101;43969 B14016.69;38654 B14016.90;440\
      30 B14016.70;31645 B14016.142;43861 B14016.136;32462 B14016.91;43919 B14016.72;38388 B14\
      016.102;43969 B14016.73;38654 B14016.92;44030 B14016.74;38394 B14016.107;43971 B14016.75\
      \x3b38660 B14016.93;44032 B14016.76;44049 B14016.138;44083 B14016.77;44105 B14016.137;44\
      147 B14016.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-413737) 67108864, degreeTerms% "03465 1;03466 \
    -1;12024 -1;13143 -1;13323 -1;14555 -1;13970 -2;14958 -2;15071 -2;15361 -2;15486 -1;15610 -1;1\
    5678 -1;15780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03466 B14016.2;12024 B14016.143;13143 B14016.144;13323 B14016.145;14555 B14016.146;13970 B1401\
    6.147;14958 B14016.148;15071 B14016.149;15361 B14016.150;13970 B14016.151;14958 B14016.152;150\
    71 B14016.153;15361 B14016.154;15486 B14016.155;15610 B14016.156;15678 B14016.157;15780 B14016\
    .158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-351673) 33554432, degreeTerms% "03465 1;03476 \
    -1;06912 -1;13143 -1;08199 -1;14555 -1;10827 -2;14958 -2;11733 -2;15361 -2;14210 -1;15610 -1;1\
    4467 -1;15780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03476 B14016.2;06912 B14016.159;08199 B14016.160;10827 B14016.161;11733 B14016.162;10827 B1401\
    6.163;11733 B14016.164;14210 B14016.165;14467 B14016.166;13143 B14016.144;14555 B14016.146;149\
    58 B14016.148;15361 B14016.150;14958 B14016.152;15361 B14016.154;15610 B14016.156;15780 B14016\
    .158"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-102599) 67108864, degreeTerms% "03465 1;03472 \
    -1;06995 -1;13323 -1;08199 -1;14555 -1;10918 -2;15071 -2;11733 -2;15361 -2;14283 -1;15678 -1;1\
    4467 -1;15780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03472 B14016.2;06995 B14016.167;08199 B14016.160;10918 B14016.168;11733 B14016.162;10918 B1401\
    6.169;11733 B14016.164;14283 B14016.170;14467 B14016.166;13323 B14016.145;14555 B14016.146;150\
    71 B14016.149;15361 B14016.150;15071 B14016.153;15361 B14016.154;15678 B14016.157;15780 B14016\
    .158"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-61441) 67108864, degreeTerms% "03465 1;03468 -\
    1;09077 -1;13970 -1;10827 -1;14958 -1;10918 -1;15071 -1;11733 -1;15361 -1;13444 -1;15486 -1;14\
    210 -1;15610 -1;14283 -1;15678 -1;14467 -1;15780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03468 B14016.171;09077 B14016.172;10827 B14016.161;10918 B14016.168;11733 B14016.162;13444 B14\
    016.173;14210 B14016.165;14283 B14016.170;14467 B14016.166;13970 B14016.147;14958 B14016.148;1\
    5071 B14016.149;15361 B14016.150;15486 B14016.155;15610 B14016.156;15678 B14016.157;15780 B140\
    16.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-61441) 67108864, degreeTerms% "03465 1;03468 -\
    1;09077 -1;13970 -1;10827 -1;14958 -1;10918 -1;15071 -1;11733 -1;15361 -1;13444 -1;15486 -1;14\
    210 -1;15610 -1;14283 -1;15678 -1;14467 -1;15780 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-394249) 67108864, degreeTerms% "12019 1;12024 \
    -1;21572 -1;23280 -1;23289 -1;30939 -1;23328 -2;31017 -2;31029 -2;37924 -2;31150 -1;38027 -1;3\
    8034 -1;43680 -1;43756 -1;43873 -1;43882 -1;44154 -1;43930 -2;44186 -2;44198 -2;44267 -2;4431\
    9 -1;44441 -1;44448 -1;44553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12024 B14016.174;21572 B14016.175;23280 B14016.176;23289 B14016.177;30939 B14016.178;23328 B14\
    016.179;31017 B14016.180;31029 B14016.181;37924 B14016.182;23328 B14016.183;31017 B14016.184;3\
    1029 B14016.185;37924 B14016.186;31150 B14016.187;38027 B14016.188;38034 B14016.189;43680 B140\
    16.190;43756 B14016.191;43873 B14016.192;43882 B14016.193;44154 B14016.194;43930 B14016.195;44\
    186 B14016.196;44198 B14016.197;44267 B14016.198;43930 B14016.199;44186 B14016.200;44198 B1401\
    6.201;44267 B14016.202;44319 B14016.203;44441 B14016.204;44448 B14016.205;44553 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14096


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1654551) 67108864, degreeTerms% "12019 1;12023 \
    -1;21989 -1;23280 -1;25339 -1;30939 -1;28201 -2;31017 -2;35177 -2;37924 -2;37873 -1;38027 -1;4\
    3658 -1;43680 -1;32437 -1;43873 -1;35487 -1;44154 -1;40923 -2;44186 -2;41522 -2;44267 -2;4436\
    9 -1;44441 -1;44498 -1;44553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12023 B14016.174;21989 B14016.207;23280 B14016.176;25339 B14016.208;30939 B14016.178;28201 B14\
    016.209;31017 B14016.180;35177 B14016.210;37924 B14016.182;28201 B14016.211;31017 B14016.184;3\
    5177 B14016.212;37924 B14016.186;37873 B14016.213;38027 B14016.188;43658 B14016.214;43680 B140\
    16.190;32437 B14016.215;43873 B14016.192;35487 B14016.216;44154 B14016.194;40923 B14016.217;44\
    186 B14016.196;41522 B14016.218;44267 B14016.198;40923 B14016.219;44186 B14016.200;41522 B1401\
    6.220;44267 B14016.202;44369 B14016.221;44441 B14016.204;44498 B14016.222;44553 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-10845) 67108864, degreeTerms% "12019 1;1202\
    2 -1;22017 -1;23289 -1;25339 -1;30939 -1;28250 -2;31029 -2;35177 -2;37924 -2;37882 -1;3803\
    4 -1;43658 -1;43680 -1;32463 -1;43882 -1;35487 -1;44154 -1;40942 -2;44198 -2;41522 -2;4426\
    7 -2;44376 -1;44448 -1;44498 -1;44553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12022 B14016.174;22017 B14016.223;23289 B14016.177;25339 B14016.208;30939 B14016.178;28250 B14\
    016.224;31029 B14016.181;35177 B14016.210;37924 B14016.182;28250 B14016.225;31029 B14016.185;3\
    5177 B14016.212;37924 B14016.186;37882 B14016.226;38034 B14016.189;43658 B14016.214;43680 B140\
    16.190;32463 B14016.227;43882 B14016.193;35487 B14016.216;44154 B14016.194;40942 B14016.228;44\
    198 B14016.197;41522 B14016.218;44267 B14016.198;40942 B14016.229;44198 B14016.201;41522 B1401\
    6.220;44267 B14016.202;44376 B14016.230;44448 B14016.205;44498 B14016.222;44553 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-432285) 67108864, degreeTerms% "12019 1;12021 -\
    1;22599 -1;23328 -1;28201 -1;31017 -1;28250 -1;31029 -1;35177 -1;37924 -1;30748 -1;31150 -1;37\
    873 -1;38027 -1;37882 -1;38034 -1;43658 -1;43680 -1;38389 -1;43930 -1;40923 -1;44186 -1;40942 \
    -1;44198 -1;41522 -1;44267 -1;44294 -1;44319 -1;44369 -1;44441 -1;44376 -1;44448 -1;44498 -1;4\
    4553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12021 B14016.231;22599 B14016.232;23328 B14016.179;28201 B14016.209;31017 B14016.180;28250 B14\
    016.224;31029 B14016.181;35177 B14016.210;37924 B14016.182;30748 B14016.233;31150 B14016.187;3\
    7873 B14016.213;38027 B14016.188;37882 B14016.226;38034 B14016.189;43658 B14016.214;43680 B140\
    16.190;38389 B14016.234;43930 B14016.195;40923 B14016.217;44186 B14016.196;40942 B14016.228;44\
    198 B14016.197;41522 B14016.218;44267 B14016.198;44294 B14016.235;44319 B14016.203;44369 B1401\
    6.221;44441 B14016.204;44376 B14016.230;44448 B14016.205;44498 B14016.222;44553 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-432285) 67108864, degreeTerms% "12019 1;12021 -\
    1;22599 -1;23328 -1;28201 -1;31017 -1;28250 -1;31029 -1;35177 -1;37924 -1;30748 -1;31150 -1;37\
    873 -1;38027 -1;37882 -1;38034 -1;43658 -1;43680 -1;38389 -1;43930 -1;40923 -1;44186 -1;40942 \
    -1;44198 -1;41522 -1;44267 -1;44294 -1;44319 -1;44369 -1;44441 -1;44376 -1;44448 -1;44498 -1;4\
    4553 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-848249) 67108864, degreeTerms% "12019 1;12020 -\
    1;30887 -1;43756 -1;32437 -1;43873 -1;32463 -1;43882 -1;35487 -1;44154 -1;38389 -2;43930 -2;40\
    923 -2;44186 -2;40942 -2;44198 -2;41522 -2;44267 -2;44294 -1;44319 -1;44369 -1;44441 -1;44376 \
    -1;44448 -1;44498 -1;44553 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12020 B14016.174;30887 B14016.236;43756 B14016.191;32437 B14016.215;43873 B14016.192;32463 B14\
    016.227;43882 B14016.193;35487 B14016.216;44154 B14016.194;38389 B14016.234;43930 B14016.195;4\
    0923 B14016.217;44186 B14016.196;40942 B14016.228;44198 B14016.197;41522 B14016.218;44267 B140\
    16.198;38389 B14016.237;43930 B14016.199;40923 B14016.219;44186 B14016.200;40942 B14016.229;44\
    198 B14016.201;41522 B14016.220;44267 B14016.202;44294 B14016.235;44319 B14016.203;44369 B1401\
    6.221;44441 B14016.204;44376 B14016.230;44448 B14016.205;44498 B14016.222;44553 B14016.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03481 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-122201) 33554432, degreeTerms% "03481 1;03482 -\
    1;12029 -1;13168 -2;14571 -1;13976 -2;14998 -4;15373 -2;15492 -1;15622 -2;15785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03482 B14016.2;12029 B14016.143;13168 B14016.144;13168 B14016.145;14571 B14016.146;13976 B1401\
    6.147;14998 B14016.148;14998 B14016.238;15373 B14016.150;13976 B14016.151;14998 B14016.152;149\
    98 B14016.239;15373 B14016.154;15492 B14016.155;15622 B14016.156;15622 B14016.157;15785 B14016\
    .158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03481 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-745003) 67108864, degreeTerms% "03481 1;03488 -\
    1;06931 -1;13168 -1;08210 -1;14571 -1;10867 -2;14998 -2;11739 -2;15373 -2;14223 -1;15622 -1;14\
    472 -1;15785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03488 B14016.240;06931 B14016.159;08210 B14016.160;10867 B14016.161;11739 B14016.162;10867 B14\
    016.163;11739 B14016.164;14223 B14016.165;14472 B14016.166;13168 B14016.144;14571 B14016.146;1\
    4998 B14016.148;15373 B14016.150;14998 B14016.152;15373 B14016.154;15622 B14016.156;15785 B140\
    16.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-745003) 67108864, degreeTerms% "03481 1;03488 -\
    1;06931 -1;13168 -1;08210 -1;14571 -1;10867 -2;14998 -2;11739 -2;15373 -2;14223 -1;15622 -1;14\
    472 -1;15785 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03481 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-751521) 33554432, degreeTerms% "03481 1;03484 -\
    1;09084 -1;13976 -1;10867 -2;14998 -2;11739 -1;15373 -1;13450 -1;15492 -1;14223 -2;15622 -2;14\
    472 -1;15785 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03484 B14016.171;09084 B14016.172;10867 B14016.161;10867 B14016.241;11739 B14016.162;13450 B14\
    016.173;14223 B14016.165;14223 B14016.170;14472 B14016.166;13976 B14016.147;14998 B14016.148;1\
    4998 B14016.238;15373 B14016.150;15492 B14016.155;15622 B14016.156;15622 B14016.157;15785 B140\
    16.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-751521) 33554432, degreeTerms% "03481 1;03484 -\
    1;09084 -1;13976 -1;10867 -2;14998 -2;11739 -1;15373 -1;13450 -1;15492 -1;14223 -2;15622 -2;14\
    472 -1;15785 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-124403) 67108864, degreeTerms% "12025 1;12029 \
    -1;21573 -1;23281 -2;30940 -1;23329 -2;31018 -4;37925 -2;31151 -1;38028 -2;43681 -1;43757 -1;4\
    3874 -2;44155 -1;43931 -2;44187 -4;44268 -2;44320 -1;44442 -2;44554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12029 B14016.174;21573 B14016.175;23281 B14016.176;23281 B14016.177;30940 B14016.178;23329 B14\
    016.179;31018 B14016.180;31018 B14016.181;37925 B14016.182;23329 B14016.183;31018 B14016.184;3\
    1018 B14016.185;37925 B14016.186;31151 B14016.187;38028 B14016.188;38028 B14016.189;43681 B140\
    16.190;43757 B14016.191;43874 B14016.192;43874 B14016.193;44155 B14016.194;43931 B14016.195;44\
    187 B14016.196;44187 B14016.197;44268 B14016.198;43931 B14016.199;44187 B14016.200;44187 B1401\
    6.201;44268 B14016.202;44320 B14016.203;44442 B14016.204;44442 B14016.205;44554 B14016.206"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-281683) 33554432, degreeTerms% "12025 1;12028 \
    -1;21993 -1;23281 -1;25342 -1;30940 -1;28208 -2;31018 -2;35179 -2;37925 -2;37874 -1;38028 -1;4\
    3659 -1;43681 -1;32442 -1;43874 -1;35489 -1;44155 -1;40929 -2;44187 -2;41524 -2;44268 -2;4437\
    0 -1;44442 -1;44499 -1;44554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12028 B14016.242;21993 B14016.207;23281 B14016.176;25342 B14016.208;30940 B14016.178;28208 B14\
    016.209;31018 B14016.180;35179 B14016.210;37925 B14016.182;28208 B14016.211;31018 B14016.184;3\
    5179 B14016.212;37925 B14016.186;37874 B14016.213;38028 B14016.188;43659 B14016.214;43681 B140\
    16.190;32442 B14016.215;43874 B14016.192;35489 B14016.216;44155 B14016.194;40929 B14016.217;44\
    187 B14016.196;41524 B14016.218;44268 B14016.198;40929 B14016.219;44187 B14016.200;41524 B1401\
    6.220;44268 B14016.202;44370 B14016.221;44442 B14016.204;44499 B14016.222;44554 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-281683) 33554432, degreeTerms% "12025 1;12028 \
    -1;21993 -1;23281 -1;25342 -1;30940 -1;28208 -2;31018 -2;35179 -2;37925 -2;37874 -1;38028 -1;4\
    3659 -1;43681 -1;32442 -1;43874 -1;35489 -1;44155 -1;40929 -2;44187 -2;41524 -2;44268 -2;4437\
    0 -1;44442 -1;44499 -1;44554 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-271105) 67108864, degreeTerms% "12025 1;12027 \
    -1;22600 -1;23329 -1;28208 -2;31018 -2;35179 -1;37925 -1;30749 -1;31151 -1;37874 -2;38028 -2;4\
    3659 -1;43681 -1;38391 -1;43931 -1;40929 -2;44187 -2;41524 -1;44268 -1;44295 -1;44320 -1;4437\
    0 -2;44442 -2;44499 -1;44554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12027 B14016.231;22600 B14016.232;23329 B14016.179;28208 B14016.209;31018 B14016.180;28208 B14\
    016.224;31018 B14016.181;35179 B14016.210;37925 B14016.182;30749 B14016.233;31151 B14016.187;3\
    7874 B14016.213;38028 B14016.188;37874 B14016.226;38028 B14016.189;43659 B14016.214;43681 B140\
    16.190;38391 B14016.234;43931 B14016.195;40929 B14016.217;44187 B14016.196;40929 B14016.243;44\
    187 B14016.197;41524 B14016.218;44268 B14016.198;44295 B14016.235;44320 B14016.203;44370 B1401\
    6.221;44442 B14016.204;44370 B14016.230;44442 B14016.205;44499 B14016.222;44554 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-271105) 67108864, degreeTerms% "12025 1;12027 \
    -1;22600 -1;23329 -1;28208 -2;31018 -2;35179 -1;37925 -1;30749 -1;31151 -1;37874 -2;38028 -2;4\
    3659 -1;43681 -1;38391 -1;43931 -1;40929 -2;44187 -2;41524 -1;44268 -1;44295 -1;44320 -1;4437\
    0 -2;44442 -2;44499 -1;44554 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3999809) 67108864, degreeTerms% "12025 1;1\
    2026 -1;30888 -1;43757 -1;32442 -2;43874 -2;35489 -1;44155 -1;38391 -2;43931 -2;40929 -4;4\
    4187 -4;41524 -2;44268 -2;44295 -1;44320 -1;44370 -2;44442 -2;44499 -1;44554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12026 B14016.174;30888 B14016.236;43757 B14016.191;32442 B14016.215;43874 B14016.192;32442 B14\
    016.227;43874 B14016.193;35489 B14016.216;44155 B14016.194;38391 B14016.234;43931 B14016.195;4\
    0929 B14016.217;44187 B14016.196;40929 B14016.243;44187 B14016.197;41524 B14016.218;44268 B140\
    16.198;38391 B14016.237;43931 B14016.199;40929 B14016.219;44187 B14016.200;40929 B14016.244;44\
    187 B14016.201;41524 B14016.220;44268 B14016.202;44295 B14016.235;44320 B14016.203;44370 B1401\
    6.221;44442 B14016.204;44370 B14016.230;44442 B14016.205;44499 B14016.222;44554 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14112


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1053) 8388608, degreeTerms% "12030 1;12035 -1;21\
    574 -1;23283 -1;23291 -1;30942 -1;23331 -2;31020 -2;31031 -2;37927 -2;31153 -1;38029 -1;38036 \
    -1;43682 -1;43750 -1;43875 -1;43883 -1;44156 -1;43932 -2;44188 -2;44199 -2;44269 -2;44321 -1;4\
    4443 -1;44449 -1;44555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12035 B14016.174;21574 B14016.175;23283 B14016.176;23291 B14016.177;30942 B14016.178;23331 B14\
    016.179;31020 B14016.180;31031 B14016.181;37927 B14016.182;23331 B14016.183;31020 B14016.184;3\
    1031 B14016.185;37927 B14016.186;31153 B14016.187;38029 B14016.188;38036 B14016.189;43682 B140\
    16.190;43750 B14016.191;43875 B14016.192;43883 B14016.193;44156 B14016.194;43932 B14016.195;44\
    188 B14016.196;44199 B14016.197;44269 B14016.198;43932 B14016.199;44188 B14016.200;44199 B1401\
    6.201;44269 B14016.202;44321 B14016.203;44443 B14016.204;44449 B14016.205;44555 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-622685) 33554432, degreeTerms% "12030 1;12034 -\
    1;21994 -1;23283 -1;25345 -1;30942 -1;28209 -2;31020 -2;35182 -2;37927 -2;37875 -1;38029 -1;43\
    660 -1;43682 -1;32439 -1;43875 -1;35491 -1;44156 -1;40931 -2;44188 -2;41529 -2;44269 -2;44371 \
    -1;44443 -1;44500 -1;44555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12034 B14016.174;21994 B14016.207;23283 B14016.176;25345 B14016.208;30942 B14016.178;28209 B14\
    016.209;31020 B14016.180;35182 B14016.210;37927 B14016.182;28209 B14016.211;31020 B14016.184;3\
    5182 B14016.212;37927 B14016.186;37875 B14016.213;38029 B14016.188;43660 B14016.214;43682 B140\
    16.190;32439 B14016.215;43875 B14016.192;35491 B14016.216;44156 B14016.194;40931 B14016.217;44\
    188 B14016.196;41529 B14016.218;44269 B14016.198;40931 B14016.219;44188 B14016.200;41529 B1401\
    6.220;44269 B14016.202;44371 B14016.221;44443 B14016.204;44500 B14016.222;44555 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-122121) 4194304, degreeTerms% "12030 1;1203\
    3 -1;22018 -1;23291 -1;25345 -1;30942 -1;28251 -2;31031 -2;35182 -2;37927 -2;37883 -1;3803\
    6 -1;43660 -1;43682 -1;32453 -1;43883 -1;35491 -1;44156 -1;40947 -2;44199 -2;41529 -2;4426\
    9 -2;44377 -1;44449 -1;44500 -1;44555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12033 B14016.174;22018 B14016.223;23291 B14016.177;25345 B14016.208;30942 B14016.178;28251 B14\
    016.224;31031 B14016.181;35182 B14016.210;37927 B14016.182;28251 B14016.225;31031 B14016.185;3\
    5182 B14016.212;37927 B14016.186;37883 B14016.226;38036 B14016.189;43660 B14016.214;43682 B140\
    16.190;32453 B14016.227;43883 B14016.193;35491 B14016.216;44156 B14016.194;40947 B14016.228;44\
    199 B14016.197;41529 B14016.218;44269 B14016.198;40947 B14016.229;44199 B14016.201;41529 B1401\
    6.220;44269 B14016.202;44377 B14016.230;44449 B14016.205;44500 B14016.222;44555 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-550259) 67108864, degreeTerms% "12030 1;12032 -\
    1;22601 -1;23331 -1;28209 -1;31020 -1;28251 -1;31031 -1;35182 -1;37927 -1;30750 -1;31153 -1;37\
    875 -1;38029 -1;37883 -1;38036 -1;43660 -1;43682 -1;38380 -1;43932 -1;40931 -1;44188 -1;40947 \
    -1;44199 -1;41529 -1;44269 -1;44296 -1;44321 -1;44371 -1;44443 -1;44377 -1;44449 -1;44500 -1;4\
    4555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12032 B14016.231;22601 B14016.232;23331 B14016.179;28209 B14016.209;31020 B14016.180;28251 B14\
    016.224;31031 B14016.181;35182 B14016.210;37927 B14016.182;30750 B14016.233;31153 B14016.187;3\
    7875 B14016.213;38029 B14016.188;37883 B14016.226;38036 B14016.189;43660 B14016.214;43682 B140\
    16.190;38380 B14016.234;43932 B14016.195;40931 B14016.217;44188 B14016.196;40947 B14016.228;44\
    199 B14016.197;41529 B14016.218;44269 B14016.198;44296 B14016.235;44321 B14016.203;44371 B1401\
    6.221;44443 B14016.204;44377 B14016.230;44449 B14016.205;44500 B14016.222;44555 B14016.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-550259) 67108864, degreeTerms% "12030 1;12032 -\
    1;22601 -1;23331 -1;28209 -1;31020 -1;28251 -1;31031 -1;35182 -1;37927 -1;30750 -1;31153 -1;37\
    875 -1;38029 -1;37883 -1;38036 -1;43660 -1;43682 -1;38380 -1;43932 -1;40931 -1;44188 -1;40947 \
    -1;44199 -1;41529 -1;44269 -1;44296 -1;44321 -1;44371 -1;44443 -1;44377 -1;44449 -1;44500 -1;4\
    4555 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1536169) 33554432, degreeTerms% "12030 1;12031 \
    -1;30869 -1;43750 -1;32439 -1;43875 -1;32453 -1;43883 -1;35491 -1;44156 -1;38380 -2;43932 -2;4\
    0931 -2;44188 -2;40947 -2;44199 -2;41529 -2;44269 -2;44296 -1;44321 -1;44371 -1;44443 -1;4437\
    7 -1;44449 -1;44500 -1;44555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12031 B14016.174;30869 B14016.236;43750 B14016.191;32439 B14016.215;43875 B14016.192;32453 B14\
    016.227;43883 B14016.193;35491 B14016.216;44156 B14016.194;38380 B14016.234;43932 B14016.195;4\
    0931 B14016.217;44188 B14016.196;40947 B14016.228;44199 B14016.197;41529 B14016.218;44269 B140\
    16.198;38380 B14016.237;43932 B14016.199;40931 B14016.219;44188 B14016.200;40947 B14016.229;44\
    199 B14016.201;41529 B14016.220;44269 B14016.202;44296 B14016.235;44321 B14016.203;44371 B1401\
    6.221;44443 B14016.204;44377 B14016.230;44449 B14016.205;44500 B14016.222;44555 B14016.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-398877) 67108864, degreeTerms% "03308 1;03309 -\
    1;12041 -1;13149 -1;13212 -1;14545 -1;13990 -2;14901 -2;14922 -2;15273 -2;15435 -1;15528 -1;15\
    541 -1;15717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03309 B14016.2;12041 B14016.143;13149 B14016.144;13212 B14016.145;14545 B14016.146;13990 B1401\
    6.147;14901 B14016.245;14922 B14016.149;15273 B14016.150;13990 B14016.151;14901 B14016.246;149\
    22 B14016.153;15273 B14016.154;15435 B14016.155;15528 B14016.156;15541 B14016.157;15717 B14016\
    .158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-63815) 16777216, degreeTerms% "03308 1;0331\
    9 -1;06826 -1;13149 -1;08149 -1;14545 -1;10753 -2;14901 -2;11625 -2;15273 -2;14071 -1;1552\
    8 -1;14410 -1;15717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03319 B14016.2;06826 B14016.159;08149 B14016.160;10753 B14016.247;11625 B14016.162;10753 B1401\
    6.248;11625 B14016.164;14071 B14016.165;14410 B14016.166;13149 B14016.144;14545 B14016.146;149\
    01 B14016.245;15273 B14016.150;14901 B14016.246;15273 B14016.154;15528 B14016.156;15717 B14016\
    .158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-76569) 33554432, degreeTerms% "03308 1;0331\
    5 -1;06845 -1;13212 -1;08149 -1;14545 -1;10774 -2;14922 -2;11625 -2;15273 -2;14084 -1;1554\
    1 -1;14410 -1;15717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03315 B14016.2;06845 B14016.167;08149 B14016.160;10774 B14016.168;11625 B14016.162;10774 B1401\
    6.169;11625 B14016.164;14084 B14016.170;14410 B14016.166;13212 B14016.145;14545 B14016.146;149\
    22 B14016.149;15273 B14016.150;14922 B14016.153;15273 B14016.154;15541 B14016.157;15717 B14016\
    .158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-219009) 67108864, degreeTerms% "03308 1;03311 -\
    1;09043 -1;13990 -1;10753 -1;14901 -1;10774 -1;14922 -1;11625 -1;15273 -1;13402 -1;15435 -1;14\
    071 -1;15528 -1;14084 -1;15541 -1;14410 -1;15717 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03311 B14016.171;09043 B14016.172;10753 B14016.247;10774 B14016.168;11625 B14016.162;13402 B14\
    016.173;14071 B14016.165;14084 B14016.170;14410 B14016.166;13990 B14016.147;14901 B14016.245;1\
    4922 B14016.149;15273 B14016.150;15435 B14016.155;15528 B14016.156;15541 B14016.157;15717 B140\
    16.158"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-219009) 67108864, degreeTerms% "03308 1;03311 \
    -1;09043 -1;13990 -1;10753 -1;14901 -1;10774 -1;14922 -1;11625 -1;15273 -1;13402 -1;15435 -1;1\
    4071 -1;15528 -1;14084 -1;15541 -1;14410 -1;15717 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3491) 8388608, degreeTerms% "12036 1;1204\
    1 -1;21575 -1;23284 -1;23292 -1;30943 -1;23336 -2;31022 -2;31033 -2;37928 -2;31158 -1;3803\
    1 -1;38038 -1;43683 -1;43759 -1;43878 -1;43886 -1;44160 -1;43938 -2;44193 -2;44203 -2;4427\
    0 -2;44327 -1;44444 -1;44450 -1;44556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12041 B14016.174;21575 B14016.175;23284 B14016.176;23292 B14016.177;30943 B14016.178;23336 B14\
    016.179;31022 B14016.180;31033 B14016.181;37928 B14016.182;23336 B14016.183;31022 B14016.184;3\
    1033 B14016.185;37928 B14016.186;31158 B14016.187;38031 B14016.188;38038 B14016.189;43683 B140\
    16.190;43759 B14016.191;43878 B14016.192;43886 B14016.193;44160 B14016.194;43938 B14016.195;44\
    193 B14016.196;44203 B14016.197;44270 B14016.198;43938 B14016.199;44193 B14016.200;44203 B1401\
    6.201;44270 B14016.202;44327 B14016.203;44444 B14016.204;44450 B14016.205;44556 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-509913) 67108864, degreeTerms% "12036 1;12040 \
    -1;21990 -1;23284 -1;25334 -1;30943 -1;28202 -2;31022 -2;35165 -2;37928 -2;37877 -1;38031 -1;4\
    3661 -1;43683 -1;32420 -1;43878 -1;35476 -1;44160 -1;40914 -2;44193 -2;41494 -2;44270 -2;4437\
    2 -1;44444 -1;44501 -1;44556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12040 B14016.174;21990 B14016.207;23284 B14016.176;25334 B14016.208;30943 B14016.178;28202 B14\
    016.209;31022 B14016.180;35165 B14016.210;37928 B14016.182;28202 B14016.211;31022 B14016.184;3\
    5165 B14016.212;37928 B14016.186;37877 B14016.213;38031 B14016.188;43661 B14016.214;43683 B140\
    16.190;32420 B14016.215;43878 B14016.192;35476 B14016.216;44160 B14016.194;40914 B14016.249;44\
    193 B14016.196;41494 B14016.218;44270 B14016.198;40914 B14016.250;44193 B14016.200;41494 B1401\
    6.220;44270 B14016.202;44372 B14016.221;44444 B14016.204;44501 B14016.222;44556 B14016.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-113181) 16777216, degreeTerms% "12036 1;12039 \
    -1;22000 -1;23292 -1;25334 -1;30943 -1;28217 -2;31033 -2;35165 -2;37928 -2;37885 -1;38038 -1;4\
    3661 -1;43683 -1;32425 -1;43886 -1;35476 -1;44160 -1;40917 -2;44203 -2;41494 -2;44270 -2;4437\
    8 -1;44450 -1;44501 -1;44556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12039 B14016.174;22000 B14016.223;23292 B14016.177;25334 B14016.208;30943 B14016.178;28217 B14\
    016.224;31033 B14016.181;35165 B14016.210;37928 B14016.182;28217 B14016.225;31033 B14016.185;3\
    5165 B14016.212;37928 B14016.186;37885 B14016.226;38038 B14016.189;43661 B14016.214;43683 B140\
    16.190;32425 B14016.227;43886 B14016.193;35476 B14016.216;44160 B14016.194;40917 B14016.228;44\
    203 B14016.197;41494 B14016.218;44270 B14016.198;40917 B14016.229;44203 B14016.201;41494 B1401\
    6.220;44270 B14016.202;44378 B14016.230;44450 B14016.205;44501 B14016.222;44556 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-120527) 67108864, degreeTerms% "12036 1;12\
    038 -1;22602 -1;23336 -1;28202 -1;31022 -1;28217 -1;31033 -1;35165 -1;37928 -1;30755 -1;31\
    158 -1;37877 -1;38031 -1;37885 -1;38038 -1;43661 -1;43683 -1;38387 -1;43938 -1;40914 -1;44\
    193 -1;40917 -1;44203 -1;41494 -1;44270 -1;44302 -1;44327 -1;44372 -1;44444 -1;44378 -1;44\
    450 -1;44501 -1;44556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12038 B14016.231;22602 B14016.232;23336 B14016.179;28202 B14016.209;31022 B14016.180;28217 B14\
    016.224;31033 B14016.181;35165 B14016.210;37928 B14016.182;30755 B14016.233;31158 B14016.187;3\
    7877 B14016.213;38031 B14016.188;37885 B14016.226;38038 B14016.189;43661 B14016.214;43683 B140\
    16.190;38387 B14016.234;43938 B14016.195;40914 B14016.249;44193 B14016.196;40917 B14016.228;44\
    203 B14016.197;41494 B14016.218;44270 B14016.198;44302 B14016.235;44327 B14016.203;44372 B1401\
    6.221;44444 B14016.204;44378 B14016.230;44450 B14016.205;44501 B14016.222;44556 B14016.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-120527) 67108864, degreeTerms% "12036 1;12\
    038 -1;22602 -1;23336 -1;28202 -1;31022 -1;28217 -1;31033 -1;35165 -1;37928 -1;30755 -1;31\
    158 -1;37877 -1;38031 -1;37885 -1;38038 -1;43661 -1;43683 -1;38387 -1;43938 -1;40914 -1;44\
    193 -1;40917 -1;44203 -1;41494 -1;44270 -1;44302 -1;44327 -1;44372 -1;44444 -1;44378 -1;44\
    450 -1;44501 -1;44556 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14128


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-152509) 67108864, degreeTerms% "12036 1;12037 -\
    1;30878 -1;43759 -1;32420 -1;43878 -1;32425 -1;43886 -1;35476 -1;44160 -1;38387 -2;43938 -2;40\
    914 -2;44193 -2;40917 -2;44203 -2;41494 -2;44270 -2;44302 -1;44327 -1;44372 -1;44444 -1;44378 \
    -1;44450 -1;44501 -1;44556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12037 B14016.174;30878 B14016.236;43759 B14016.191;32420 B14016.215;43878 B14016.192;32425 B14\
    016.227;43886 B14016.193;35476 B14016.216;44160 B14016.194;38387 B14016.234;43938 B14016.195;4\
    0914 B14016.249;44193 B14016.196;40917 B14016.228;44203 B14016.197;41494 B14016.218;44270 B140\
    16.198;38387 B14016.237;43938 B14016.199;40914 B14016.250;44193 B14016.200;40917 B14016.229;44\
    203 B14016.201;41494 B14016.220;44270 B14016.202;44302 B14016.235;44327 B14016.203;44372 B1401\
    6.221;44444 B14016.204;44378 B14016.230;44450 B14016.205;44501 B14016.222;44556 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-284331) 16777216, degreeTerms% "03373 1;03374 -\
    1;12048 -1;13156 -1;13336 -1;14560 -1;13858 -1;14895 -1;15052 -1;15302 -1;13997 -1;14970 -1;15\
    078 -1;15367 -1;15465 -1;15577 -1;15646 -1;15750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03374 B14016.2;12048 B14016.143;13156 B14016.144;13336 B14016.145;14560 B14016.251;13858 B1401\
    6.147;14895 B14016.148;15052 B14016.149;15302 B14016.150;13997 B14016.151;14970 B14016.152;150\
    78 B14016.153;15367 B14016.252;15465 B14016.155;15577 B14016.156;15646 B14016.157;15750 B14016\
    .158"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-322397) 67108864, degreeTerms% "03373 1;03388 -\
    1;06870 -1;13156 -1;08170 -1;14560 -1;10747 -1;14895 -1;11650 -1;15302 -1;10801 -1;14970 -1;11\
    694 -1;15367 -1;14123 -1;15577 -1;14432 -1;15750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03388 B14016.2;06870 B14016.159;08170 B14016.160;10747 B14016.161;11650 B14016.162;10801 B1401\
    6.163;11694 B14016.164;14123 B14016.165;14432 B14016.166;13156 B14016.144;14560 B14016.251;148\
    95 B14016.148;15302 B14016.150;14970 B14016.152;15367 B14016.252;15577 B14016.156;15750 B14016\
    .158"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-404323) 33554432, degreeTerms% "03373 1;03383 -\
    1;06981 -1;13336 -1;08170 -1;14560 -1;10885 -1;15052 -1;11650 -1;15302 -1;10899 -1;15078 -1;11\
    694 -1;15367 -1;14255 -1;15646 -1;14432 -1;15750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03383 B14016.2;06981 B14016.167;08170 B14016.160;10885 B14016.168;11650 B14016.162;10899 B1401\
    6.169;11694 B14016.164;14255 B14016.170;14432 B14016.166;13336 B14016.145;14560 B14016.251;150\
    52 B14016.149;15302 B14016.150;15078 B14016.153;15367 B14016.252;15646 B14016.157;15750 B14016\
    .158"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1217575) 67108864, degreeTerms% "03373 1;03379 \
    -1;08951 -1;13858 -1;10747 -1;14895 -1;10885 -1;15052 -1;11650 -1;15302 -1;13427 -1;15465 -1;1\
    4123 -1;15577 -1;14255 -1;15646 -1;14432 -1;15750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03379 B14016.2;08951 B14016.172;10747 B14016.161;10885 B14016.168;11650 B14016.162;13427 B1401\
    6.173;14123 B14016.165;14255 B14016.170;14432 B14016.166;13858 B14016.147;14895 B14016.148;150\
    52 B14016.149;15302 B14016.150;15465 B14016.155;15577 B14016.156;15646 B14016.157;15750 B14016\
    .158"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-731059) 67108864, degreeTerms% "03373 1;03376 -\
    1;09057 -1;13997 -1;10801 -1;14970 -1;10899 -1;15078 -1;11694 -1;15367 -1;13427 -1;15465 -1;14\
    123 -1;15577 -1;14255 -1;15646 -1;14432 -1;15750 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03376 B14016.2;09057 B14016.253;10801 B14016.163;10899 B14016.169;11694 B14016.164;13427 B1401\
    6.173;14123 B14016.165;14255 B14016.170;14432 B14016.166;13997 B14016.151;14970 B14016.152;150\
    78 B14016.153;15367 B14016.252;15465 B14016.155;15577 B14016.156;15646 B14016.157;15750 B14016\
    .158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-795901) 33554432, degreeTerms% "12042 1;12048 -\
    1;21576 -1;23285 -1;23295 -1;30944 -1;23332 -1;31021 -1;31036 -1;37929 -1;23337 -1;31023 -1;31\
    039 -1;37931 -1;31155 -1;38030 -1;38041 -1;43684 -1;43760 -1;43879 -1;43888 -1;44161 -1;43935 \
    -1;44192 -1;44205 -1;44271 -1;43939 -1;44194 -1;44207 -1;44272 -1;44325 -1;44445 -1;44452 -1;4\
    4557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12048 B14016.174;21576 B14016.175;23285 B14016.176;23295 B14016.177;30944 B14016.178;23332 B14\
    016.179;31021 B14016.180;31036 B14016.181;37929 B14016.182;23337 B14016.183;31023 B14016.184;3\
    1039 B14016.185;37931 B14016.186;31155 B14016.187;38030 B14016.188;38041 B14016.189;43684 B140\
    16.190;43760 B14016.191;43879 B14016.192;43888 B14016.193;44161 B14016.194;43935 B14016.195;44\
    192 B14016.196;44205 B14016.197;44271 B14016.198;43939 B14016.199;44194 B14016.200;44207 B1401\
    6.201;44272 B14016.202;44325 B14016.203;44445 B14016.204;44452 B14016.205;44557 B14016.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (51731) 67108864, degreeTerms% "12042 1;1204\
    7 -1;21991 -1;23285 -1;25340 -1;30944 -1;28191 -1;31021 -1;35170 -1;37929 -1;28203 -1;3102\
    3 -1;35178 -1;37931 -1;37876 -1;38030 -1;43662 -1;43684 -1;32429 -1;43879 -1;35481 -1;4416\
    1 -1;40913 -1;44192 -1;41502 -1;44271 -1;40925 -1;44194 -1;41523 -1;44272 -1;44373 -1;4444\
    5 -1;44502 -1;44557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12047 B14016.174;21991 B14016.207;23285 B14016.176;25340 B14016.208;30944 B14016.178;28191 B14\
    016.209;31021 B14016.180;35170 B14016.210;37929 B14016.182;28203 B14016.211;31023 B14016.184;3\
    5178 B14016.212;37931 B14016.186;37876 B14016.213;38030 B14016.188;43662 B14016.214;43684 B140\
    16.190;32429 B14016.215;43879 B14016.192;35481 B14016.216;44161 B14016.194;40913 B14016.217;44\
    192 B14016.196;41502 B14016.218;44271 B14016.198;40925 B14016.219;44194 B14016.200;41523 B1401\
    6.220;44272 B14016.202;44373 B14016.221;44445 B14016.204;44502 B14016.222;44557 B14016.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-164939) 16777216, degreeTerms% "12042 1;12046 -\
    1;22019 -1;23295 -1;25340 -1;30944 -1;28238 -1;31036 -1;35170 -1;37929 -1;28252 -1;31039 -1;35\
    178 -1;37931 -1;37888 -1;38041 -1;43662 -1;43684 -1;32461 -1;43888 -1;35481 -1;44161 -1;40939 \
    -1;44205 -1;41502 -1;44271 -1;40943 -1;44207 -1;41523 -1;44272 -1;44380 -1;44452 -1;44502 -1;4\
    4557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12046 B14016.174;22019 B14016.223;23295 B14016.177;25340 B14016.208;30944 B14016.178;28238 B14\
    016.224;31036 B14016.181;35170 B14016.210;37929 B14016.182;28252 B14016.225;31039 B14016.185;3\
    5178 B14016.212;37931 B14016.186;37888 B14016.226;38041 B14016.189;43662 B14016.214;43684 B140\
    16.190;32461 B14016.227;43888 B14016.193;35481 B14016.216;44161 B14016.194;40939 B14016.228;44\
    205 B14016.197;41502 B14016.218;44271 B14016.198;40943 B14016.229;44207 B14016.201;41523 B1401\
    6.220;44272 B14016.202;44380 B14016.230;44452 B14016.205;44502 B14016.222;44557 B14016.206"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (233461) 67108864, degreeTerms% "12042 1;1204\
    5 -1;22582 -1;23332 -1;28191 -1;31021 -1;28238 -1;31036 -1;35170 -1;37929 -1;30752 -1;3115\
    5 -1;37876 -1;38030 -1;37888 -1;38041 -1;43662 -1;43684 -1;38360 -1;43935 -1;40913 -1;4419\
    2 -1;40939 -1;44205 -1;41502 -1;44271 -1;44300 -1;44325 -1;44373 -1;44445 -1;44380 -1;4445\
    2 -1;44502 -1;44557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12045 B14016.174;22582 B14016.232;23332 B14016.179;28191 B14016.209;31021 B14016.180;28238 B14\
    016.224;31036 B14016.181;35170 B14016.210;37929 B14016.182;30752 B14016.233;31155 B14016.187;3\
    7876 B14016.213;38030 B14016.188;37888 B14016.226;38041 B14016.189;43662 B14016.214;43684 B140\
    16.190;38360 B14016.234;43935 B14016.195;40913 B14016.217;44192 B14016.196;40939 B14016.228;44\
    205 B14016.197;41502 B14016.218;44271 B14016.198;44300 B14016.235;44325 B14016.203;44373 B1401\
    6.221;44445 B14016.204;44380 B14016.230;44452 B14016.205;44502 B14016.222;44557 B14016.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-772355) 33554432, degreeTerms% "12042 1;12\
    044 -1;22603 -1;23337 -1;28203 -1;31023 -1;28252 -1;31039 -1;35178 -1;37931 -1;30752 -1;31\
    155 -1;37876 -1;38030 -1;37888 -1;38041 -1;43662 -1;43684 -1;38390 -1;43939 -1;40925 -1;44\
    194 -1;40943 -1;44207 -1;41523 -1;44272 -1;44300 -1;44325 -1;44373 -1;44445 -1;44380 -1;44\
    452 -1;44502 -1;44557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12044 B14016.174;22603 B14016.254;23337 B14016.183;28203 B14016.211;31023 B14016.184;28252 B14\
    016.225;31039 B14016.185;35178 B14016.212;37931 B14016.186;30752 B14016.233;31155 B14016.187;3\
    7876 B14016.213;38030 B14016.188;37888 B14016.226;38041 B14016.189;43662 B14016.214;43684 B140\
    16.190;38390 B14016.237;43939 B14016.199;40925 B14016.219;44194 B14016.200;40943 B14016.229;44\
    207 B14016.201;41523 B14016.220;44272 B14016.202;44300 B14016.235;44325 B14016.203;44373 B1401\
    6.221;44445 B14016.204;44380 B14016.230;44452 B14016.205;44502 B14016.222;44557 B14016.206"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-9873) 16777216, degreeTerms% "12042 1;1204\
    3 -1;30882 -1;43760 -1;32429 -1;43879 -1;32461 -1;43888 -1;35481 -1;44161 -1;38360 -1;4393\
    5 -1;40913 -1;44192 -1;40939 -1;44205 -1;41502 -1;44271 -1;38390 -1;43939 -1;40925 -1;4419\
    4 -1;40943 -1;44207 -1;41523 -1;44272 -1;44300 -1;44325 -1;44373 -1;44445 -1;44380 -1;4445\
    2 -1;44502 -1;44557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12043 B14016.174;30882 B14016.236;43760 B14016.191;32429 B14016.215;43879 B14016.192;32461 B14\
    016.227;43888 B14016.193;35481 B14016.216;44161 B14016.194;38360 B14016.234;43935 B14016.195;4\
    0913 B14016.217;44192 B14016.196;40939 B14016.228;44205 B14016.197;41502 B14016.218;44271 B140\
    16.198;38390 B14016.237;43939 B14016.199;40925 B14016.219;44194 B14016.200;40943 B14016.229;44\
    207 B14016.201;41523 B14016.220;44272 B14016.202;44300 B14016.235;44325 B14016.203;44373 B1401\
    6.221;44445 B14016.204;44380 B14016.230;44452 B14016.205;44502 B14016.222;44557 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1675413) 33554432, degreeTerms% "03423 1;0\
    3424 -1;12055 -1;13181 -1;13258 -1;14575 -1;13865 -1;14977 -1;14937 -1;15326 -1;14004 -1;1\
    5005 -1;15028 -1;15378 -1;15475 -1;15615 -1;15597 -1;15767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03424 B14016.2;12055 B14016.255;13258 B14016.144;13181 B14016.145;14575 B14016.251;13865 B1401\
    6.147;14937 B14016.148;14977 B14016.238;15326 B14016.150;14004 B14016.256;15028 B14016.246;150\
    05 B14016.239;15378 B14016.252;15475 B14016.155;15597 B14016.156;15615 B14016.157;15767 B14016\
    .158"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1482539) 16777216, degreeTerms% "03423 1;0\
    3433 -1;06924 -1;13181 -1;08186 -1;14575 -1;10839 -1;14977 -1;11668 -1;15326 -1;10860 -1;1\
    5005 -1;11712 -1;15378 -1;14216 -1;15615 -1;14448 -1;15767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03433 B14016.2;06924 B14016.167;08186 B14016.160;10839 B14016.241;11668 B14016.162;10860 B1401\
    6.257;11712 B14016.164;14216 B14016.170;14448 B14016.166;13181 B14016.145;14575 B14016.251;149\
    77 B14016.238;15326 B14016.150;15005 B14016.239;15378 B14016.252;15615 B14016.157;15767 B14016\
    .158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-334485) 67108864, degreeTerms% "03423 1;03438 \
    -1;06898 -1;13258 -1;08186 -1;14575 -1;10789 -1;14937 -1;11668 -1;15326 -1;10819 -1;15028 -1;1\
    1712 -1;15378 -1;14144 -1;15597 -1;14448 -1;15767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03438 B14016.2;06898 B14016.159;08186 B14016.160;10789 B14016.161;11668 B14016.162;10819 B1401\
    6.248;11712 B14016.164;14144 B14016.165;14448 B14016.166;13258 B14016.144;14575 B14016.251;149\
    37 B14016.148;15326 B14016.150;15028 B14016.246;15378 B14016.252;15597 B14016.156;15767 B14016\
    .158"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-460577) 16777216, degreeTerms% "03423 1;03429 \
    -1;08965 -1;13865 -1;10839 -1;14977 -1;10789 -1;14937 -1;11668 -1;15326 -1;13437 -1;15475 -1;1\
    4216 -1;15615 -1;14144 -1;15597 -1;14448 -1;15767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03429 B14016.2;08965 B14016.172;10789 B14016.161;10839 B14016.241;11668 B14016.162;13437 B1401\
    6.173;14144 B14016.165;14216 B14016.170;14448 B14016.166;13865 B14016.147;14937 B14016.148;149\
    77 B14016.238;15326 B14016.150;15475 B14016.155;15597 B14016.156;15615 B14016.157;15767 B14016\
    .158"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14128
end
end

/- ENReplay.Batches.Degree.B0221 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14144


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3460195) 67108864, degreeTerms% "03423 1;03426 \
    -1;09070 -1;14004 -1;10860 -1;15005 -1;10819 -1;15028 -1;11712 -1;15378 -1;13437 -1;15475 -1;1\
    4216 -1;15615 -1;14144 -1;15597 -1;14448 -1;15767 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03426 B14016.2;09070 B14016.253;10819 B14016.248;10860 B14016.257;11712 B14016.164;13437 B1401\
    6.173;14144 B14016.165;14216 B14016.170;14448 B14016.166;14004 B14016.256;15028 B14016.246;150\
    05 B14016.239;15378 B14016.252;15475 B14016.155;15597 B14016.156;15615 B14016.157;15767 B14016\
    .158"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-149905) 8388608, degreeTerms% "12049 1;1205\
    5 -1;21577 -1;23287 -1;23293 -1;30946 -1;23333 -1;31025 -1;31032 -1;37932 -1;23338 -1;3102\
    8 -1;31034 -1;37934 -1;31156 -1;38033 -1;38037 -1;43686 -1;43761 -1;43880 -1;43887 -1;4416\
    2 -1;43936 -1;44195 -1;44202 -1;44273 -1;43940 -1;44197 -1;44204 -1;44274 -1;44326 -1;4444\
    6 -1;44451 -1;44558 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12055 B14016.174;21577 B14016.175;23287 B14016.176;23293 B14016.177;30946 B14016.178;23333 B14\
    016.179;31025 B14016.180;31032 B14016.181;37932 B14016.182;23338 B14016.183;31028 B14016.184;3\
    1034 B14016.185;37934 B14016.186;31156 B14016.187;38033 B14016.188;38037 B14016.189;43686 B140\
    16.190;43761 B14016.191;43880 B14016.192;43887 B14016.193;44162 B14016.194;43936 B14016.195;44\
    195 B14016.196;44202 B14016.197;44273 B14016.198;43940 B14016.199;44197 B14016.200;44204 B1401\
    6.201;44274 B14016.202;44326 B14016.203;44446 B14016.204;44451 B14016.205;44558 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-588357) 8388608, degreeTerms% "12049 1;1205\
    4 -1;21995 -1;23287 -1;25343 -1;30946 -1;28205 -1;31025 -1;35173 -1;37932 -1;28210 -1;3102\
    8 -1;35180 -1;37934 -1;37880 -1;38033 -1;43663 -1;43686 -1;32441 -1;43880 -1;35484 -1;4416\
    2 -1;40926 -1;44195 -1;41506 -1;44273 -1;40930 -1;44197 -1;41525 -1;44274 -1;44374 -1;4444\
    6 -1;44503 -1;44558 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12054 B14016.174;21995 B14016.207;23287 B14016.176;25343 B14016.208;30946 B14016.178;28205 B14\
    016.209;31025 B14016.180;35173 B14016.258;37932 B14016.182;28210 B14016.211;31028 B14016.184;3\
    5180 B14016.212;37934 B14016.186;37880 B14016.213;38033 B14016.188;43663 B14016.214;43686 B140\
    16.190;32441 B14016.215;43880 B14016.192;35484 B14016.259;44162 B14016.194;40926 B14016.217;44\
    195 B14016.196;41506 B14016.260;44273 B14016.198;40930 B14016.219;44197 B14016.200;41525 B1401\
    6.220;44274 B14016.202;44374 B14016.221;44446 B14016.204;44503 B14016.222;44558 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1105329) 16777216, degreeTerms% "12049 1;12\
    053 -1;22007 -1;23293 -1;25343 -1;30946 -1;28198 -1;31032 -1;35173 -1;37932 -1;28225 -1;31\
    034 -1;35180 -1;37934 -1;37884 -1;38037 -1;43663 -1;43686 -1;32435 -1;43887 -1;35484 -1;44\
    162 -1;40919 -1;44202 -1;41506 -1;44273 -1;40935 -1;44204 -1;41525 -1;44274 -1;44379 -1;44\
    451 -1;44503 -1;44558 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12053 B14016.174;22007 B14016.223;23293 B14016.177;25343 B14016.208;30946 B14016.178;28198 B14\
    016.224;31032 B14016.181;35173 B14016.258;37932 B14016.182;28225 B14016.225;31034 B14016.185;3\
    5180 B14016.212;37934 B14016.186;37884 B14016.226;38037 B14016.189;43663 B14016.214;43686 B140\
    16.190;32435 B14016.227;43887 B14016.193;35484 B14016.259;44162 B14016.194;40919 B14016.243;44\
    202 B14016.197;41506 B14016.260;44273 B14016.198;40935 B14016.229;44204 B14016.201;41525 B1401\
    6.220;44274 B14016.202;44379 B14016.230;44451 B14016.205;44503 B14016.222;44558 B14016.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2426899) 67108864, degreeTerms% "12049 1;12\
    052 -1;22583 -1;23333 -1;28205 -1;31025 -1;28198 -1;31032 -1;35173 -1;37932 -1;30753 -1;31\
    156 -1;37880 -1;38033 -1;37884 -1;38037 -1;43663 -1;43686 -1;38362 -1;43936 -1;40926 -1;44\
    195 -1;40919 -1;44202 -1;41506 -1;44273 -1;44301 -1;44326 -1;44374 -1;44446 -1;44379 -1;44\
    451 -1;44503 -1;44558 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12052 B14016.174;22583 B14016.261;23333 B14016.179;28205 B14016.209;31025 B14016.180;28198 B14\
    016.224;31032 B14016.181;35173 B14016.258;37932 B14016.182;30753 B14016.233;31156 B14016.187;3\
    7880 B14016.213;38033 B14016.188;37884 B14016.226;38037 B14016.189;43663 B14016.214;43686 B140\
    16.190;38362 B14016.262;43936 B14016.195;40926 B14016.217;44195 B14016.196;40919 B14016.243;44\
    202 B14016.197;41506 B14016.260;44273 B14016.198;44301 B14016.235;44326 B14016.203;44374 B1401\
    6.221;44446 B14016.204;44379 B14016.230;44451 B14016.205;44503 B14016.222;44558 B14016.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1327271) 33554432, degreeTerms% "12049 1;12\
    051 -1;22604 -1;23338 -1;28210 -1;31028 -1;28225 -1;31034 -1;35180 -1;37934 -1;30753 -1;31\
    156 -1;37880 -1;38033 -1;37884 -1;38037 -1;43663 -1;43686 -1;38392 -1;43940 -1;40930 -1;44\
    197 -1;40935 -1;44204 -1;41525 -1;44274 -1;44301 -1;44326 -1;44374 -1;44446 -1;44379 -1;44\
    451 -1;44503 -1;44558 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12051 B14016.174;22604 B14016.254;23338 B14016.183;28210 B14016.211;31028 B14016.184;28225 B14\
    016.225;31034 B14016.185;35180 B14016.212;37934 B14016.186;30753 B14016.233;31156 B14016.187;3\
    7880 B14016.213;38033 B14016.188;37884 B14016.226;38037 B14016.189;43663 B14016.214;43686 B140\
    16.190;38392 B14016.237;43940 B14016.199;40930 B14016.219;44197 B14016.200;40935 B14016.229;44\
    204 B14016.201;41525 B14016.220;44274 B14016.202;44301 B14016.235;44326 B14016.203;44374 B1401\
    6.221;44446 B14016.204;44379 B14016.230;44451 B14016.205;44503 B14016.222;44558 B14016.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1998505) 16777216, degreeTerms% "12049 1;12\
    050 -1;30885 -1;43761 -1;32441 -1;43880 -1;32435 -1;43887 -1;35484 -1;44162 -1;38362 -1;43\
    936 -1;40926 -1;44195 -1;40919 -1;44202 -1;41506 -1;44273 -1;38392 -1;43940 -1;40930 -1;44\
    197 -1;40935 -1;44204 -1;41525 -1;44274 -1;44301 -1;44326 -1;44374 -1;44446 -1;44379 -1;44\
    451 -1;44503 -1;44558 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12050 B14016.174;30885 B14016.263;43761 B14016.191;32441 B14016.215;43880 B14016.192;32435 B14\
    016.227;43887 B14016.193;35484 B14016.259;44162 B14016.194;38362 B14016.262;43936 B14016.195;4\
    0926 B14016.217;44195 B14016.196;40919 B14016.243;44202 B14016.197;41506 B14016.260;44273 B140\
    16.198;38392 B14016.237;43940 B14016.199;40930 B14016.219;44197 B14016.200;40935 B14016.229;44\
    204 B14016.201;41525 B14016.220;44274 B14016.202;44301 B14016.235;44326 B14016.203;44374 B1401\
    6.221;44446 B14016.204;44379 B14016.230;44451 B14016.205;44503 B14016.222;44558 B14016.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03493 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2645633) 67108864, degreeTerms% "03493 1;03494 \
    -1;12061 -1;13187 -1;13342 -1;14590 -1;13912 -2;14991 -2;15090 -2;15390 -2;15444 -1;15628 -1;1\
    5689 -1;15790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03494 B14016.2;12061 B14016.143;13187 B14016.144;13342 B14016.145;14590 B14016.146;13912 B1401\
    6.147;14991 B14016.148;15090 B14016.149;15390 B14016.150;13912 B14016.151;14991 B14016.152;150\
    90 B14016.153;15390 B14016.154;15444 B14016.264;15628 B14016.156;15689 B14016.157;15790 B14016\
    .158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03493 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3843857) 67108864, degreeTerms% "03493 1;03504 \
    -1;06937 -1;13187 -1;08219 -1;14590 -1;10846 -2;14991 -2;11744 -2;15390 -2;14229 -1;15628 -1;1\
    4476 -1;15790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03504 B14016.2;06937 B14016.159;08219 B14016.160;10846 B14016.161;11744 B14016.162;10846 B1401\
    6.163;11744 B14016.164;14229 B14016.165;14476 B14016.166;13187 B14016.144;14590 B14016.146;149\
    91 B14016.148;15390 B14016.150;14991 B14016.152;15390 B14016.154;15628 B14016.156;15790 B14016\
    .158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03493 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-48501) 4194304, degreeTerms% "03493 1;03500 -1;\
    07001 -1;13342 -1;08219 -1;14590 -1;10912 -2;15090 -2;11744 -2;15390 -2;14289 -1;15689 -1;1447\
    6 -1;15790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03500 B14016.2;07001 B14016.167;08219 B14016.160;10912 B14016.241;11744 B14016.162;10912 B1401\
    6.257;11744 B14016.164;14289 B14016.170;14476 B14016.166;13342 B14016.145;14590 B14016.146;150\
    90 B14016.149;15390 B14016.150;15090 B14016.153;15390 B14016.154;15689 B14016.157;15790 B14016\
    .158"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03493 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-966705) 67108864, degreeTerms% "03493 1;03496 \
    -1;08997 -1;13912 -1;10846 -1;14991 -1;10912 -1;15090 -1;11744 -1;15390 -1;13412 -1;15444 -1;1\
    4229 -1;15628 -1;14289 -1;15689 -1;14476 -1;15790 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03496 B14016.171;08997 B14016.172;10846 B14016.161;10912 B14016.241;11744 B14016.162;13412 B14\
    016.265;14229 B14016.165;14289 B14016.170;14476 B14016.166;13912 B14016.147;14991 B14016.148;1\
    5090 B14016.149;15390 B14016.150;15444 B14016.264;15628 B14016.156;15689 B14016.157;15790 B140\
    16.158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-966705) 67108864, degreeTerms% "03493 1;03496 \
    -1;08997 -1;13912 -1;10846 -1;14991 -1;10912 -1;15090 -1;11744 -1;15390 -1;13412 -1;15444 -1;1\
    4229 -1;15628 -1;14289 -1;15689 -1;14476 -1;15790 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-300187) 67108864, degreeTerms% "12056 1;12061 \
    -1;21578 -1;23288 -1;23296 -1;30948 -1;23334 -2;31026 -2;31037 -2;37936 -2;31154 -1;38032 -1;3\
    8040 -1;43687 -1;43762 -1;43881 -1;43889 -1;44163 -1;43937 -2;44196 -2;44206 -2;44275 -2;4432\
    4 -1;44447 -1;44453 -1;44559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12061 B14016.174;21578 B14016.175;23288 B14016.176;23296 B14016.177;30948 B14016.178;23334 B14\
    016.179;31026 B14016.180;31037 B14016.181;37936 B14016.182;23334 B14016.183;31026 B14016.184;3\
    1037 B14016.185;37936 B14016.186;31154 B14016.187;38032 B14016.188;38040 B14016.189;43687 B140\
    16.190;43762 B14016.191;43881 B14016.192;43889 B14016.193;44163 B14016.194;43937 B14016.195;44\
    196 B14016.196;44206 B14016.197;44275 B14016.198;43937 B14016.199;44196 B14016.200;44206 B1401\
    6.201;44275 B14016.202;44324 B14016.203;44447 B14016.204;44453 B14016.205;44559 B14016.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-216533) 16777216, degreeTerms% "12056 1;12060 \
    -1;21996 -1;23288 -1;25346 -1;30948 -1;28206 -2;31026 -2;35181 -2;37936 -2;37879 -1;38032 -1;4\
    3664 -1;43687 -1;32443 -1;43881 -1;35493 -1;44163 -1;40928 -2;44196 -2;41527 -2;44275 -2;4437\
    5 -1;44447 -1;44504 -1;44559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12060 B14016.174;21996 B14016.207;23288 B14016.176;25346 B14016.208;30948 B14016.178;28206 B14\
    016.209;31026 B14016.180;35181 B14016.210;37936 B14016.182;28206 B14016.211;31026 B14016.184;3\
    5181 B14016.212;37936 B14016.186;37879 B14016.213;38032 B14016.188;43664 B14016.214;43687 B140\
    16.190;32443 B14016.215;43881 B14016.192;35493 B14016.216;44163 B14016.194;40928 B14016.217;44\
    196 B14016.196;41527 B14016.218;44275 B14016.198;40928 B14016.219;44196 B14016.200;41527 B1401\
    6.220;44275 B14016.202;44375 B14016.221;44447 B14016.204;44504 B14016.222;44559 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-602681) 33554432, degreeTerms% "12056 1;12059 \
    -1;22020 -1;23296 -1;25346 -1;30948 -1;28243 -2;31037 -2;35181 -2;37936 -2;37887 -1;38040 -1;4\
    3664 -1;43687 -1;32464 -1;43889 -1;35493 -1;44163 -1;40945 -2;44206 -2;41527 -2;44275 -2;4438\
    1 -1;44453 -1;44504 -1;44559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12059 B14016.174;22020 B14016.223;23296 B14016.177;25346 B14016.208;30948 B14016.178;28243 B14\
    016.224;31037 B14016.181;35181 B14016.210;37936 B14016.182;28243 B14016.225;31037 B14016.185;3\
    5181 B14016.212;37936 B14016.186;37887 B14016.226;38040 B14016.189;43664 B14016.214;43687 B140\
    16.190;32464 B14016.227;43889 B14016.193;35493 B14016.216;44163 B14016.194;40945 B14016.228;44\
    206 B14016.197;41527 B14016.218;44275 B14016.198;40945 B14016.229;44206 B14016.201;41527 B1401\
    6.220;44275 B14016.202;44381 B14016.230;44453 B14016.205;44504 B14016.222;44559 B14016.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-237145) 33554432, degreeTerms% "12056 1;12\
    058 -1;22590 -1;23334 -1;28206 -1;31026 -1;28243 -1;31037 -1;35181 -1;37936 -1;30751 -1;31\
    154 -1;37879 -1;38032 -1;37887 -1;38040 -1;43664 -1;43687 -1;38369 -1;43937 -1;40928 -1;44\
    196 -1;40945 -1;44206 -1;41527 -1;44275 -1;44299 -1;44324 -1;44375 -1;44447 -1;44381 -1;44\
    453 -1;44504 -1;44559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12058 B14016.231;22590 B14016.232;23334 B14016.179;28206 B14016.209;31026 B14016.180;28243 B14\
    016.224;31037 B14016.181;35181 B14016.210;37936 B14016.182;30751 B14016.233;31154 B14016.187;3\
    7879 B14016.213;38032 B14016.188;37887 B14016.226;38040 B14016.189;43664 B14016.214;43687 B140\
    16.190;38369 B14016.234;43937 B14016.195;40928 B14016.217;44196 B14016.196;40945 B14016.228;44\
    206 B14016.197;41527 B14016.218;44275 B14016.198;44299 B14016.235;44324 B14016.203;44375 B1401\
    6.221;44447 B14016.204;44381 B14016.230;44453 B14016.205;44504 B14016.222;44559 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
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

end EN.Certificate.ReplayDegreeRows.Rows14144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14160


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-237145) 33554432, degreeTerms% "12056 1;12058 -\
    1;22590 -1;23334 -1;28206 -1;31026 -1;28243 -1;31037 -1;35181 -1;37936 -1;30751 -1;31154 -1;37\
    879 -1;38032 -1;37887 -1;38040 -1;43664 -1;43687 -1;38369 -1;43937 -1;40928 -1;44196 -1;40945 \
    -1;44206 -1;41527 -1;44275 -1;44299 -1;44324 -1;44375 -1;44447 -1;44381 -1;44453 -1;44504 -1;4\
    4559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12058 B14016.231;22590 B14016.232;23334 B14016.179;28206 B14016.209;31026 B14016.180;28243 B14\
    016.224;31037 B14016.181;35181 B14016.210;37936 B14016.182;30751 B14016.233;31154 B14016.187;3\
    7879 B14016.213;38032 B14016.188;37887 B14016.226;38040 B14016.189;43664 B14016.214;43687 B140\
    16.190;38369 B14016.234;43937 B14016.195;40928 B14016.217;44196 B14016.196;40945 B14016.228;44\
    206 B14016.197;41527 B14016.218;44275 B14016.198;44299 B14016.235;44324 B14016.203;44375 B1401\
    6.221;44447 B14016.204;44381 B14016.230;44453 B14016.205;44504 B14016.222;44559 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1692017) 67108864, degreeTerms% "12056 1;12057 \
    -1;30889 -1;43762 -1;32443 -1;43881 -1;32464 -1;43889 -1;35493 -1;44163 -1;38369 -2;43937 -2;4\
    0928 -2;44196 -2;40945 -2;44206 -2;41527 -2;44275 -2;44299 -1;44324 -1;44375 -1;44447 -1;4438\
    1 -1;44453 -1;44504 -1;44559 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12057 B14016.174;30889 B14016.236;43762 B14016.191;32443 B14016.215;43881 B14016.192;32464 B14\
    016.227;43889 B14016.193;35493 B14016.216;44163 B14016.194;38369 B14016.234;43937 B14016.195;4\
    0928 B14016.217;44196 B14016.196;40945 B14016.228;44206 B14016.197;41527 B14016.218;44275 B140\
    16.198;38369 B14016.237;43937 B14016.199;40928 B14016.219;44196 B14016.200;40945 B14016.229;44\
    206 B14016.201;41527 B14016.220;44275 B14016.202;44299 B14016.235;44324 B14016.203;44375 B1401\
    6.221;44447 B14016.204;44381 B14016.230;44453 B14016.205;44504 B14016.222;44559 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12062 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (118183) 16777216, degreeTerms% "12062 1;1206\
    6 -1;21579 -1;23304 -2;30955 -1;23346 -2;31050 -4;37945 -2;31165 -1;38043 -2;43688 -1;4374\
    9 -1;43890 -2;44164 -1;43941 -2;44208 -4;44276 -2;44328 -1;44454 -2;44560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12066 B14016.174;21579 B14016.175;23304 B14016.176;23304 B14016.177;30955 B14016.178;23346 B14\
    016.179;31050 B14016.180;31050 B14016.181;37945 B14016.182;23346 B14016.183;31050 B14016.184;3\
    1050 B14016.185;37945 B14016.186;31165 B14016.187;38043 B14016.188;38043 B14016.189;43688 B140\
    16.190;43749 B14016.191;43890 B14016.192;43890 B14016.193;44164 B14016.194;43941 B14016.195;44\
    208 B14016.196;44208 B14016.197;44276 B14016.198;43941 B14016.199;44208 B14016.200;44208 B1401\
    6.201;44276 B14016.202;44328 B14016.203;44454 B14016.204;44454 B14016.205;44560 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12062 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (370931) 67108864, degreeTerms% "12062 1;1206\
    5 -1;22021 -1;23304 -1;25359 -1;30955 -1;28253 -2;31050 -2;35193 -2;37945 -2;37890 -1;3804\
    3 -1;43665 -1;43688 -1;32450 -1;43890 -1;35494 -1;44164 -1;40952 -2;44208 -2;41545 -2;4427\
    6 -2;44382 -1;44454 -1;44505 -1;44560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12065 B14016.242;22021 B14016.207;23304 B14016.176;25359 B14016.208;30955 B14016.178;28253 B14\
    016.209;31050 B14016.180;35193 B14016.210;37945 B14016.182;28253 B14016.211;31050 B14016.184;3\
    5193 B14016.212;37945 B14016.186;37890 B14016.213;38043 B14016.188;43665 B14016.214;43688 B140\
    16.190;32450 B14016.215;43890 B14016.192;35494 B14016.216;44164 B14016.194;40952 B14016.217;44\
    208 B14016.196;41545 B14016.218;44276 B14016.198;40952 B14016.219;44208 B14016.200;41545 B1401\
    6.220;44276 B14016.202;44382 B14016.221;44454 B14016.204;44505 B14016.222;44560 B14016.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (370931) 67108864, degreeTerms% "12062 1;1206\
    5 -1;22021 -1;23304 -1;25359 -1;30955 -1;28253 -2;31050 -2;35193 -2;37945 -2;37890 -1;3804\
    3 -1;43665 -1;43688 -1;32450 -1;43890 -1;35494 -1;44164 -1;40952 -2;44208 -2;41545 -2;4427\
    6 -2;44382 -1;44454 -1;44505 -1;44560 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12062 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-471461) 67108864, degreeTerms% "12062 1;12064 -\
    1;22605 -1;23346 -1;28253 -2;31050 -2;35193 -1;37945 -1;30756 -1;31165 -1;37890 -2;38043 -2;43\
    665 -1;43688 -1;38377 -1;43941 -1;40952 -2;44208 -2;41545 -1;44276 -1;44303 -1;44328 -1;44382 \
    -2;44454 -2;44505 -1;44560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12064 B14016.231;22605 B14016.232;23346 B14016.179;28253 B14016.209;31050 B14016.180;28253 B14\
    016.224;31050 B14016.181;35193 B14016.210;37945 B14016.182;30756 B14016.233;31165 B14016.187;3\
    7890 B14016.213;38043 B14016.188;37890 B14016.226;38043 B14016.189;43665 B14016.214;43688 B140\
    16.190;38377 B14016.234;43941 B14016.195;40952 B14016.217;44208 B14016.196;40952 B14016.243;44\
    208 B14016.197;41545 B14016.218;44276 B14016.198;44303 B14016.235;44328 B14016.203;44382 B1401\
    6.221;44454 B14016.204;44382 B14016.230;44454 B14016.205;44505 B14016.222;44560 B14016.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-471461) 67108864, degreeTerms% "12062 1;12064 -\
    1;22605 -1;23346 -1;28253 -2;31050 -2;35193 -1;37945 -1;30756 -1;31165 -1;37890 -2;38043 -2;43\
    665 -1;43688 -1;38377 -1;43941 -1;40952 -2;44208 -2;41545 -1;44276 -1;44303 -1;44328 -1;44382 \
    -2;44454 -2;44505 -1;44560 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12062 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1605867) 67108864, degreeTerms% "12062 1;12063 \
    -1;30865 -1;43749 -1;32450 -2;43890 -2;35494 -1;44164 -1;38377 -2;43941 -2;40952 -4;44208 -4;4\
    1545 -2;44276 -2;44303 -1;44328 -1;44382 -2;44454 -2;44505 -1;44560 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12063 B14016.174;30865 B14016.236;43749 B14016.191;32450 B14016.215;43890 B14016.192;32450 B14\
    016.227;43890 B14016.193;35494 B14016.216;44164 B14016.194;38377 B14016.234;43941 B14016.195;4\
    0952 B14016.217;44208 B14016.196;40952 B14016.243;44208 B14016.197;41545 B14016.218;44276 B140\
    16.198;38377 B14016.237;43941 B14016.199;40952 B14016.219;44208 B14016.200;40952 B14016.244;44\
    208 B14016.201;41545 B14016.220;44276 B14016.202;44303 B14016.235;44328 B14016.203;44382 B1401\
    6.221;44454 B14016.204;44382 B14016.230;44454 B14016.205;44505 B14016.222;44560 B14016.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12067 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-511985) 67108864, degreeTerms% "12067 1;12071 -\
    1;21581 -1;23305 -2;30956 -1;23350 -2;31052 -4;37946 -2;31169 -1;38045 -2;43689 -1;43753 -1;43\
    893 -2;44166 -1;43946 -2;44211 -4;44277 -2;44332 -1;44455 -2;44561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12071 B14016.174;21581 B14016.175;23305 B14016.176;23305 B14016.177;30956 B14016.178;23350 B14\
    016.179;31052 B14016.180;31052 B14016.181;37946 B14016.182;23350 B14016.183;31052 B14016.184;3\
    1052 B14016.185;37946 B14016.186;31169 B14016.187;38045 B14016.188;38045 B14016.189;43689 B140\
    16.190;43753 B14016.191;43893 B14016.192;43893 B14016.193;44166 B14016.194;43946 B14016.195;44\
    211 B14016.196;44211 B14016.197;44277 B14016.198;43946 B14016.199;44211 B14016.200;44211 B1401\
    6.201;44277 B14016.202;44332 B14016.203;44455 B14016.204;44455 B14016.205;44561 B14016.206"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12067 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-192683) 33554432, degreeTerms% "12067 1;12070 -\
    1;22001 -1;23305 -1;25337 -1;30956 -1;28218 -2;31052 -2;35168 -2;37946 -2;37892 -1;38045 -1;43\
    666 -1;43689 -1;32422 -1;43893 -1;35477 -1;44166 -1;40922 -2;44211 -2;41499 -2;44277 -2;44383 \
    -1;44455 -1;44506 -1;44561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12070 B14016.242;22001 B14016.207;23305 B14016.176;25337 B14016.208;30956 B14016.178;28218 B14\
    016.209;31052 B14016.180;35168 B14016.210;37946 B14016.182;28218 B14016.211;31052 B14016.184;3\
    5168 B14016.212;37946 B14016.186;37892 B14016.213;38045 B14016.188;43666 B14016.214;43689 B140\
    16.190;32422 B14016.215;43893 B14016.192;35477 B14016.216;44166 B14016.194;40922 B14016.249;44\
    211 B14016.196;41499 B14016.218;44277 B14016.198;40922 B14016.250;44211 B14016.200;41499 B1401\
    6.220;44277 B14016.202;44383 B14016.221;44455 B14016.204;44506 B14016.222;44561 B14016.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-192683) 33554432, degreeTerms% "12067 1;12070 \
    -1;22001 -1;23305 -1;25337 -1;30956 -1;28218 -2;31052 -2;35168 -2;37946 -2;37892 -1;38045 -1;4\
    3666 -1;43689 -1;32422 -1;43893 -1;35477 -1;44166 -1;40922 -2;44211 -2;41499 -2;44277 -2;4438\
    3 -1;44455 -1;44506 -1;44561 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12067 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-228637) 33554432, degreeTerms% "12067 1;12069 \
    -1;22606 -1;23350 -1;28218 -2;31052 -2;35168 -1;37946 -1;30760 -1;31169 -1;37892 -2;38045 -2;4\
    3666 -1;43689 -1;38379 -1;43946 -1;40922 -2;44211 -2;41499 -1;44277 -1;44307 -1;44332 -1;4438\
    3 -2;44455 -2;44506 -1;44561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12069 B14016.231;22606 B14016.232;23350 B14016.179;28218 B14016.209;31052 B14016.180;28218 B14\
    016.224;31052 B14016.181;35168 B14016.210;37946 B14016.182;30760 B14016.233;31169 B14016.187;3\
    7892 B14016.213;38045 B14016.188;37892 B14016.226;38045 B14016.189;43666 B14016.214;43689 B140\
    16.190;38379 B14016.234;43946 B14016.195;40922 B14016.249;44211 B14016.196;40922 B14016.228;44\
    211 B14016.197;41499 B14016.218;44277 B14016.198;44307 B14016.235;44332 B14016.203;44383 B1401\
    6.221;44455 B14016.204;44383 B14016.230;44455 B14016.205;44506 B14016.222;44561 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-228637) 33554432, degreeTerms% "12067 1;12069 \
    -1;22606 -1;23350 -1;28218 -2;31052 -2;35168 -1;37946 -1;30760 -1;31169 -1;37892 -2;38045 -2;4\
    3666 -1;43689 -1;38379 -1;43946 -1;40922 -2;44211 -2;41499 -1;44277 -1;44307 -1;44332 -1;4438\
    3 -2;44455 -2;44506 -1;44561 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12067 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-76209) 16777216, degreeTerms% "12067 1;12068 -\
    1;30867 -1;43753 -1;32422 -2;43893 -2;35477 -1;44166 -1;38379 -2;43946 -2;40922 -4;44211 -4;41\
    499 -2;44277 -2;44307 -1;44332 -1;44383 -2;44455 -2;44506 -1;44561 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12068 B14016.174;30867 B14016.236;43753 B14016.191;32422 B14016.215;43893 B14016.192;32422 B14\
    016.227;43893 B14016.193;35477 B14016.216;44166 B14016.194;38379 B14016.234;43946 B14016.195;4\
    0922 B14016.249;44211 B14016.196;40922 B14016.228;44211 B14016.197;41499 B14016.218;44277 B140\
    16.198;38379 B14016.237;43946 B14016.199;40922 B14016.250;44211 B14016.200;40922 B14016.229;44\
    211 B14016.201;41499 B14016.220;44277 B14016.202;44307 B14016.235;44332 B14016.203;44383 B1401\
    6.221;44455 B14016.204;44383 B14016.230;44455 B14016.205;44506 B14016.222;44561 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-334625) 33554432, degreeTerms% "12072 1;12\
    078 -1;21582 -1;23306 -1;23308 -1;30957 -1;23347 -1;31051 -1;31055 -1;37947 -1;23351 -1;31\
    053 -1;31058 -1;37949 -1;31167 -1;38044 -1;38047 -1;43690 -1;43754 -1;43894 -1;43895 -1;44\
    167 -1;43944 -1;44210 -1;44213 -1;44278 -1;43947 -1;44212 -1;44215 -1;44279 -1;44331 -1;44\
    456 -1;44457 -1;44562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12078 B14016.174;21582 B14016.175;23306 B14016.176;23308 B14016.177;30957 B14016.178;23347 B14\
    016.179;31051 B14016.180;31055 B14016.181;37947 B14016.182;23351 B14016.183;31053 B14016.184;3\
    1058 B14016.185;37949 B14016.186;31167 B14016.187;38044 B14016.188;38047 B14016.189;43690 B140\
    16.190;43754 B14016.191;43894 B14016.192;43895 B14016.193;44167 B14016.194;43944 B14016.195;44\
    210 B14016.196;44213 B14016.197;44278 B14016.198;43947 B14016.199;44212 B14016.200;44215 B1401\
    6.201;44279 B14016.202;44331 B14016.203;44456 B14016.204;44457 B14016.205;44562 B14016.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-448087) 16777216, degreeTerms% "12072 1;12\
    077 -1;22008 -1;23306 -1;25353 -1;30957 -1;28199 -1;31051 -1;35176 -1;37947 -1;28226 -1;31\
    053 -1;35189 -1;37949 -1;37891 -1;38044 -1;43667 -1;43690 -1;32431 -1;43894 -1;35485 -1;44\
    167 -1;40921 -1;44210 -1;41511 -1;44278 -1;40937 -1;44212 -1;41535 -1;44279 -1;44384 -1;44\
    456 -1;44507 -1;44562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12077 B14016.174;22008 B14016.207;23306 B14016.176;25353 B14016.208;30957 B14016.178;28199 B14\
    016.209;31051 B14016.180;35176 B14016.210;37947 B14016.182;28226 B14016.211;31053 B14016.184;3\
    5189 B14016.212;37949 B14016.186;37891 B14016.213;38044 B14016.188;43667 B14016.214;43690 B140\
    16.190;32431 B14016.215;43894 B14016.192;35485 B14016.216;44167 B14016.194;40921 B14016.217;44\
    210 B14016.196;41511 B14016.218;44278 B14016.198;40937 B14016.219;44212 B14016.200;41535 B1401\
    6.220;44279 B14016.202;44384 B14016.221;44456 B14016.204;44507 B14016.222;44562 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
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

end EN.Certificate.ReplayDegreeRows.Rows14160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14176


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-401631) 33554432, degreeTerms% "12072 1;12076 -\
    1;22022 -1;23308 -1;25353 -1;30957 -1;28239 -1;31055 -1;35176 -1;37947 -1;28254 -1;31058 -1;35\
    189 -1;37949 -1;37895 -1;38047 -1;43667 -1;43690 -1;32452 -1;43895 -1;35485 -1;44167 -1;40941 \
    -1;44213 -1;41511 -1;44278 -1;40951 -1;44215 -1;41535 -1;44279 -1;44385 -1;44457 -1;44507 -1;4\
    4562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12076 B14016.174;22022 B14016.223;23308 B14016.177;25353 B14016.208;30957 B14016.178;28239 B14\
    016.224;31055 B14016.181;35176 B14016.210;37947 B14016.182;28254 B14016.225;31058 B14016.185;3\
    5189 B14016.212;37949 B14016.186;37895 B14016.226;38047 B14016.189;43667 B14016.214;43690 B140\
    16.190;32452 B14016.227;43895 B14016.193;35485 B14016.216;44167 B14016.194;40941 B14016.243;44\
    213 B14016.197;41511 B14016.218;44278 B14016.198;40951 B14016.229;44215 B14016.201;41535 B1401\
    6.220;44279 B14016.202;44385 B14016.230;44457 B14016.205;44507 B14016.222;44562 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-678969) 67108864, degreeTerms% "12072 1;12075 -\
    1;22584 -1;23347 -1;28199 -1;31051 -1;28239 -1;31055 -1;35176 -1;37947 -1;30758 -1;31167 -1;37\
    891 -1;38044 -1;37895 -1;38047 -1;43667 -1;43690 -1;38357 -1;43944 -1;40921 -1;44210 -1;40941 \
    -1;44213 -1;41511 -1;44278 -1;44306 -1;44331 -1;44384 -1;44456 -1;44385 -1;44457 -1;44507 -1;4\
    4562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12075 B14016.174;22584 B14016.232;23347 B14016.179;28199 B14016.209;31051 B14016.180;28239 B14\
    016.224;31055 B14016.181;35176 B14016.210;37947 B14016.182;30758 B14016.233;31167 B14016.187;3\
    7891 B14016.213;38044 B14016.188;37895 B14016.226;38047 B14016.189;43667 B14016.214;43690 B140\
    16.190;38357 B14016.234;43944 B14016.195;40921 B14016.217;44210 B14016.196;40941 B14016.243;44\
    213 B14016.197;41511 B14016.218;44278 B14016.198;44306 B14016.235;44331 B14016.203;44384 B1401\
    6.221;44456 B14016.204;44385 B14016.230;44457 B14016.205;44507 B14016.222;44562 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3316177) 67108864, degreeTerms% "12072 1;12\
    074 -1;22607 -1;23351 -1;28226 -1;31053 -1;28254 -1;31058 -1;35189 -1;37949 -1;30758 -1;31\
    167 -1;37891 -1;38044 -1;37895 -1;38047 -1;43667 -1;43690 -1;38381 -1;43947 -1;40937 -1;44\
    212 -1;40951 -1;44215 -1;41535 -1;44279 -1;44306 -1;44331 -1;44384 -1;44456 -1;44385 -1;44\
    457 -1;44507 -1;44562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12074 B14016.174;22607 B14016.254;23351 B14016.183;28226 B14016.211;31053 B14016.184;28254 B14\
    016.225;31058 B14016.185;35189 B14016.212;37949 B14016.186;30758 B14016.233;31167 B14016.187;3\
    7891 B14016.213;38044 B14016.188;37895 B14016.226;38047 B14016.189;43667 B14016.214;43690 B140\
    16.190;38381 B14016.237;43947 B14016.199;40937 B14016.219;44212 B14016.200;40951 B14016.229;44\
    215 B14016.201;41535 B14016.220;44279 B14016.202;44306 B14016.235;44331 B14016.203;44384 B1401\
    6.221;44456 B14016.204;44385 B14016.230;44457 B14016.205;44507 B14016.222;44562 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4617011) 33554432, degreeTerms% "12072 1;12\
    073 -1;30868 -1;43754 -1;32431 -1;43894 -1;32452 -1;43895 -1;35485 -1;44167 -1;38357 -1;43\
    944 -1;40921 -1;44210 -1;40941 -1;44213 -1;41511 -1;44278 -1;38381 -1;43947 -1;40937 -1;44\
    212 -1;40951 -1;44215 -1;41535 -1;44279 -1;44306 -1;44331 -1;44384 -1;44456 -1;44385 -1;44\
    457 -1;44507 -1;44562 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12073 B14016.174;30868 B14016.236;43754 B14016.191;32431 B14016.215;43894 B14016.192;32452 B14\
    016.227;43895 B14016.193;35485 B14016.216;44167 B14016.194;38357 B14016.234;43944 B14016.195;4\
    0921 B14016.217;44210 B14016.196;40941 B14016.243;44213 B14016.197;41511 B14016.218;44278 B140\
    16.198;38381 B14016.237;43947 B14016.199;40937 B14016.219;44212 B14016.200;40951 B14016.229;44\
    215 B14016.201;41535 B14016.220;44279 B14016.202;44306 B14016.235;44331 B14016.203;44384 B1401\
    6.221;44456 B14016.204;44385 B14016.230;44457 B14016.205;44507 B14016.222;44562 B14016.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12079 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-738303) 67108864, degreeTerms% "12079 1;12083 -\
    1;21583 -1;23309 -2;30959 -1;23348 -2;31056 -4;37951 -2;31166 -1;38046 -2;43691 -1;43755 -1;43\
    896 -2;44168 -1;43945 -2;44214 -4;44280 -2;44330 -1;44458 -2;44563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12083 B14016.174;21583 B14016.175;23309 B14016.176;23309 B14016.177;30959 B14016.178;23348 B14\
    016.179;31056 B14016.180;31056 B14016.181;37951 B14016.182;23348 B14016.183;31056 B14016.184;3\
    1056 B14016.185;37951 B14016.186;31166 B14016.187;38046 B14016.188;38046 B14016.189;43691 B140\
    16.190;43755 B14016.191;43896 B14016.192;43896 B14016.193;44168 B14016.194;43945 B14016.195;44\
    214 B14016.196;44214 B14016.197;44280 B14016.198;43945 B14016.199;44214 B14016.200;44214 B1401\
    6.201;44280 B14016.202;44330 B14016.203;44458 B14016.204;44458 B14016.205;44563 B14016.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12079 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-130603) 16777216, degreeTerms% "12079 1;12082 -\
    1;22023 -1;23309 -1;25360 -1;30959 -1;28244 -2;31056 -2;35192 -2;37951 -2;37894 -1;38046 -1;43\
    668 -1;43691 -1;32454 -1;43896 -1;35496 -1;44168 -1;40950 -2;44214 -2;41542 -2;44280 -2;44386 \
    -1;44458 -1;44508 -1;44563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12082 B14016.242;22023 B14016.207;23309 B14016.176;25360 B14016.208;30959 B14016.178;28244 B14\
    016.209;31056 B14016.180;35192 B14016.210;37951 B14016.182;28244 B14016.211;31056 B14016.184;3\
    5192 B14016.212;37951 B14016.186;37894 B14016.213;38046 B14016.188;43668 B14016.214;43691 B140\
    16.190;32454 B14016.215;43896 B14016.192;35496 B14016.216;44168 B14016.194;40950 B14016.217;44\
    214 B14016.196;41542 B14016.218;44280 B14016.198;40950 B14016.219;44214 B14016.200;41542 B1401\
    6.220;44280 B14016.202;44386 B14016.221;44458 B14016.204;44508 B14016.222;44563 B14016.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-130603) 16777216, degreeTerms% "12079 1;12082 -\
    1;22023 -1;23309 -1;25360 -1;30959 -1;28244 -2;31056 -2;35192 -2;37951 -2;37894 -1;38046 -1;43\
    668 -1;43691 -1;32454 -1;43896 -1;35496 -1;44168 -1;40950 -2;44214 -2;41542 -2;44280 -2;44386 \
    -1;44458 -1;44508 -1;44563 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12079 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-480443) 67108864, degreeTerms% "12079 1;12081 -\
    1;22591 -1;23348 -1;28244 -2;31056 -2;35192 -1;37951 -1;30757 -1;31166 -1;37894 -2;38046 -2;43\
    668 -1;43691 -1;38366 -1;43945 -1;40950 -2;44214 -2;41542 -1;44280 -1;44305 -1;44330 -1;44386 \
    -2;44458 -2;44508 -1;44563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12081 B14016.231;22591 B14016.232;23348 B14016.179;28244 B14016.209;31056 B14016.180;28244 B14\
    016.224;31056 B14016.181;35192 B14016.210;37951 B14016.182;30757 B14016.233;31166 B14016.187;3\
    7894 B14016.213;38046 B14016.188;37894 B14016.226;38046 B14016.189;43668 B14016.214;43691 B140\
    16.190;38366 B14016.234;43945 B14016.195;40950 B14016.217;44214 B14016.196;40950 B14016.243;44\
    214 B14016.197;41542 B14016.218;44280 B14016.198;44305 B14016.235;44330 B14016.203;44386 B1401\
    6.221;44458 B14016.204;44386 B14016.230;44458 B14016.205;44508 B14016.222;44563 B14016.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-480443) 67108864, degreeTerms% "12079 1;12081 -\
    1;22591 -1;23348 -1;28244 -2;31056 -2;35192 -1;37951 -1;30757 -1;31166 -1;37894 -2;38046 -2;43\
    668 -1;43691 -1;38366 -1;43945 -1;40950 -2;44214 -2;41542 -1;44280 -1;44305 -1;44330 -1;44386 \
    -2;44458 -2;44508 -1;44563 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12079 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-781871) 67108864, degreeTerms% "12079 1;12080 -\
    1;30870 -1;43755 -1;32454 -2;43896 -2;35496 -1;44168 -1;38366 -2;43945 -2;40950 -4;44214 -4;41\
    542 -2;44280 -2;44305 -1;44330 -1;44386 -2;44458 -2;44508 -1;44563 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12080 B14016.174;30870 B14016.236;43755 B14016.191;32454 B14016.215;43896 B14016.192;32454 B14\
    016.227;43896 B14016.193;35496 B14016.216;44168 B14016.194;38366 B14016.234;43945 B14016.195;4\
    0950 B14016.217;44214 B14016.196;40950 B14016.243;44214 B14016.197;41542 B14016.218;44280 B140\
    16.198;38366 B14016.237;43945 B14016.199;40950 B14016.219;44214 B14016.200;40950 B14016.244;44\
    214 B14016.201;41542 B14016.220;44280 B14016.202;44305 B14016.235;44330 B14016.203;44386 B1401\
    6.221;44458 B14016.204;44386 B14016.230;44458 B14016.205;44508 B14016.222;44563 B14016.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03275 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-582229) 67108864, degreeTerms% "03275 1;03276 \
    -1;12088 -1;13193 -2;14540 -1;14029 -2;14882 -4;15261 -2;15423 -1;15510 -2;15700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03276 B14016.2;12088 B14016.143;13193 B14016.144;13193 B14016.145;14540 B14016.266;14029 B1401\
    6.147;14882 B14016.245;14882 B14016.149;15261 B14016.267;14029 B14016.151;14882 B14016.246;148\
    82 B14016.153;15261 B14016.252;15423 B14016.155;15510 B14016.156;15510 B14016.157;15700 B14016\
    .158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03275 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-212501) 33554432, degreeTerms% "03275 1;03282 \
    -1;06813 -1;13193 -1;08138 -1;14540 -1;10727 -2;14882 -2;11607 -2;15261 -2;14052 -1;15510 -1;1\
    4400 -1;15700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03282 B14016.240;06813 B14016.159;08138 B14016.268;10727 B14016.247;11607 B14016.162;10727 B14\
    016.248;11607 B14016.164;14052 B14016.165;14400 B14016.166;13193 B14016.144;14540 B14016.266;1\
    4882 B14016.245;15261 B14016.267;14882 B14016.246;15261 B14016.252;15510 B14016.156;15700 B140\
    16.158"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-212501) 33554432, degreeTerms% "03275 1;03282 \
    -1;06813 -1;13193 -1;08138 -1;14540 -1;10727 -2;14882 -2;11607 -2;15261 -2;14052 -1;15510 -1;1\
    4400 -1;15700 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03275 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-39737) 8388608, degreeTerms% "03275 1;0327\
    8 -1;09030 -1;14029 -1;10727 -2;14882 -2;11607 -1;15261 -1;13390 -1;15423 -1;14052 -2;1551\
    0 -2;14400 -1;15700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03278 B14016.171;09030 B14016.172;10727 B14016.247;10727 B14016.168;11607 B14016.162;13390 B14\
    016.173;14052 B14016.165;14052 B14016.170;14400 B14016.166;14029 B14016.147;14882 B14016.245;1\
    4882 B14016.149;15261 B14016.267;15423 B14016.155;15510 B14016.156;15510 B14016.157;15700 B140\
    16.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-39737) 8388608, degreeTerms% "03275 1;0327\
    8 -1;09030 -1;14029 -1;10727 -2;14882 -2;11607 -1;15261 -1;13390 -1;15423 -1;14052 -2;1551\
    0 -2;14400 -1;15700 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12084 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1512405) 67108864, degreeTerms% "12084 1;1\
    2088 -1;21584 -1;23310 -2;30960 -1;23366 -2;31067 -4;37952 -2;31184 -1;38054 -2;43692 -1;4\
    3767 -1;43908 -2;44169 -1;43968 -2;44216 -4;44281 -2;44333 -1;44459 -2;44564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12088 B14016.174;21584 B14016.175;23310 B14016.176;23310 B14016.177;30960 B14016.178;23366 B14\
    016.179;31067 B14016.180;31067 B14016.181;37952 B14016.182;23366 B14016.183;31067 B14016.184;3\
    1067 B14016.185;37952 B14016.186;31184 B14016.187;38054 B14016.188;38054 B14016.189;43692 B140\
    16.190;43767 B14016.191;43908 B14016.192;43908 B14016.193;44169 B14016.194;43968 B14016.195;44\
    216 B14016.269;44216 B14016.270;44281 B14016.198;43968 B14016.199;44216 B14016.271;44216 B1401\
    6.272;44281 B14016.202;44333 B14016.273;44459 B14016.204;44459 B14016.205;44564 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14192


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12084 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-16089) 33554432, degreeTerms% "12084 1;1208\
    7 -1;21997 -1;23310 -1;25333 -1;30960 -1;28211 -2;31067 -2;35163 -2;37952 -2;37906 -1;3805\
    4 -1;43669 -1;43692 -1;32418 -1;43908 -1;35474 -1;44169 -1;40911 -2;44216 -2;41491 -2;4428\
    1 -2;44387 -1;44459 -1;44509 -1;44564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12087 B14016.242;21997 B14016.207;23310 B14016.176;25333 B14016.208;30960 B14016.178;28211 B14\
    016.209;31067 B14016.180;35163 B14016.210;37952 B14016.182;28211 B14016.211;31067 B14016.184;3\
    5163 B14016.212;37952 B14016.186;37906 B14016.213;38054 B14016.188;43669 B14016.214;43692 B140\
    16.190;32418 B14016.215;43908 B14016.192;35474 B14016.216;44169 B14016.194;40911 B14016.249;44\
    216 B14016.269;41491 B14016.218;44281 B14016.198;40911 B14016.250;44216 B14016.271;41491 B1401\
    6.220;44281 B14016.202;44387 B14016.221;44459 B14016.204;44509 B14016.222;44564 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-16089) 33554432, degreeTerms% "12084 1;1208\
    7 -1;21997 -1;23310 -1;25333 -1;30960 -1;28211 -2;31067 -2;35163 -2;37952 -2;37906 -1;3805\
    4 -1;43669 -1;43692 -1;32418 -1;43908 -1;35474 -1;44169 -1;40911 -2;44216 -2;41491 -2;4428\
    1 -2;44387 -1;44459 -1;44509 -1;44564 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12084 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-30295) 33554432, degreeTerms% "12084 1;1208\
    6 -1;22608 -1;23366 -1;28211 -2;31067 -2;35163 -1;37952 -1;30775 -1;31184 -1;37906 -2;3805\
    4 -2;43669 -1;43692 -1;38386 -1;43968 -1;40911 -2;44216 -2;41491 -1;44281 -1;44308 -1;4433\
    3 -1;44387 -2;44459 -2;44509 -1;44564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12086 B14016.231;22608 B14016.232;23366 B14016.179;28211 B14016.209;31067 B14016.180;28211 B14\
    016.224;31067 B14016.181;35163 B14016.210;37952 B14016.182;30775 B14016.233;31184 B14016.187;3\
    7906 B14016.213;38054 B14016.188;37906 B14016.226;38054 B14016.189;43669 B14016.214;43692 B140\
    16.190;38386 B14016.234;43968 B14016.195;40911 B14016.249;44216 B14016.269;40911 B14016.228;44\
    216 B14016.270;41491 B14016.218;44281 B14016.198;44308 B14016.274;44333 B14016.273;44387 B1401\
    6.221;44459 B14016.204;44387 B14016.230;44459 B14016.205;44509 B14016.222;44564 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-30295) 33554432, degreeTerms% "12084 1;1208\
    6 -1;22608 -1;23366 -1;28211 -2;31067 -2;35163 -1;37952 -1;30775 -1;31184 -1;37906 -2;3805\
    4 -2;43669 -1;43692 -1;38386 -1;43968 -1;40911 -2;44216 -2;41491 -1;44281 -1;44308 -1;4433\
    3 -1;44387 -2;44459 -2;44509 -1;44564 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12084 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1563689) 67108864, degreeTerms% "12084 1;12085 \
    -1;30876 -1;43767 -1;32418 -2;43908 -2;35474 -1;44169 -1;38386 -2;43968 -2;40911 -4;44216 -4;4\
    1491 -2;44281 -2;44308 -1;44333 -1;44387 -2;44459 -2;44509 -1;44564 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12085 B14016.174;30876 B14016.236;43767 B14016.191;32418 B14016.215;43908 B14016.192;32418 B14\
    016.227;43908 B14016.193;35474 B14016.216;44169 B14016.194;38386 B14016.234;43968 B14016.195;4\
    0911 B14016.249;44216 B14016.269;40911 B14016.228;44216 B14016.270;41491 B14016.218;44281 B140\
    16.198;38386 B14016.237;43968 B14016.199;40911 B14016.250;44216 B14016.271;40911 B14016.229;44\
    216 B14016.272;41491 B14016.220;44281 B14016.202;44308 B14016.274;44333 B14016.273;44387 B1401\
    6.221;44459 B14016.204;44387 B14016.230;44459 B14016.205;44509 B14016.222;44564 B14016.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-40993) 2097152, degreeTerms% "03287 1;03288 -1;\
    12095 -1;13200 -1;13225 -1;14544 -1;13879 -1;14889 -1;14915 -1;15266 -1;14036 -1;14908 -1;1492\
    9 -1;15272 -1;15428 -1;15521 -1;15534 -1;15710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03288 B14016.2;12095 B14016.143;13200 B14016.144;13225 B14016.145;14544 B14016.275;13879 B1401\
    6.147;14889 B14016.245;14915 B14016.149;15266 B14016.150;14036 B14016.151;14908 B14016.246;149\
    29 B14016.153;15272 B14016.252;15428 B14016.155;15521 B14016.156;15534 B14016.157;15710 B14016\
    .158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-649507) 67108864, degreeTerms% "03287 1;03302 -\
    1;06819 -1;13200 -1;08142 -1;14544 -1;10734 -1;14889 -1;11612 -1;15266 -1;10739 -1;14908 -1;11\
    618 -1;15272 -1;14058 -1;15521 -1;14404 -1;15710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03302 B14016.2;06819 B14016.159;08142 B14016.268;10734 B14016.247;11612 B14016.162;10739 B1401\
    6.248;11618 B14016.164;14058 B14016.165;14404 B14016.166;13200 B14016.144;14544 B14016.275;148\
    89 B14016.245;15266 B14016.150;14908 B14016.246;15272 B14016.252;15521 B14016.156;15710 B14016\
    .158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (117601) 67108864, degreeTerms% "03287 1;0329\
    7 -1;06838 -1;13225 -1;08142 -1;14544 -1;10760 -1;14915 -1;11612 -1;15266 -1;10767 -1;1492\
    9 -1;11618 -1;15272 -1;14077 -1;15534 -1;14404 -1;15710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03297 B14016.2;06838 B14016.167;08142 B14016.268;10760 B14016.168;11612 B14016.162;10767 B1401\
    6.169;11618 B14016.164;14077 B14016.170;14404 B14016.166;13225 B14016.145;14544 B14016.275;149\
    15 B14016.149;15266 B14016.150;14929 B14016.153;15272 B14016.252;15534 B14016.157;15710 B14016\
    .158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-138999) 67108864, degreeTerms% "03287 1;03293 -\
    1;08937 -1;13879 -1;10734 -1;14889 -1;10760 -1;14915 -1;11612 -1;15266 -1;13395 -1;15428 -1;14\
    058 -1;15521 -1;14077 -1;15534 -1;14404 -1;15710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03293 B14016.2;08937 B14016.172;10734 B14016.247;10760 B14016.168;11612 B14016.162;13395 B1401\
    6.173;14058 B14016.165;14077 B14016.170;14404 B14016.166;13879 B14016.147;14889 B14016.245;149\
    15 B14016.149;15266 B14016.150;15428 B14016.155;15521 B14016.156;15534 B14016.157;15710 B14016\
    .158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-800273) 67108864, degreeTerms% "03287 1;03290 -\
    1;09036 -1;14036 -1;10739 -1;14908 -1;10767 -1;14929 -1;11618 -1;15272 -1;13395 -1;15428 -1;14\
    058 -1;15521 -1;14077 -1;15534 -1;14404 -1;15710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03290 B14016.2;09036 B14016.253;10739 B14016.248;10767 B14016.169;11618 B14016.164;13395 B1401\
    6.173;14058 B14016.165;14077 B14016.170;14404 B14016.166;14036 B14016.151;14908 B14016.246;149\
    29 B14016.153;15272 B14016.252;15428 B14016.155;15521 B14016.156;15534 B14016.157;15710 B14016\
    .158"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-137123) 8388608, degreeTerms% "12089 1;12095 -\
    1;21585 -1;23311 -1;23313 -1;30961 -1;23356 -1;31060 -1;31070 -1;37953 -1;23367 -1;31068 -1;31\
    073 -1;37955 -1;31180 -1;38050 -1;38057 -1;43694 -1;43768 -1;43909 -1;43910 -1;44170 -1;43962 \
    -1;44217 -1;44219 -1;44282 -1;43969 -1;44218 -1;44220 -1;44283 -1;44334 -1;44460 -1;44461 -1;4\
    4565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12095 B14016.174;21585 B14016.175;23311 B14016.176;23313 B14016.177;30961 B14016.178;23356 B14\
    016.179;31060 B14016.180;31070 B14016.181;37953 B14016.182;23367 B14016.183;31068 B14016.184;3\
    1073 B14016.185;37955 B14016.186;31180 B14016.187;38050 B14016.188;38057 B14016.189;43694 B140\
    16.190;43768 B14016.191;43909 B14016.192;43910 B14016.193;44170 B14016.194;43962 B14016.195;44\
    217 B14016.196;44219 B14016.270;44282 B14016.198;43969 B14016.199;44218 B14016.271;44220 B1401\
    6.272;44283 B14016.202;44334 B14016.273;44460 B14016.204;44461 B14016.205;44565 B14016.206"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (378311) 67108864, degreeTerms% "12089 1;12094 -\
    1;21998 -1;23311 -1;25335 -1;30961 -1;28192 -1;31060 -1;35164 -1;37953 -1;28212 -1;31068 -1;35\
    166 -1;37955 -1;37899 -1;38050 -1;43670 -1;43694 -1;32419 -1;43909 -1;35475 -1;44170 -1;40912 \
    -1;44217 -1;41492 -1;44282 -1;40915 -1;44218 -1;41495 -1;44283 -1;44388 -1;44460 -1;44510 -1;4\
    4565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12094 B14016.174;21998 B14016.207;23311 B14016.176;25335 B14016.208;30961 B14016.178;28192 B14\
    016.209;31060 B14016.180;35164 B14016.210;37953 B14016.182;28212 B14016.211;31068 B14016.184;3\
    5166 B14016.212;37955 B14016.186;37899 B14016.213;38050 B14016.188;43670 B14016.214;43694 B140\
    16.190;32419 B14016.215;43909 B14016.192;35475 B14016.216;44170 B14016.194;40912 B14016.249;44\
    217 B14016.196;41492 B14016.218;44282 B14016.198;40915 B14016.250;44218 B14016.271;41495 B1401\
    6.220;44283 B14016.202;44388 B14016.221;44460 B14016.204;44510 B14016.222;44565 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-6611) 1048576, degreeTerms% "12089 1;1209\
    3 -1;22002 -1;23313 -1;25335 -1;30961 -1;28214 -1;31070 -1;35164 -1;37953 -1;28219 -1;3107\
    3 -1;35166 -1;37955 -1;37909 -1;38057 -1;43670 -1;43694 -1;32424 -1;43910 -1;35475 -1;4417\
    0 -1;40916 -1;44219 -1;41492 -1;44282 -1;40918 -1;44220 -1;41495 -1;44283 -1;44389 -1;4446\
    1 -1;44510 -1;44565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12093 B14016.174;22002 B14016.223;23313 B14016.177;25335 B14016.208;30961 B14016.178;28214 B14\
    016.224;31070 B14016.181;35164 B14016.210;37953 B14016.182;28219 B14016.225;31073 B14016.185;3\
    5166 B14016.212;37955 B14016.186;37909 B14016.226;38057 B14016.189;43670 B14016.214;43694 B140\
    16.190;32424 B14016.227;43910 B14016.193;35475 B14016.216;44170 B14016.194;40916 B14016.228;44\
    219 B14016.270;41492 B14016.218;44282 B14016.198;40918 B14016.229;44220 B14016.272;41495 B1401\
    6.220;44283 B14016.202;44389 B14016.230;44461 B14016.205;44510 B14016.222;44565 B14016.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4569) 16777216, degreeTerms% "12089 1;1209\
    2 -1;22585 -1;23356 -1;28192 -1;31060 -1;28214 -1;31070 -1;35164 -1;37953 -1;30771 -1;3118\
    0 -1;37899 -1;38050 -1;37909 -1;38057 -1;43670 -1;43694 -1;38359 -1;43962 -1;40912 -1;4421\
    7 -1;40916 -1;44219 -1;41492 -1;44282 -1;44309 -1;44334 -1;44388 -1;44460 -1;44389 -1;4446\
    1 -1;44510 -1;44565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12092 B14016.174;22585 B14016.232;23356 B14016.179;28192 B14016.209;31060 B14016.180;28214 B14\
    016.224;31070 B14016.181;35164 B14016.210;37953 B14016.182;30771 B14016.233;31180 B14016.187;3\
    7899 B14016.213;38050 B14016.188;37909 B14016.226;38057 B14016.189;43670 B14016.214;43694 B140\
    16.190;38359 B14016.234;43962 B14016.195;40912 B14016.249;44217 B14016.196;40916 B14016.228;44\
    219 B14016.270;41492 B14016.218;44282 B14016.198;44309 B14016.274;44334 B14016.273;44388 B1401\
    6.221;44460 B14016.204;44389 B14016.230;44461 B14016.205;44510 B14016.222;44565 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-567031) 67108864, degreeTerms% "12089 1;12\
    091 -1;22609 -1;23367 -1;28212 -1;31068 -1;28219 -1;31073 -1;35166 -1;37955 -1;30771 -1;31\
    180 -1;37899 -1;38050 -1;37909 -1;38057 -1;43670 -1;43694 -1;38388 -1;43969 -1;40915 -1;44\
    218 -1;40918 -1;44220 -1;41495 -1;44283 -1;44309 -1;44334 -1;44388 -1;44460 -1;44389 -1;44\
    461 -1;44510 -1;44565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12091 B14016.174;22609 B14016.254;23367 B14016.183;28212 B14016.211;31068 B14016.184;28219 B14\
    016.225;31073 B14016.185;35166 B14016.212;37955 B14016.186;30771 B14016.233;31180 B14016.187;3\
    7899 B14016.213;38050 B14016.188;37909 B14016.226;38057 B14016.189;43670 B14016.214;43694 B140\
    16.190;38388 B14016.237;43969 B14016.199;40915 B14016.250;44218 B14016.271;40918 B14016.229;44\
    220 B14016.272;41495 B14016.220;44283 B14016.202;44309 B14016.274;44334 B14016.273;44388 B1401\
    6.221;44460 B14016.204;44389 B14016.230;44461 B14016.205;44510 B14016.222;44565 B14016.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-9105) 262144, degreeTerms% "12089 1;12090 \
    -1;30877 -1;43768 -1;32419 -1;43909 -1;32424 -1;43910 -1;35475 -1;44170 -1;38359 -1;43962 \
    -1;40912 -1;44217 -1;40916 -1;44219 -1;41492 -1;44282 -1;38388 -1;43969 -1;40915 -1;44218 \
    -1;40918 -1;44220 -1;41495 -1;44283 -1;44309 -1;44334 -1;44388 -1;44460 -1;44389 -1;44461 \
    -1;44510 -1;44565 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12090 B14016.174;30877 B14016.236;43768 B14016.191;32419 B14016.215;43909 B14016.192;32424 B14\
    016.227;43910 B14016.193;35475 B14016.216;44170 B14016.194;38359 B14016.234;43962 B14016.195;4\
    0912 B14016.249;44217 B14016.196;40916 B14016.228;44219 B14016.270;41492 B14016.218;44282 B140\
    16.198;38388 B14016.237;43969 B14016.199;40915 B14016.250;44218 B14016.271;40918 B14016.229;44\
    220 B14016.272;41495 B14016.220;44283 B14016.202;44309 B14016.274;44334 B14016.273;44388 B1401\
    6.221;44460 B14016.204;44389 B14016.230;44461 B14016.205;44510 B14016.222;44565 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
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

end EN.Certificate.ReplayDegreeRows.Rows14192
end
end
end
