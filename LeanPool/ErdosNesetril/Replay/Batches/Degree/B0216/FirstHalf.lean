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

/- ENReplay.Batches.Degree.B0216 -/
section
/- ENReplay.Batches.Degree.B0216 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13824


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11837 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-12921) 4194304, degreeTerms% "11837 1;11839 -1;\
    21044 -1;21444 -1;21480 -1;21538 -1;36037 -3;36516 -3;36591 -3;36725 -3;42957 -3;43194 -3;4327\
    3 -3;43437 -3;43550 -1;43573 -1;43603 -1;43618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11839 B13824.0;21044 B13824.1;21444 B13824.2;21480 B13824.3;21538 B13824.4;36037 B13824.5;3651\
    6 B13824.6;36591 B13824.7;36725 B13824.8;36037 B13824.9;36516 B13824.10;36591 B13824.11;36725 \
    B13824.12;42957 B13824.13;43194 B13824.14;43273 B13824.15;43437 B13824.16;36037 B13824.17;3651\
    6 B13824.18;36591 B13824.19;36725 B13824.20;42957 B13824.21;43194 B13824.22;43273 B13824.23;43\
    437 B13824.24;42957 B13824.25;43194 B13824.26;43273 B13824.27;43437 B13824.28;43550 B13824.29;\
    43573 B13824.30;43603 B13824.31;43618 B13824.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-12921) 4194304, degreeTerms% "11837 1;11839 -1;\
    21044 -1;21444 -1;21480 -1;21538 -1;36037 -3;36516 -3;36591 -3;36725 -3;42957 -3;43194 -3;4327\
    3 -3;43437 -3;43550 -1;43573 -1;43603 -1;43618 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11837 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (164019) 67108864, degreeTerms% "11837 1;1183\
    8 -1;35641 -1;35826 -1;36037 -2;36516 -2;36591 -1;36725 -1;40579 -2;42873 -2;42957 -4;4319\
    4 -4;43273 -2;43437 -2;43386 -1;43519 -1;43550 -2;43573 -2;43603 -1;43618 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11838 B13824.33;35641 B13824.34;35826 B13824.35;36037 B13824.5;36516 B13824.6;36037 B13824.36;\
    36516 B13824.37;36591 B13824.7;36725 B13824.8;40579 B13824.38;42873 B13824.39;42957 B13824.13;\
    43194 B13824.14;42957 B13824.40;43194 B13824.41;43273 B13824.15;43437 B13824.16;40579 B13824.4\
    2;42873 B13824.43;42957 B13824.21;43194 B13824.22;42957 B13824.44;43194 B13824.45;43273 B13824\
    .23;43437 B13824.24;43386 B13824.46;43519 B13824.47;43550 B13824.29;43573 B13824.30;43550 B138\
    24.48;43573 B13824.49;43603 B13824.31;43618 B13824.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (164019) 67108864, degreeTerms% "11837 1;1183\
    8 -1;35641 -1;35826 -1;36037 -2;36516 -2;36591 -1;36725 -1;40579 -2;42873 -2;42957 -4;4319\
    4 -4;43273 -2;43437 -2;43386 -1;43519 -1;43550 -2;43573 -2;43603 -1;43618 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (164019) 67108864, degreeTerms% "11837 1;1183\
    8 -1;35641 -1;35826 -1;36037 -2;36516 -2;36591 -1;36725 -1;40579 -2;42873 -2;42957 -4;4319\
    4 -4;43273 -2;43437 -2;43386 -1;43519 -1;43550 -2;43573 -2;43603 -1;43618 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11841 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1616731) 67108864, degreeTerms% "11841 1;11846 \
    -1;20916 -1;21445 -1;21451 -1;21539 -1;35827 -1;36517 -1;36527 -1;36726 -1;35829 -2;36519 -2;3\
    6529 -2;36727 -2;42875 -2;43196 -2;43206 -2;43439 -2;42876 -1;43197 -1;43207 -1;43440 -1;4352\
    0 -1;43574 -1;43580 -1;43619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11846 B13824.50;20916 B13824.51;21445 B13824.2;21451 B13824.52;21539 B13824.4;35827 B13824.35;\
    36517 B13824.6;36527 B13824.37;36726 B13824.8;35829 B13824.53;36519 B13824.10;36529 B13824.54;\
    36727 B13824.12;42875 B13824.39;43196 B13824.14;43206 B13824.41;43439 B13824.16;35829 B13824.5\
    5;36519 B13824.18;36529 B13824.56;36727 B13824.20;42875 B13824.43;43196 B13824.22;43206 B13824\
    .45;43439 B13824.24;42876 B13824.57;43197 B13824.26;43207 B13824.58;43440 B13824.28;43520 B138\
    24.59;43574 B13824.30;43580 B13824.49;43619 B13824.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11841 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-890621) 67108864, degreeTerms% "11841 1;11845 -\
    1;21045 -1;21445 -1;21483 -1;21539 -1;36038 -1;36517 -1;36595 -1;36726 -1;36039 -2;36519 -2;36\
    596 -2;36727 -2;42958 -2;43196 -2;43277 -2;43439 -2;42959 -1;43197 -1;43278 -1;43440 -1;43551 \
    -1;43574 -1;43604 -1;43619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11845 B13824.50;21045 B13824.1;21445 B13824.2;21483 B13824.3;21539 B13824.4;36038 B13824.5;365\
    17 B13824.6;36595 B13824.7;36726 B13824.8;36039 B13824.9;36519 B13824.10;36596 B13824.11;3672\
    7 B13824.12;42958 B13824.13;43196 B13824.14;43277 B13824.15;43439 B13824.16;36039 B13824.17;36\
    519 B13824.18;36596 B13824.19;36727 B13824.20;42958 B13824.21;43196 B13824.22;43277 B13824.23;\
    43439 B13824.24;42959 B13824.25;43197 B13824.26;43278 B13824.27;43440 B13824.28;43551 B13824.2\
    9;43574 B13824.30;43604 B13824.31;43619 B13824.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11841 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-11673) 1048576, degreeTerms% "11841 1;1184\
    4 -1;21060 -1;21451 -1;21483 -1;21539 -1;36071 -1;36527 -1;36595 -1;36726 -1;36072 -2;3652\
    9 -2;36596 -2;36727 -2;42992 -2;43206 -2;43277 -2;43439 -2;42993 -1;43207 -1;43278 -1;4344\
    0 -1;43554 -1;43580 -1;43604 -1;43619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11844 B13824.50;21060 B13824.60;21451 B13824.52;21483 B13824.3;21539 B13824.4;36071 B13824.36;\
    36527 B13824.37;36595 B13824.7;36726 B13824.8;36072 B13824.61;36529 B13824.54;36596 B13824.11;\
    36727 B13824.12;42992 B13824.40;43206 B13824.41;43277 B13824.15;43439 B13824.16;36072 B13824.6\
    2;36529 B13824.56;36596 B13824.19;36727 B13824.20;42992 B13824.44;43206 B13824.45;43277 B13824\
    .23;43439 B13824.24;42993 B13824.63;43207 B13824.58;43278 B13824.27;43440 B13824.28;43554 B138\
    24.48;43580 B13824.49;43604 B13824.31;43619 B13824.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11841 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1123421) 67108864, degreeTerms% "11841 1;11843 \
    -1;35642 -1;35827 -1;36038 -1;36517 -1;36071 -1;36527 -1;36595 -1;36726 -1;40557 -2;42875 -2;4\
    2958 -2;43196 -2;42992 -2;43206 -2;43277 -2;43439 -2;43373 -1;43520 -1;43551 -1;43574 -1;4355\
    4 -1;43580 -1;43604 -1;43619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11843 B13824.50;35642 B13824.34;35827 B13824.35;36038 B13824.5;36517 B13824.6;36071 B13824.36;\
    36527 B13824.37;36595 B13824.7;36726 B13824.8;40557 B13824.38;42875 B13824.39;42958 B13824.13;\
    43196 B13824.14;42992 B13824.40;43206 B13824.41;43277 B13824.15;43439 B13824.16;40557 B13824.4\
    2;42875 B13824.43;42958 B13824.21;43196 B13824.22;42992 B13824.44;43206 B13824.45;43277 B13824\
    .23;43439 B13824.24;43373 B13824.46;43520 B13824.59;43551 B13824.29;43574 B13824.30;43554 B138\
    24.48;43580 B13824.49;43604 B13824.31;43619 B13824.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11841 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-244343) 33554432, degreeTerms% "11841 1;11842 -\
    1;35643 -1;35829 -1;36039 -1;36519 -1;36072 -1;36529 -1;36596 -1;36727 -1;40557 -1;42875 -1;42\
    958 -1;43196 -1;42992 -1;43206 -1;43277 -1;43439 -1;40576 -1;42876 -1;42959 -1;43197 -1;42993 \
    -1;43207 -1;43278 -1;43440 -1;43373 -1;43520 -1;43551 -1;43574 -1;43554 -1;43580 -1;43604 -1;4\
    3619 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11842 B13824.64;35643 B13824.65;35829 B13824.53;36039 B13824.9;36519 B13824.10;36072 B138\
      24.61;36529 B13824.54;36596 B13824.11;36727 B13824.12;40557 B13824.38;42875 B13824.39;42\
      958 B13824.13;43196 B13824.14;42992 B13824.40;43206 B13824.41;43277 B13824.15;43439 B138\
      24.16;40576 B13824.66;42876 B13824.57;42959 B13824.25;43197 B13824.26;42993 B13824.63;43\
      207 B13824.58;43278 B13824.27;43440 B13824.28;43373 B13824.46;43520 B13824.59;43551 B138\
      24.29;43574 B13824.30;43554 B13824.48;43580 B13824.49;43604 B13824.31;43619 B13824.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-244343) 33554432, degreeTerms% "11841 1;11\
    842 -1;35643 -1;35829 -1;36039 -1;36519 -1;36072 -1;36529 -1;36596 -1;36727 -1;40557 -1;42\
    875 -1;42958 -1;43196 -1;42992 -1;43206 -1;43277 -1;43439 -1;40576 -1;42876 -1;42959 -1;43\
    197 -1;42993 -1;43207 -1;43278 -1;43440 -1;43373 -1;43520 -1;43551 -1;43574 -1;43554 -1;43\
    580 -1;43604 -1;43619 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11847 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-63373) 33554432, degreeTerms% "11847 1;11852 -\
    1;20918 -1;21447 -1;21455 -1;21540 -1;35830 -1;36520 -1;36533 -1;36728 -1;35831 -2;36522 -2;36\
    534 -2;36729 -2;42877 -2;43199 -2;43211 -2;43442 -2;42878 -1;43200 -1;43212 -1;43443 -1;43521 \
    -1;43576 -1;43583 -1;43623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11852 B13824.50;20918 B13824.51;21447 B13824.2;21455 B13824.52;21540 B13824.4;35830 B13824.35;\
    36520 B13824.6;36533 B13824.37;36728 B13824.8;35831 B13824.53;36522 B13824.10;36534 B13824.54;\
    36729 B13824.12;42877 B13824.39;43199 B13824.14;43211 B13824.41;43442 B13824.16;35831 B13824.5\
    5;36522 B13824.18;36534 B13824.56;36729 B13824.20;42877 B13824.43;43199 B13824.22;43211 B13824\
    .45;43442 B13824.24;42878 B13824.57;43200 B13824.26;43212 B13824.58;43443 B13824.28;43521 B138\
    24.47;43576 B13824.30;43583 B13824.49;43623 B13824.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11847 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (3843) 67108864, degreeTerms% "11847 1;1185\
    1 -1;21042 -1;21447 -1;21478 -1;21540 -1;36034 -1;36520 -1;36588 -1;36728 -1;36036 -2;3652\
    2 -2;36590 -2;36729 -2;42955 -2;43199 -2;43271 -2;43442 -2;42956 -1;43200 -1;43272 -1;4344\
    3 -1;43551 -1;43576 -1;43604 -1;43623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11851 B13824.50;21042 B13824.1;21447 B13824.2;21478 B13824.3;21540 B13824.4;36034 B13824.5;365\
    20 B13824.6;36588 B13824.7;36728 B13824.8;36036 B13824.9;36522 B13824.10;36590 B13824.11;3672\
    9 B13824.12;42955 B13824.13;43199 B13824.14;43271 B13824.15;43442 B13824.16;36036 B13824.17;36\
    522 B13824.18;36590 B13824.19;36729 B13824.20;42955 B13824.21;43199 B13824.22;43271 B13824.23;\
    43442 B13824.24;42956 B13824.25;43200 B13824.26;43272 B13824.27;43443 B13824.28;43551 B13824.6\
    7;43576 B13824.30;43604 B13824.68;43623 B13824.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11847 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-217395) 33554432, degreeTerms% "11847 1;11850 \
    -1;21061 -1;21455 -1;21478 -1;21540 -1;36073 -1;36533 -1;36588 -1;36728 -1;36074 -2;36534 -2;3\
    6590 -2;36729 -2;42994 -2;43211 -2;43271 -2;43442 -2;42995 -1;43212 -1;43272 -1;43443 -1;4355\
    8 -1;43583 -1;43604 -1;43623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11850 B13824.50;21061 B13824.60;21455 B13824.52;21478 B13824.3;21540 B13824.4;36073 B13824.36;\
    36533 B13824.37;36588 B13824.7;36728 B13824.8;36074 B13824.61;36534 B13824.54;36590 B13824.11;\
    36729 B13824.12;42994 B13824.40;43211 B13824.41;43271 B13824.15;43442 B13824.16;36074 B13824.6\
    2;36534 B13824.56;36590 B13824.19;36729 B13824.20;42994 B13824.44;43211 B13824.45;43271 B13824\
    .23;43442 B13824.24;42995 B13824.63;43212 B13824.58;43272 B13824.27;43443 B13824.28;43558 B138\
    24.48;43583 B13824.49;43604 B13824.68;43623 B13824.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11847 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-900917) 67108864, degreeTerms% "11847 1;11849 \
    -1;35644 -1;35830 -1;36034 -1;36520 -1;36073 -1;36533 -1;36588 -1;36728 -1;40566 -2;42877 -2;4\
    2955 -2;43199 -2;42994 -2;43211 -2;43271 -2;43442 -2;43380 -1;43521 -1;43551 -1;43576 -1;4355\
    8 -1;43583 -1;43604 -1;43623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11849 B13824.50;35644 B13824.34;35830 B13824.35;36034 B13824.5;36520 B13824.6;36073 B13824.36;\
    36533 B13824.37;36588 B13824.7;36728 B13824.8;40566 B13824.38;42877 B13824.39;42955 B13824.13;\
    43199 B13824.14;42994 B13824.40;43211 B13824.41;43271 B13824.15;43442 B13824.16;40566 B13824.4\
    2;42877 B13824.43;42955 B13824.21;43199 B13824.22;42994 B13824.44;43211 B13824.45;43271 B13824\
    .23;43442 B13824.24;43380 B13824.46;43521 B13824.47;43551 B13824.67;43576 B13824.30;43558 B138\
    24.48;43583 B13824.49;43604 B13824.68;43623 B13824.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11847 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1011695) 67108864, degreeTerms% "11847 1;1\
    1848 -1;35645 -1;35831 -1;36036 -1;36522 -1;36074 -1;36534 -1;36590 -1;36729 -1;40566 -1;4\
    2877 -1;42955 -1;43199 -1;42994 -1;43211 -1;43271 -1;43442 -1;40580 -1;42878 -1;42956 -1;4\
    3200 -1;42995 -1;43212 -1;43272 -1;43443 -1;43380 -1;43521 -1;43551 -1;43576 -1;43558 -1;4\
    3583 -1;43604 -1;43623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11848 B13824.64;35645 B13824.65;35831 B13824.53;36036 B13824.9;36522 B13824.10;36074 B138\
      24.61;36534 B13824.54;36590 B13824.11;36729 B13824.12;40566 B13824.38;42877 B13824.39;42\
      955 B13824.13;43199 B13824.14;42994 B13824.40;43211 B13824.41;43271 B13824.15;43442 B138\
      24.16;40580 B13824.66;42878 B13824.57;42956 B13824.25;43200 B13824.26;42995 B13824.63;43\
      212 B13824.58;43272 B13824.27;43443 B13824.28;43380 B13824.46;43521 B13824.47;43551 B138\
      24.67;43576 B13824.30;43558 B13824.48;43583 B13824.49;43604 B13824.68;43623 B13824.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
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

end EN.Certificate.ReplayDegreeRows.Rows13824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13840


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11847 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1011695) 67108864, degreeTerms% "11847 1;11\
    848 -1;35645 -1;35831 -1;36036 -1;36522 -1;36074 -1;36534 -1;36590 -1;36729 -1;40566 -1;42\
    877 -1;42955 -1;43199 -1;42994 -1;43211 -1;43271 -1;43442 -1;40580 -1;42878 -1;42956 -1;43\
    200 -1;42995 -1;43212 -1;43272 -1;43443 -1;43380 -1;43521 -1;43551 -1;43576 -1;43558 -1;43\
    583 -1;43604 -1;43623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11848 B13824.64;35645 B13824.65;35831 B13824.53;36036 B13824.9;36522 B13824.10;36074 B138\
      24.61;36534 B13824.54;36590 B13824.11;36729 B13824.12;40566 B13824.38;42877 B13824.39;42\
      955 B13824.13;43199 B13824.14;42994 B13824.40;43211 B13824.41;43271 B13824.15;43442 B138\
      24.16;40580 B13824.66;42878 B13824.57;42956 B13824.25;43200 B13824.26;42995 B13824.63;43\
      212 B13824.58;43272 B13824.27;43443 B13824.28;43380 B13824.46;43521 B13824.47;43551 B138\
      24.67;43576 B13824.30;43558 B13824.48;43583 B13824.49;43604 B13824.68;43623 B13824.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11853 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-564691) 33554432, degreeTerms% "11853 1;11858 -\
    1;20919 -1;21449 -1;21453 -1;21541 -1;35832 -1;36523 -1;36530 -1;36730 -1;35833 -2;36524 -2;36\
    532 -2;36731 -2;42879 -2;43201 -2;43209 -2;43445 -2;42880 -1;43202 -1;43210 -1;43446 -1;43522 \
    -1;43578 -1;43582 -1;43624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11858 B13824.50;20919 B13824.51;21449 B13824.2;21453 B13824.52;21541 B13824.4;35832 B13824.35;\
    36523 B13824.6;36530 B13824.37;36730 B13824.8;35833 B13824.53;36524 B13824.10;36532 B13824.54;\
    36731 B13824.12;42879 B13824.39;43201 B13824.14;43209 B13824.41;43445 B13824.16;35833 B13824.5\
    5;36524 B13824.18;36532 B13824.56;36731 B13824.20;42879 B13824.43;43201 B13824.22;43209 B13824\
    .45;43445 B13824.24;42880 B13824.57;43202 B13824.26;43210 B13824.58;43446 B13824.28;43522 B138\
    24.47;43578 B13824.30;43582 B13824.49;43624 B13824.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11853 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1461379) 67108864, degreeTerms% "11853 1;11857 \
    -1;21046 -1;21449 -1;21481 -1;21541 -1;36040 -1;36523 -1;36592 -1;36730 -1;36041 -2;36524 -2;3\
    6594 -2;36731 -2;42960 -2;43201 -2;43275 -2;43445 -2;42961 -1;43202 -1;43276 -1;43446 -1;4355\
    2 -1;43578 -1;43606 -1;43624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11857 B13824.50;21046 B13824.1;21449 B13824.2;21481 B13824.3;21541 B13824.4;36040 B13824.5;365\
    23 B13824.6;36592 B13824.7;36730 B13824.8;36041 B13824.9;36524 B13824.10;36594 B13824.11;3673\
    1 B13824.12;42960 B13824.13;43201 B13824.14;43275 B13824.15;43445 B13824.16;36041 B13824.17;36\
    524 B13824.18;36594 B13824.19;36731 B13824.20;42960 B13824.21;43201 B13824.22;43275 B13824.23;\
    43445 B13824.24;42961 B13824.25;43202 B13824.26;43276 B13824.27;43446 B13824.28;43552 B13824.6\
    7;43578 B13824.30;43606 B13824.68;43624 B13824.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11853 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-845197) 33554432, degreeTerms% "11853 1;11856 -\
    1;21050 -1;21453 -1;21481 -1;21541 -1;36046 -1;36530 -1;36592 -1;36730 -1;36062 -2;36532 -2;36\
    594 -2;36731 -2;42975 -2;43209 -2;43275 -2;43445 -2;42985 -1;43210 -1;43276 -1;43446 -1;43556 \
    -1;43582 -1;43606 -1;43624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11856 B13824.50;21050 B13824.60;21453 B13824.52;21481 B13824.3;21541 B13824.4;36046 B13824.36;\
    36530 B13824.37;36592 B13824.7;36730 B13824.8;36062 B13824.61;36532 B13824.54;36594 B13824.11;\
    36731 B13824.12;42975 B13824.40;43209 B13824.41;43275 B13824.15;43445 B13824.16;36062 B13824.6\
    2;36532 B13824.56;36594 B13824.19;36731 B13824.20;42975 B13824.44;43209 B13824.45;43275 B13824\
    .23;43445 B13824.24;42985 B13824.63;43210 B13824.58;43276 B13824.27;43446 B13824.28;43556 B138\
    24.48;43582 B13824.49;43606 B13824.68;43624 B13824.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11853 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-435153) 16777216, degreeTerms% "11853 1;11855 -\
    1;35646 -1;35832 -1;36040 -1;36523 -1;36046 -1;36530 -1;36592 -1;36730 -1;40567 -2;42879 -2;42\
    960 -2;43201 -2;42975 -2;43209 -2;43275 -2;43445 -2;43381 -1;43522 -1;43552 -1;43578 -1;43556 \
    -1;43582 -1;43606 -1;43624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11855 B13824.50;35646 B13824.34;35832 B13824.35;36040 B13824.5;36523 B13824.6;36046 B13824.36;\
    36530 B13824.37;36592 B13824.7;36730 B13824.8;40567 B13824.69;42879 B13824.39;42960 B13824.13;\
    43201 B13824.14;42975 B13824.40;43209 B13824.41;43275 B13824.15;43445 B13824.16;40567 B13824.7\
    0;42879 B13824.43;42960 B13824.21;43201 B13824.22;42975 B13824.44;43209 B13824.45;43275 B13824\
    .23;43445 B13824.24;43381 B13824.71;43522 B13824.47;43552 B13824.67;43578 B13824.30;43556 B138\
    24.48;43582 B13824.49;43606 B13824.68;43624 B13824.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11853 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1803441) 67108864, degreeTerms% "11853 1;11\
    854 -1;35647 -1;35833 -1;36041 -1;36524 -1;36062 -1;36532 -1;36594 -1;36731 -1;40567 -1;42\
    879 -1;42960 -1;43201 -1;42975 -1;43209 -1;43275 -1;43445 -1;40581 -1;42880 -1;42961 -1;43\
    202 -1;42985 -1;43210 -1;43276 -1;43446 -1;43381 -1;43522 -1;43552 -1;43578 -1;43556 -1;43\
    582 -1;43606 -1;43624 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11854 B13824.64;35647 B13824.65;35833 B13824.53;36041 B13824.9;36524 B13824.10;36062 B138\
      24.61;36532 B13824.54;36594 B13824.11;36731 B13824.12;40567 B13824.69;42879 B13824.39;42\
      960 B13824.13;43201 B13824.14;42975 B13824.40;43209 B13824.41;43275 B13824.15;43445 B138\
      24.16;40581 B13824.66;42880 B13824.57;42961 B13824.25;43202 B13824.26;42985 B13824.63;43\
      210 B13824.58;43276 B13824.27;43446 B13824.28;43381 B13824.71;43522 B13824.47;43552 B138\
      24.67;43578 B13824.30;43556 B13824.48;43582 B13824.49;43606 B13824.68;43624 B13824.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1803441) 67108864, degreeTerms% "11853 1;11\
    854 -1;35647 -1;35833 -1;36041 -1;36524 -1;36062 -1;36532 -1;36594 -1;36731 -1;40567 -1;42\
    879 -1;42960 -1;43201 -1;42975 -1;43209 -1;43275 -1;43445 -1;40581 -1;42880 -1;42961 -1;43\
    202 -1;42985 -1;43210 -1;43276 -1;43446 -1;43381 -1;43522 -1;43552 -1;43578 -1;43556 -1;43\
    582 -1;43606 -1;43624 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11859 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2302885) 67108864, degreeTerms% "11859 1;11863 \
    -1;20920 -1;21456 -2;21542 -1;35835 -1;36536 -2;36733 -1;35846 -2;36553 -4;36740 -2;42872 -2;4\
    3223 -4;43455 -2;42882 -1;43235 -2;43464 -1;43518 -1;43584 -2;43625 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11863 B13824.50;20920 B13824.51;21456 B13824.2;21456 B13824.52;21542 B13824.4;35835 B13824.35;\
    36536 B13824.6;36536 B13824.37;36733 B13824.8;35846 B13824.53;36553 B13824.10;36553 B13824.54;\
    36740 B13824.12;42872 B13824.72;43223 B13824.14;43223 B13824.41;43455 B13824.16;35846 B13824.5\
    5;36553 B13824.18;36553 B13824.56;36740 B13824.20;42872 B13824.73;43223 B13824.22;43223 B13824\
    .45;43455 B13824.24;42882 B13824.74;43235 B13824.26;43235 B13824.58;43464 B13824.28;43518 B138\
    24.59;43584 B13824.30;43584 B13824.49;43625 B13824.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11859 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1620005) 67108864, degreeTerms% "11859 1;11862 \
    -1;21062 -1;21456 -1;21495 -1;21542 -1;36076 -1;36536 -1;36622 -1;36733 -1;36081 -2;36553 -2;3\
    6625 -2;36740 -2;42997 -2;43223 -2;43305 -2;43455 -2;43005 -1;43235 -1;43310 -1;43464 -1;4355\
    9 -1;43584 -1;43607 -1;43625 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11862 B13824.0;21062 B13824.1;21456 B13824.2;21495 B13824.3;21542 B13824.4;36076 B13824.5;3653\
    6 B13824.6;36622 B13824.7;36733 B13824.8;36081 B13824.9;36553 B13824.10;36625 B13824.11;36740 \
    B13824.12;42997 B13824.13;43223 B13824.14;43305 B13824.15;43455 B13824.16;36081 B13824.17;3655\
    3 B13824.18;36625 B13824.19;36740 B13824.20;42997 B13824.21;43223 B13824.22;43305 B13824.23;43\
    455 B13824.24;43005 B13824.25;43235 B13824.26;43310 B13824.27;43464 B13824.28;43559 B13824.29;\
    43584 B13824.30;43607 B13824.31;43625 B13824.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1620005) 67108864, degreeTerms% "11859 1;11862 \
    -1;21062 -1;21456 -1;21495 -1;21542 -1;36076 -1;36536 -1;36622 -1;36733 -1;36081 -2;36553 -2;3\
    6625 -2;36740 -2;42997 -2;43223 -2;43305 -2;43455 -2;43005 -1;43235 -1;43310 -1;43464 -1;4355\
    9 -1;43584 -1;43607 -1;43625 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11859 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1750903) 67108864, degreeTerms% "11859 1;1\
    1861 -1;35649 -1;35835 -1;36076 -2;36536 -2;36622 -1;36733 -1;40550 -2;42872 -2;42997 -4;4\
    3223 -4;43305 -2;43455 -2;43367 -1;43518 -1;43559 -2;43584 -2;43607 -1;43625 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11861 B13824.50;35649 B13824.34;35835 B13824.35;36076 B13824.5;36536 B13824.6;36076 B13824.36;\
    36536 B13824.37;36622 B13824.7;36733 B13824.8;40550 B13824.38;42872 B13824.72;42997 B13824.13;\
    43223 B13824.14;42997 B13824.40;43223 B13824.41;43305 B13824.15;43455 B13824.16;40550 B13824.4\
    2;42872 B13824.73;42997 B13824.21;43223 B13824.22;42997 B13824.44;43223 B13824.45;43305 B13824\
    .23;43455 B13824.24;43367 B13824.46;43518 B13824.59;43559 B13824.29;43584 B13824.30;43559 B138\
    24.48;43584 B13824.49;43607 B13824.31;43625 B13824.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11859 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-338029) 16777216, degreeTerms% "11859 1;11860 \
    -1;35654 -1;35846 -1;36081 -2;36553 -2;36625 -1;36740 -1;40550 -1;42872 -1;42997 -2;43223 -2;4\
    3305 -1;43455 -1;40575 -1;42882 -1;43005 -2;43235 -2;43310 -1;43464 -1;43367 -1;43518 -1;4355\
    9 -2;43584 -2;43607 -1;43625 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11860 B13824.64;35654 B13824.65;35846 B13824.53;36081 B13824.9;36553 B13824.10;36081 B138\
      24.61;36553 B13824.54;36625 B13824.11;36740 B13824.12;40550 B13824.38;42872 B13824.72;42\
      997 B13824.13;43223 B13824.14;42997 B13824.40;43223 B13824.41;43305 B13824.15;43455 B138\
      24.16;40575 B13824.66;42882 B13824.74;43005 B13824.25;43235 B13824.26;43005 B13824.63;43\
      235 B13824.58;43310 B13824.27;43464 B13824.28;43367 B13824.46;43518 B13824.59;43559 B138\
      24.29;43584 B13824.30;43559 B13824.48;43584 B13824.49;43607 B13824.31;43625 B13824.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-338029) 16777216, degreeTerms% "11859 1;11860 \
    -1;35654 -1;35846 -1;36081 -2;36553 -2;36625 -1;36740 -1;40550 -1;42872 -1;42997 -2;43223 -2;4\
    3305 -1;43455 -1;40575 -1;42882 -1;43005 -2;43235 -2;43310 -1;43464 -1;43367 -1;43518 -1;4355\
    9 -2;43584 -2;43607 -1;43625 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11864 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-194665) 16777216, degreeTerms% "11864 1;11868 \
    -1;20921 -1;21457 -2;21543 -1;35837 -2;36538 -4;36735 -2;42873 -1;43224 -2;43456 -1;35847 -1;3\
    6554 -2;36741 -1;42874 -2;43225 -4;43457 -2;43519 -1;43585 -2;43626 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11868 B13824.50;20921 B13824.51;21457 B13824.2;21457 B13824.52;21543 B13824.4;35837 B13824.35;\
    36538 B13824.6;36538 B13824.37;36735 B13824.8;35837 B13824.53;36538 B13824.10;36538 B13824.54;\
    36735 B13824.12;42873 B13824.72;43224 B13824.14;43224 B13824.41;43456 B13824.16;35847 B13824.5\
    5;36554 B13824.18;36554 B13824.56;36741 B13824.20;42874 B13824.73;43225 B13824.22;43225 B13824\
    .45;43457 B13824.24;42874 B13824.74;43225 B13824.26;43225 B13824.58;43457 B13824.28;43519 B138\
    24.59;43585 B13824.30;43585 B13824.49;43626 B13824.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11864 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1367943) 67108864, degreeTerms% "11864 1;1\
    1867 -1;21063 -1;21457 -1;21496 -1;21543 -1;36077 -2;36538 -2;36623 -2;36735 -2;42998 -1;4\
    3224 -1;43306 -1;43456 -1;36082 -1;36554 -1;36626 -1;36741 -1;42999 -2;43225 -2;43307 -2;4\
    3457 -2;43560 -1;43585 -1;43608 -1;43626 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11867 B13824.0;21063 B13824.1;21457 B13824.2;21496 B13824.3;21543 B13824.4;36077 B13824.5;3653\
    8 B13824.6;36623 B13824.7;36735 B13824.8;36077 B13824.9;36538 B13824.10;36623 B13824.11;36735 \
    B13824.12;42998 B13824.13;43224 B13824.14;43306 B13824.15;43456 B13824.16;36082 B13824.17;3655\
    4 B13824.18;36626 B13824.19;36741 B13824.20;42999 B13824.21;43225 B13824.22;43307 B13824.23;43\
    457 B13824.24;42999 B13824.25;43225 B13824.26;43307 B13824.27;43457 B13824.28;43560 B13824.29;\
    43585 B13824.30;43608 B13824.31;43626 B13824.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1367943) 67108864, degreeTerms% "11864 1;1\
    1867 -1;21063 -1;21457 -1;21496 -1;21543 -1;36077 -2;36538 -2;36623 -2;36735 -2;42998 -1;4\
    3224 -1;43306 -1;43456 -1;36082 -1;36554 -1;36626 -1;36741 -1;42999 -2;43225 -2;43307 -2;4\
    3457 -2;43560 -1;43585 -1;43608 -1;43626 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13856


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11864 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-83813) 4194304, degreeTerms% "11864 1;1186\
    6 -1;35650 -1;35837 -1;36077 -2;36538 -2;36623 -1;36735 -1;40553 -1;42873 -1;42998 -2;4322\
    4 -2;43306 -1;43456 -1;40556 -1;42874 -1;42999 -2;43225 -2;43307 -1;43457 -1;43370 -1;4351\
    9 -1;43560 -2;43585 -2;43608 -1;43626 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11866 B13824.75;35650 B13824.34;35837 B13824.35;36077 B13824.5;36538 B13824.6;36077 B13824.36;\
    36538 B13824.37;36623 B13824.7;36735 B13824.8;40553 B13824.38;42873 B13824.72;42998 B13824.13;\
    43224 B13824.14;42998 B13824.40;43224 B13824.41;43306 B13824.15;43456 B13824.16;40556 B13824.4\
    2;42874 B13824.73;42999 B13824.21;43225 B13824.22;42999 B13824.44;43225 B13824.45;43307 B13824\
    .23;43457 B13824.24;43370 B13824.46;43519 B13824.59;43560 B13824.29;43585 B13824.30;43560 B138\
    24.48;43585 B13824.49;43608 B13824.31;43626 B13824.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-83813) 4194304, degreeTerms% "11864 1;1186\
    6 -1;35650 -1;35837 -1;36077 -2;36538 -2;36623 -1;36735 -1;40553 -1;42873 -1;42998 -2;4322\
    4 -2;43306 -1;43456 -1;40556 -1;42874 -1;42999 -2;43225 -2;43307 -1;43457 -1;43370 -1;4351\
    9 -1;43560 -2;43585 -2;43608 -1;43626 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11864 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1864283) 67108864, degreeTerms% "11864 1;11865 \
    -1;35655 -1;35847 -1;36082 -2;36554 -2;36626 -1;36741 -1;40556 -2;42874 -2;42999 -4;43225 -4;4\
    3307 -2;43457 -2;43370 -1;43519 -1;43560 -2;43585 -2;43608 -1;43626 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11865 B13824.50;35655 B13824.76;35847 B13824.55;36082 B13824.17;36554 B13824.18;36082 B13824.6\
    2;36554 B13824.56;36626 B13824.19;36741 B13824.20;40556 B13824.42;42874 B13824.73;42999 B13824\
    .21;43225 B13824.22;42999 B13824.44;43225 B13824.45;43307 B13824.23;43457 B13824.24;40556 B138\
    24.66;42874 B13824.74;42999 B13824.25;43225 B13824.26;42999 B13824.63;43225 B13824.58;43307 B1\
    3824.27;43457 B13824.28;43370 B13824.46;43519 B13824.59;43560 B13824.29;43585 B13824.30;43560 \
    B13824.48;43585 B13824.49;43608 B13824.31;43626 B13824.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11869 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-989169) 33554432, degreeTerms% "11869 1;11874 -\
    1;20923 -1;21459 -1;21462 -1;21544 -1;35838 -1;36539 -1;36542 -1;36736 -1;35849 -2;36557 -2;36\
    560 -2;36743 -2;42877 -2;43227 -2;43230 -2;43459 -2;42886 -1;43238 -1;43240 -1;43467 -1;43521 \
    -1;43587 -1;43589 -1;43629 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11874 B13824.50;20923 B13824.51;21459 B13824.2;21462 B13824.52;21544 B13824.4;35838 B13824.35;\
    36539 B13824.6;36542 B13824.37;36736 B13824.8;35849 B13824.53;36557 B13824.10;36560 B13824.54;\
    36743 B13824.12;42877 B13824.72;43227 B13824.14;43230 B13824.41;43459 B13824.16;35849 B13824.5\
    5;36557 B13824.18;36560 B13824.56;36743 B13824.20;42877 B13824.73;43227 B13824.22;43230 B13824\
    .45;43459 B13824.24;42886 B13824.74;43238 B13824.26;43240 B13824.58;43467 B13824.28;43521 B138\
    24.59;43587 B13824.30;43589 B13824.49;43629 B13824.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11869 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1661385) 67108864, degreeTerms% "11869 1;11873 \
    -1;21051 -1;21459 -1;21490 -1;21544 -1;36047 -1;36539 -1;36604 -1;36736 -1;36064 -2;36557 -2;3\
    6619 -2;36743 -2;42976 -2;43227 -2;43295 -2;43459 -2;42987 -1;43238 -1;43303 -1;43467 -1;4356\
    1 -1;43587 -1;43611 -1;43629 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11873 B13824.50;21051 B13824.1;21459 B13824.2;21490 B13824.3;21544 B13824.4;36047 B13824.5;365\
    39 B13824.6;36604 B13824.7;36736 B13824.8;36064 B13824.9;36557 B13824.10;36619 B13824.11;3674\
    3 B13824.12;42976 B13824.13;43227 B13824.14;43295 B13824.15;43459 B13824.16;36064 B13824.17;36\
    557 B13824.18;36619 B13824.19;36743 B13824.20;42976 B13824.21;43227 B13824.22;43295 B13824.23;\
    43459 B13824.24;42987 B13824.25;43238 B13824.26;43303 B13824.27;43467 B13824.28;43561 B13824.2\
    9;43587 B13824.30;43611 B13824.68;43629 B13824.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11869 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1696007) 67108864, degreeTerms% "11869 1;11872 \
    -1;21064 -1;21462 -1;21490 -1;21544 -1;36078 -1;36542 -1;36604 -1;36736 -1;36084 -2;36560 -2;3\
    6619 -2;36743 -2;43000 -2;43230 -2;43295 -2;43459 -2;43007 -1;43240 -1;43303 -1;43467 -1;4356\
    5 -1;43589 -1;43611 -1;43629 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11872 B13824.50;21064 B13824.60;21462 B13824.52;21490 B13824.3;21544 B13824.4;36078 B13824.36;\
    36542 B13824.37;36604 B13824.7;36736 B13824.8;36084 B13824.61;36560 B13824.54;36619 B13824.11;\
    36743 B13824.12;43000 B13824.40;43230 B13824.41;43295 B13824.15;43459 B13824.16;36084 B13824.6\
    2;36560 B13824.56;36619 B13824.19;36743 B13824.20;43000 B13824.44;43230 B13824.45;43295 B13824\
    .23;43459 B13824.24;43007 B13824.63;43240 B13824.58;43303 B13824.27;43467 B13824.28;43565 B138\
    24.48;43589 B13824.49;43611 B13824.68;43629 B13824.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11869 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1414943) 67108864, degreeTerms% "11869 1;11871 \
    -1;35651 -1;35838 -1;36047 -1;36539 -1;36078 -1;36542 -1;36604 -1;36736 -1;40551 -2;42877 -2;4\
    2976 -2;43227 -2;43000 -2;43230 -2;43295 -2;43459 -2;43368 -1;43521 -1;43561 -1;43587 -1;4356\
    5 -1;43589 -1;43611 -1;43629 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11871 B13824.50;35651 B13824.34;35838 B13824.35;36047 B13824.5;36539 B13824.6;36078 B13824.36;\
    36542 B13824.37;36604 B13824.7;36736 B13824.8;40551 B13824.38;42877 B13824.72;42976 B13824.13;\
    43227 B13824.14;43000 B13824.40;43230 B13824.41;43295 B13824.15;43459 B13824.16;40551 B13824.4\
    2;42877 B13824.73;42976 B13824.21;43227 B13824.22;43000 B13824.44;43230 B13824.45;43295 B13824\
    .23;43459 B13824.24;43368 B13824.46;43521 B13824.59;43561 B13824.29;43587 B13824.30;43565 B138\
    24.48;43589 B13824.49;43611 B13824.68;43629 B13824.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11869 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1008897) 33554432, degreeTerms% "11869 1;11\
    870 -1;35657 -1;35849 -1;36064 -1;36557 -1;36084 -1;36560 -1;36619 -1;36743 -1;40551 -1;42\
    877 -1;42976 -1;43227 -1;43000 -1;43230 -1;43295 -1;43459 -1;40577 -1;42886 -1;42987 -1;43\
    238 -1;43007 -1;43240 -1;43303 -1;43467 -1;43368 -1;43521 -1;43561 -1;43587 -1;43565 -1;43\
    589 -1;43611 -1;43629 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11870 B13824.64;35657 B13824.65;35849 B13824.53;36064 B13824.9;36557 B13824.10;36084 B138\
      24.61;36560 B13824.54;36619 B13824.11;36743 B13824.12;40551 B13824.38;42877 B13824.72;42\
      976 B13824.13;43227 B13824.14;43000 B13824.40;43230 B13824.41;43295 B13824.15;43459 B138\
      24.16;40577 B13824.66;42886 B13824.74;42987 B13824.25;43238 B13824.26;43007 B13824.63;43\
      240 B13824.58;43303 B13824.27;43467 B13824.28;43368 B13824.46;43521 B13824.59;43561 B138\
      24.29;43587 B13824.30;43565 B13824.48;43589 B13824.49;43611 B13824.68;43629 B13824.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1008897) 33554432, degreeTerms% "11869 1;11\
    870 -1;35657 -1;35849 -1;36064 -1;36557 -1;36084 -1;36560 -1;36619 -1;36743 -1;40551 -1;42\
    877 -1;42976 -1;43227 -1;43000 -1;43230 -1;43295 -1;43459 -1;40577 -1;42886 -1;42987 -1;43\
    238 -1;43007 -1;43240 -1;43303 -1;43467 -1;43368 -1;43521 -1;43561 -1;43587 -1;43565 -1;43\
    589 -1;43611 -1;43629 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11875 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1079239) 33554432, degreeTerms% "11875 1;11\
    881 -1;20924 -1;21460 -1;21463 -1;21545 -1;35839 -1;36541 -1;36543 -1;36738 -1;35848 -1;36\
    555 -1;36559 -1;36742 -1;42879 -1;43228 -1;43231 -1;43460 -1;35850 -1;36558 -1;36561 -1;36\
    744 -1;42881 -1;43229 -1;43232 -1;43461 -1;42884 -1;43237 -1;43239 -1;43466 -1;43522 -1;43\
    588 -1;43590 -1;43630 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11881 B13824.50;20924 B13824.51;21460 B13824.2;21463 B13824.52;21545 B13824.4;35839 B13824.35;\
    36541 B13824.6;36543 B13824.37;36738 B13824.8;35848 B13824.53;36555 B13824.10;36559 B13824.54;\
    36742 B13824.12;42879 B13824.72;43228 B13824.14;43231 B13824.41;43460 B13824.16;35850 B13824.5\
    5;36558 B13824.18;36561 B13824.56;36744 B13824.20;42881 B13824.73;43229 B13824.22;43232 B13824\
    .45;43461 B13824.24;42884 B13824.74;43237 B13824.26;43239 B13824.58;43466 B13824.28;43522 B138\
    24.59;43588 B13824.30;43590 B13824.49;43630 B13824.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11875 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-796361) 33554432, degreeTerms% "11875 1;11\
    880 -1;21052 -1;21460 -1;21491 -1;21545 -1;36063 -1;36541 -1;36618 -1;36738 -1;36048 -1;36\
    555 -1;36605 -1;36742 -1;42977 -1;43228 -1;43296 -1;43460 -1;36065 -1;36558 -1;36620 -1;36\
    744 -1;42986 -1;43229 -1;43302 -1;43461 -1;42978 -1;43237 -1;43297 -1;43466 -1;43562 -1;43\
    588 -1;43612 -1;43630 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11880 B13824.50;21052 B13824.77;21460 B13824.2;21491 B13824.78;21545 B13824.4;36063 B1382\
      4.5;36541 B13824.6;36618 B13824.7;36738 B13824.8;36048 B13824.9;36555 B13824.10;36605 B1\
      3824.11;36742 B13824.12;42977 B13824.79;43228 B13824.14;43296 B13824.80;43460 B13824.16;\
      36065 B13824.81;36558 B13824.18;36620 B13824.82;36744 B13824.20;42986 B13824.21;43229 B1\
      3824.22;43302 B13824.23;43461 B13824.24;42978 B13824.25;43237 B13824.26;43297 B13824.27;\
      43466 B13824.28;43562 B13824.29;43588 B13824.30;43612 B13824.83;43630 B13824.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11875 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1600201) 67108864, degreeTerms% "11875 1;1\
    1879 -1;21065 -1;21463 -1;21491 -1;21545 -1;36079 -1;36543 -1;36618 -1;36738 -1;36083 -1;3\
    6559 -1;36605 -1;36742 -1;43001 -1;43231 -1;43296 -1;43460 -1;36085 -1;36561 -1;36620 -1;3\
    6744 -1;43002 -1;43232 -1;43302 -1;43461 -1;43006 -1;43239 -1;43297 -1;43466 -1;43566 -1;4\
    3590 -1;43612 -1;43630 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11879 B13824.50;21065 B13824.60;21463 B13824.52;21491 B13824.78;21545 B13824.4;36079 B138\
      24.36;36543 B13824.37;36618 B13824.7;36738 B13824.8;36083 B13824.61;36559 B13824.54;3660\
      5 B13824.11;36742 B13824.12;43001 B13824.40;43231 B13824.41;43296 B13824.80;43460 B13824\
      .16;36085 B13824.62;36561 B13824.56;36620 B13824.82;36744 B13824.20;43002 B13824.44;4323\
      2 B13824.45;43302 B13824.23;43461 B13824.24;43006 B13824.63;43239 B13824.58;43297 B13824\
      .27;43466 B13824.28;43566 B13824.48;43590 B13824.49;43612 B13824.83;43630 B13824.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11875 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-631681) 33554432, degreeTerms% "11875 1;11\
    878 -1;35652 -1;35839 -1;36063 -1;36541 -1;36079 -1;36543 -1;36618 -1;36738 -1;40554 -1;42\
    879 -1;42977 -1;43228 -1;43001 -1;43231 -1;43296 -1;43460 -1;40558 -1;42881 -1;42986 -1;43\
    229 -1;43002 -1;43232 -1;43302 -1;43461 -1;43371 -1;43522 -1;43562 -1;43588 -1;43566 -1;43\
    590 -1;43612 -1;43630 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11878 B13824.50;35652 B13824.34;35839 B13824.35;36063 B13824.5;36541 B13824.6;36079 B13824.36;\
    36543 B13824.37;36618 B13824.7;36738 B13824.8;40554 B13824.38;42879 B13824.72;42977 B13824.79;\
    43228 B13824.14;43001 B13824.40;43231 B13824.41;43296 B13824.80;43460 B13824.16;40558 B13824.4\
    2;42881 B13824.73;42986 B13824.21;43229 B13824.22;43002 B13824.44;43232 B13824.45;43302 B13824\
    .23;43461 B13824.24;43371 B13824.46;43522 B13824.59;43562 B13824.29;43588 B13824.30;43566 B138\
    24.48;43590 B13824.49;43612 B13824.83;43630 B13824.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11875 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-386033) 16777216, degreeTerms% "11875 1;11\
    877 -1;35656 -1;35848 -1;36048 -1;36555 -1;36083 -1;36559 -1;36605 -1;36742 -1;40554 -1;42\
    879 -1;42977 -1;43228 -1;43001 -1;43231 -1;43296 -1;43460 -1;40565 -1;42884 -1;42978 -1;43\
    237 -1;43006 -1;43239 -1;43297 -1;43466 -1;43371 -1;43522 -1;43562 -1;43588 -1;43566 -1;43\
    590 -1;43612 -1;43630 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11877 B13824.50;35656 B13824.65;35848 B13824.53;36048 B13824.9;36555 B13824.10;36083 B138\
      24.61;36559 B13824.54;36605 B13824.11;36742 B13824.12;40554 B13824.38;42879 B13824.72;42\
      977 B13824.79;43228 B13824.14;43001 B13824.40;43231 B13824.41;43296 B13824.80;43460 B138\
      24.16;40565 B13824.66;42884 B13824.74;42978 B13824.25;43237 B13824.26;43006 B13824.63;43\
      239 B13824.58;43297 B13824.27;43466 B13824.28;43371 B13824.46;43522 B13824.59;43562 B138\
      24.29;43588 B13824.30;43566 B13824.48;43590 B13824.49;43612 B13824.83;43630 B13824.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11875 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-797725) 33554432, degreeTerms% "11875 1;11\
    876 -1;35658 -1;35850 -1;36065 -1;36558 -1;36085 -1;36561 -1;36620 -1;36744 -1;40558 -1;42\
    881 -1;42986 -1;43229 -1;43002 -1;43232 -1;43302 -1;43461 -1;40565 -1;42884 -1;42978 -1;43\
    237 -1;43006 -1;43239 -1;43297 -1;43466 -1;43371 -1;43522 -1;43562 -1;43588 -1;43566 -1;43\
    590 -1;43612 -1;43630 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11876 B13824.50;35658 B13824.76;35850 B13824.55;36065 B13824.81;36558 B13824.18;36085 B13824.6\
    2;36561 B13824.56;36620 B13824.82;36744 B13824.20;40558 B13824.42;42881 B13824.73;42986 B13824\
    .21;43229 B13824.22;43002 B13824.44;43232 B13824.45;43302 B13824.23;43461 B13824.24;40565 B138\
    24.66;42884 B13824.74;42978 B13824.25;43237 B13824.26;43006 B13824.63;43239 B13824.58;43297 B1\
    3824.27;43466 B13824.28;43371 B13824.46;43522 B13824.59;43562 B13824.29;43588 B13824.30;43566 \
    B13824.48;43590 B13824.49;43612 B13824.83;43630 B13824.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11882 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2020069) 67108864, degreeTerms% "11882 1;1\
    1887 -1;20927 -1;21468 -1;21475 -1;21546 -1;35852 -1;36563 -1;36580 -1;36746 -1;35857 -2;3\
    6574 -2;36583 -2;36753 -2;42887 -2;43248 -2;43260 -2;43476 -2;42892 -1;43256 -1;43265 -1;4\
    3484 -1;43523 -1;43594 -1;43600 -1;43631 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11887 B13824.50;20927 B13824.51;21468 B13824.2;21475 B13824.52;21546 B13824.4;35852 B13824.35;\
    36563 B13824.6;36580 B13824.37;36746 B13824.8;35857 B13824.53;36574 B13824.10;36583 B13824.54;\
    36753 B13824.12;42887 B13824.39;43248 B13824.14;43260 B13824.41;43476 B13824.16;35857 B13824.5\
    5;36574 B13824.18;36583 B13824.56;36753 B13824.20;42887 B13824.43;43248 B13824.22;43260 B13824\
    .45;43476 B13824.24;42892 B13824.57;43256 B13824.26;43265 B13824.58;43484 B13824.28;43523 B138\
    24.59;43594 B13824.30;43600 B13824.49;43631 B13824.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13872


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11882 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-588625) 16777216, degreeTerms% "11882 1;11886 -\
    1;21047 -1;21468 -1;21484 -1;21546 -1;36043 -1;36563 -1;36598 -1;36746 -1;36060 -2;36574 -2;36\
    614 -2;36753 -2;42972 -2;43248 -2;43289 -2;43476 -2;42984 -1;43256 -1;43300 -1;43484 -1;43559 \
    -1;43594 -1;43607 -1;43631 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11886 B13824.50;21047 B13824.1;21468 B13824.2;21484 B13824.3;21546 B13824.4;36043 B13824.5;365\
    63 B13824.6;36598 B13824.7;36746 B13824.8;36060 B13824.9;36574 B13824.10;36614 B13824.11;3675\
    3 B13824.12;42972 B13824.13;43248 B13824.14;43289 B13824.15;43476 B13824.16;36060 B13824.17;36\
    574 B13824.18;36614 B13824.19;36753 B13824.20;42972 B13824.21;43248 B13824.22;43289 B13824.23;\
    43476 B13824.24;42984 B13824.25;43256 B13824.26;43300 B13824.27;43484 B13824.28;43559 B13824.6\
    7;43594 B13824.30;43607 B13824.68;43631 B13824.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11882 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2714173) 67108864, degreeTerms% "11882 1;11885 \
    -1;21066 -1;21475 -1;21484 -1;21546 -1;36087 -1;36580 -1;36598 -1;36746 -1;36090 -2;36583 -2;3\
    6614 -2;36753 -2;43009 -2;43260 -2;43289 -2;43476 -2;43014 -1;43265 -1;43300 -1;43484 -1;4356\
    7 -1;43600 -1;43607 -1;43631 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11885 B13824.50;21066 B13824.60;21475 B13824.52;21484 B13824.3;21546 B13824.4;36087 B13824.36;\
    36580 B13824.37;36598 B13824.7;36746 B13824.8;36090 B13824.61;36583 B13824.54;36614 B13824.11;\
    36753 B13824.12;43009 B13824.40;43260 B13824.41;43289 B13824.15;43476 B13824.16;36090 B13824.6\
    2;36583 B13824.56;36614 B13824.19;36753 B13824.20;43009 B13824.44;43260 B13824.45;43289 B13824\
    .23;43476 B13824.24;43014 B13824.63;43265 B13824.58;43300 B13824.27;43484 B13824.28;43567 B138\
    24.84;43600 B13824.49;43607 B13824.68;43631 B13824.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11882 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-61765) 2097152, degreeTerms% "11882 1;1188\
    4 -1;35660 -1;35852 -1;36043 -1;36563 -1;36087 -1;36580 -1;36598 -1;36746 -1;40559 -2;4288\
    7 -2;42972 -2;43248 -2;43009 -2;43260 -2;43289 -2;43476 -2;43374 -1;43523 -1;43559 -1;4359\
    4 -1;43567 -1;43600 -1;43607 -1;43631 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11884 B13824.50;35660 B13824.34;35852 B13824.35;36043 B13824.5;36563 B13824.6;36087 B13824.36;\
    36580 B13824.37;36598 B13824.7;36746 B13824.8;40559 B13824.38;42887 B13824.39;42972 B13824.13;\
    43248 B13824.14;43009 B13824.40;43260 B13824.41;43289 B13824.15;43476 B13824.16;40559 B13824.4\
    2;42887 B13824.43;42972 B13824.21;43248 B13824.22;43009 B13824.44;43260 B13824.45;43289 B13824\
    .23;43476 B13824.24;43374 B13824.46;43523 B13824.59;43559 B13824.67;43594 B13824.30;43567 B138\
    24.84;43600 B13824.49;43607 B13824.68;43631 B13824.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11882 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1334835) 33554432, degreeTerms% "11882 1;11\
    883 -1;35665 -1;35857 -1;36060 -1;36574 -1;36090 -1;36583 -1;36614 -1;36753 -1;40559 -1;42\
    887 -1;42972 -1;43248 -1;43009 -1;43260 -1;43289 -1;43476 -1;40582 -1;42892 -1;42984 -1;43\
    256 -1;43014 -1;43265 -1;43300 -1;43484 -1;43374 -1;43523 -1;43559 -1;43594 -1;43567 -1;43\
    600 -1;43607 -1;43631 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11883 B13824.64;35665 B13824.65;35857 B13824.53;36060 B13824.9;36574 B13824.10;36090 B138\
      24.61;36583 B13824.54;36614 B13824.11;36753 B13824.12;40559 B13824.38;42887 B13824.39;42\
      972 B13824.13;43248 B13824.14;43009 B13824.40;43260 B13824.41;43289 B13824.15;43476 B138\
      24.16;40582 B13824.66;42892 B13824.57;42984 B13824.25;43256 B13824.26;43014 B13824.63;43\
      265 B13824.58;43300 B13824.27;43484 B13824.28;43374 B13824.46;43523 B13824.59;43559 B138\
      24.67;43594 B13824.30;43567 B13824.84;43600 B13824.49;43607 B13824.68;43631 B13824.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1334835) 33554432, degreeTerms% "11882 1;11\
    883 -1;35665 -1;35857 -1;36060 -1;36574 -1;36090 -1;36583 -1;36614 -1;36753 -1;40559 -1;42\
    887 -1;42972 -1;43248 -1;43009 -1;43260 -1;43289 -1;43476 -1;40582 -1;42892 -1;42984 -1;43\
    256 -1;43014 -1;43265 -1;43300 -1;43484 -1;43374 -1;43523 -1;43559 -1;43594 -1;43567 -1;43\
    600 -1;43607 -1;43631 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11888 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (72055) 67108864, degreeTerms% "11888 1;1189\
    3 -1;20928 -1;21469 -1;21476 -1;21547 -1;35853 -2;36565 -2;36581 -2;36748 -2;42888 -1;4324\
    9 -1;43261 -1;43477 -1;35858 -1;36575 -1;36584 -1;36754 -1;42889 -2;43250 -2;43262 -2;4347\
    8 -2;43524 -1;43595 -1;43601 -1;43632 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11893 B13824.50;20928 B13824.51;21469 B13824.2;21476 B13824.52;21547 B13824.4;35853 B13824.35;\
    36565 B13824.6;36581 B13824.37;36748 B13824.8;35853 B13824.53;36565 B13824.10;36581 B13824.54;\
    36748 B13824.12;42888 B13824.39;43249 B13824.14;43261 B13824.41;43477 B13824.16;35858 B13824.5\
    5;36575 B13824.18;36584 B13824.56;36754 B13824.20;42889 B13824.43;43250 B13824.22;43262 B13824\
    .45;43478 B13824.24;42889 B13824.57;43250 B13824.26;43262 B13824.58;43478 B13824.28;43524 B138\
    24.47;43595 B13824.30;43601 B13824.49;43632 B13824.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11888 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (283449) 33554432, degreeTerms% "11888 1;1189\
    2 -1;21048 -1;21469 -1;21485 -1;21547 -1;36045 -2;36565 -2;36600 -2;36748 -2;42973 -1;4324\
    9 -1;43290 -1;43477 -1;36061 -1;36575 -1;36615 -1;36754 -1;42974 -2;43250 -2;43291 -2;4347\
    8 -2;43560 -1;43595 -1;43608 -1;43632 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11892 B13824.50;21048 B13824.1;21469 B13824.2;21485 B13824.3;21547 B13824.4;36045 B13824.5;365\
    65 B13824.6;36600 B13824.7;36748 B13824.8;36045 B13824.9;36565 B13824.10;36600 B13824.11;3674\
    8 B13824.12;42973 B13824.13;43249 B13824.14;43290 B13824.15;43477 B13824.16;36061 B13824.17;36\
    575 B13824.18;36615 B13824.19;36754 B13824.20;42974 B13824.21;43250 B13824.22;43291 B13824.23;\
    43478 B13824.24;42974 B13824.25;43250 B13824.26;43291 B13824.27;43478 B13824.28;43560 B13824.6\
    7;43595 B13824.30;43608 B13824.68;43632 B13824.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11888 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-748385) 67108864, degreeTerms% "11888 1;11891 -\
    1;21067 -1;21476 -1;21485 -1;21547 -1;36088 -2;36581 -2;36600 -2;36748 -2;43010 -1;43261 -1;43\
    290 -1;43477 -1;36091 -1;36584 -1;36615 -1;36754 -1;43011 -2;43262 -2;43291 -2;43478 -2;43568 \
    -1;43601 -1;43608 -1;43632 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11891 B13824.50;21067 B13824.60;21476 B13824.52;21485 B13824.3;21547 B13824.4;36088 B13824.36;\
    36581 B13824.37;36600 B13824.7;36748 B13824.8;36088 B13824.61;36581 B13824.54;36600 B13824.11;\
    36748 B13824.12;43010 B13824.40;43261 B13824.41;43290 B13824.15;43477 B13824.16;36091 B13824.6\
    2;36584 B13824.56;36615 B13824.19;36754 B13824.20;43011 B13824.44;43262 B13824.45;43291 B13824\
    .23;43478 B13824.24;43011 B13824.63;43262 B13824.58;43291 B13824.27;43478 B13824.28;43568 B138\
    24.84;43601 B13824.49;43608 B13824.68;43632 B13824.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11888 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-126613) 67108864, degreeTerms% "11888 1;11890 -\
    1;35661 -1;35853 -1;36045 -1;36565 -1;36088 -1;36581 -1;36600 -1;36748 -1;40562 -1;42888 -1;42\
    973 -1;43249 -1;43010 -1;43261 -1;43290 -1;43477 -1;40568 -1;42889 -1;42974 -1;43250 -1;43011 \
    -1;43262 -1;43291 -1;43478 -1;43377 -1;43524 -1;43560 -1;43595 -1;43568 -1;43601 -1;43608 -1;4\
    3632 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11890 B13824.75;35661 B13824.34;35853 B13824.35;36045 B13824.5;36565 B13824.6;36088 B13824.36;\
    36581 B13824.37;36600 B13824.7;36748 B13824.8;40562 B13824.38;42888 B13824.39;42973 B13824.13;\
    43249 B13824.14;43010 B13824.40;43261 B13824.41;43290 B13824.15;43477 B13824.16;40568 B13824.4\
    2;42889 B13824.43;42974 B13824.21;43250 B13824.22;43011 B13824.44;43262 B13824.45;43291 B13824\
    .23;43478 B13824.24;43377 B13824.46;43524 B13824.47;43560 B13824.67;43595 B13824.30;43568 B138\
    24.84;43601 B13824.49;43608 B13824.68;43632 B13824.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-126613) 67108864, degreeTerms% "11888 1;11890 -\
    1;35661 -1;35853 -1;36045 -1;36565 -1;36088 -1;36581 -1;36600 -1;36748 -1;40562 -1;42888 -1;42\
    973 -1;43249 -1;43010 -1;43261 -1;43290 -1;43477 -1;40568 -1;42889 -1;42974 -1;43250 -1;43011 \
    -1;43262 -1;43291 -1;43478 -1;43377 -1;43524 -1;43560 -1;43595 -1;43568 -1;43601 -1;43608 -1;4\
    3632 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11888 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-358375) 67108864, degreeTerms% "11888 1;11889 \
    -1;35666 -1;35858 -1;36061 -1;36575 -1;36091 -1;36584 -1;36615 -1;36754 -1;40568 -2;42889 -2;4\
    2974 -2;43250 -2;43011 -2;43262 -2;43291 -2;43478 -2;43377 -1;43524 -1;43560 -1;43595 -1;4356\
    8 -1;43601 -1;43608 -1;43632 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11889 B13824.50;35666 B13824.76;35858 B13824.55;36061 B13824.17;36575 B13824.18;36091 B13824.6\
    2;36584 B13824.56;36615 B13824.19;36754 B13824.20;40568 B13824.42;42889 B13824.43;42974 B13824\
    .21;43250 B13824.22;43011 B13824.44;43262 B13824.45;43291 B13824.23;43478 B13824.24;40568 B138\
    24.66;42889 B13824.57;42974 B13824.25;43250 B13824.26;43011 B13824.63;43262 B13824.58;43291 B1\
    3824.27;43478 B13824.28;43377 B13824.46;43524 B13824.47;43560 B13824.67;43595 B13824.30;43568 \
    B13824.84;43601 B13824.49;43608 B13824.68;43632 B13824.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11894 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4382903) 67108864, degreeTerms% "11894 1;1\
    1898 -1;20929 -1;21471 -2;21548 -1;35854 -1;36566 -2;36749 -1;35859 -2;36577 -4;36755 -2;4\
    2888 -2;43251 -4;43479 -2;42893 -1;43258 -2;43485 -1;43524 -1;43598 -2;43633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11898 B13824.50;20929 B13824.51;21471 B13824.2;21471 B13824.52;21548 B13824.4;35854 B13824.35;\
    36566 B13824.6;36566 B13824.37;36749 B13824.8;35859 B13824.53;36577 B13824.10;36577 B13824.54;\
    36755 B13824.12;42888 B13824.72;43251 B13824.14;43251 B13824.41;43479 B13824.16;35859 B13824.5\
    5;36577 B13824.18;36577 B13824.56;36755 B13824.20;42888 B13824.73;43251 B13824.22;43251 B13824\
    .45;43479 B13824.24;42893 B13824.57;43258 B13824.26;43258 B13824.58;43485 B13824.28;43524 B138\
    24.59;43598 B13824.30;43598 B13824.49;43633 B13824.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11894 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1043643) 33554432, degreeTerms% "11894 1;1\
    1897 -1;21053 -1;21471 -1;21487 -1;21548 -1;36049 -1;36566 -1;36601 -1;36749 -1;36067 -2;3\
    6577 -2;36616 -2;36755 -2;42979 -2;43251 -2;43292 -2;43479 -2;42989 -1;43258 -1;43301 -1;4\
    3485 -1;43563 -1;43598 -1;43609 -1;43633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11897 B13824.0;21053 B13824.1;21471 B13824.2;21487 B13824.3;21548 B13824.4;36049 B13824.5;3656\
    6 B13824.6;36601 B13824.7;36749 B13824.8;36067 B13824.9;36577 B13824.10;36616 B13824.11;36755 \
    B13824.12;42979 B13824.13;43251 B13824.14;43292 B13824.15;43479 B13824.16;36067 B13824.17;3657\
    7 B13824.18;36616 B13824.19;36755 B13824.20;42979 B13824.21;43251 B13824.22;43292 B13824.23;43\
    479 B13824.24;42989 B13824.25;43258 B13824.26;43301 B13824.27;43485 B13824.28;43563 B13824.67;\
    43598 B13824.30;43609 B13824.68;43633 B13824.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1043643) 33554432, degreeTerms% "11894 1;1\
    1897 -1;21053 -1;21471 -1;21487 -1;21548 -1;36049 -1;36566 -1;36601 -1;36749 -1;36067 -2;3\
    6577 -2;36616 -2;36755 -2;42979 -2;43251 -2;43292 -2;43479 -2;42989 -1;43258 -1;43301 -1;4\
    3485 -1;43563 -1;43598 -1;43609 -1;43633 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11894 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-386149) 33554432, degreeTerms% "11894 1;11896 \
    -1;35662 -1;35854 -1;36049 -2;36566 -2;36601 -1;36749 -1;40560 -2;42888 -2;42979 -4;43251 -4;4\
    3292 -2;43479 -2;43375 -1;43524 -1;43563 -2;43598 -2;43609 -1;43633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11896 B13824.50;35662 B13824.34;35854 B13824.35;36049 B13824.5;36566 B13824.6;36049 B13824.36;\
    36566 B13824.37;36601 B13824.7;36749 B13824.8;40560 B13824.38;42888 B13824.72;42979 B13824.13;\
    43251 B13824.14;42979 B13824.40;43251 B13824.41;43292 B13824.15;43479 B13824.16;40560 B13824.4\
    2;42888 B13824.73;42979 B13824.21;43251 B13824.22;42979 B13824.44;43251 B13824.45;43292 B13824\
    .23;43479 B13824.24;43375 B13824.46;43524 B13824.59;43563 B13824.67;43598 B13824.30;43563 B138\
    24.84;43598 B13824.49;43609 B13824.68;43633 B13824.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11894 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1284911) 67108864, degreeTerms% "11894 1;1\
    1895 -1;35667 -1;35859 -1;36067 -2;36577 -2;36616 -1;36755 -1;40560 -1;42888 -1;42979 -2;4\
    3251 -2;43292 -1;43479 -1;40583 -1;42893 -1;42989 -2;43258 -2;43301 -1;43485 -1;43375 -1;4\
    3524 -1;43563 -2;43598 -2;43609 -1;43633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11895 B13824.64;35667 B13824.65;35859 B13824.53;36067 B13824.9;36577 B13824.10;36067 B138\
      24.61;36577 B13824.54;36616 B13824.11;36755 B13824.12;40560 B13824.38;42888 B13824.72;42\
      979 B13824.13;43251 B13824.14;42979 B13824.40;43251 B13824.41;43292 B13824.15;43479 B138\
      24.16;40583 B13824.66;42893 B13824.57;42989 B13824.25;43258 B13824.26;42989 B13824.63;43\
      258 B13824.58;43301 B13824.27;43485 B13824.28;43375 B13824.46;43524 B13824.59;43563 B138\
      24.67;43598 B13824.30;43563 B13824.84;43598 B13824.49;43609 B13824.68;43633 B13824.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13872
end
end

/- ENReplay.Batches.Degree.B0217 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13888


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11894 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1284911) 67108864, degreeTerms% "11894 1;11895 \
    -1;35667 -1;35859 -1;36067 -2;36577 -2;36616 -1;36755 -1;40560 -1;42888 -1;42979 -2;43251 -2;4\
    3292 -1;43479 -1;40583 -1;42893 -1;42989 -2;43258 -2;43301 -1;43485 -1;43375 -1;43524 -1;4356\
    3 -2;43598 -2;43609 -1;43633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11895 B13824.64;35667 B13824.65;35859 B13824.53;36067 B13824.9;36577 B13824.10;36067 B138\
      24.61;36577 B13824.54;36616 B13824.11;36755 B13824.12;40560 B13824.38;42888 B13824.72;42\
      979 B13824.13;43251 B13824.14;42979 B13824.40;43251 B13824.41;43292 B13824.15;43479 B138\
      24.16;40583 B13824.66;42893 B13824.57;42989 B13824.25;43258 B13824.26;42989 B13824.63;43\
      258 B13824.58;43301 B13824.27;43485 B13824.28;43375 B13824.46;43524 B13824.59;43563 B138\
      24.67;43598 B13824.30;43563 B13824.84;43598 B13824.49;43609 B13824.68;43633 B13824.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-789409) 33554432, degreeTerms% "11899 1;11903 -\
    1;20930 -1;21472 -2;21549 -1;35855 -2;36567 -2;36576 -2;36751 -2;42890 -1;43252 -2;43480 -1;35\
    860 -1;36578 -2;36756 -1;42891 -2;43253 -2;43257 -2;43481 -2;43525 -1;43599 -2;43634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11903 B13824.50;20930 B13824.51;21472 B13824.2;21472 B13824.85;21549 B13824.4;35855 B13824.35;\
    36567 B13824.6;36576 B13824.37;36751 B13824.8;35855 B13824.86;36576 B13824.10;36567 B13824.54;\
    36751 B13824.87;42890 B13824.39;43252 B13824.14;43252 B13824.88;43480 B13824.16;35860 B13824.5\
    5;36578 B13824.18;36578 B13824.89;36756 B13824.20;42891 B13824.43;43253 B13824.22;43257 B13824\
    .45;43481 B13824.24;42891 B13824.90;43257 B13824.26;43253 B13824.58;43481 B13824.91;43525 B138\
    24.59;43599 B13824.30;43599 B13824.92;43634 B13824.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-990513) 33554432, degreeTerms% "11899 1;11902 -\
    1;21054 -1;21472 -1;21488 -1;21549 -1;36050 -1;36567 -1;36603 -2;36751 -2;36066 -1;36576 -1;42\
    980 -1;43252 -1;43293 -1;43480 -1;36068 -1;36578 -1;36617 -1;36756 -1;42981 -1;43253 -1;43294 \
    -2;43481 -2;42988 -1;43257 -1;43564 -1;43599 -1;43610 -1;43634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11902 B13824.93;21054 B13824.1;21472 B13824.2;21488 B13824.3;21549 B13824.4;36050 B13824.5;365\
    67 B13824.6;36603 B13824.7;36751 B13824.8;36066 B13824.9;36576 B13824.10;36603 B13824.94;3675\
    1 B13824.87;42980 B13824.13;43252 B13824.14;43293 B13824.15;43480 B13824.16;36068 B13824.17;36\
    578 B13824.18;36617 B13824.19;36756 B13824.20;42981 B13824.21;43253 B13824.22;43294 B13824.23;\
    43481 B13824.24;42988 B13824.25;43257 B13824.26;43294 B13824.95;43481 B13824.91;43564 B13824.6\
    7;43599 B13824.30;43610 B13824.68;43634 B13824.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-990513) 33554432, degreeTerms% "11899 1;11902 -\
    1;21054 -1;21472 -1;21488 -1;21549 -1;36066 -1;36576 -1;36603 -2;36751 -2;36050 -1;36567 -1;42\
    980 -1;43252 -1;43293 -1;43480 -1;36068 -1;36578 -1;36617 -1;36756 -1;42988 -1;43257 -1;43294 \
    -2;43481 -2;42981 -1;43253 -1;43564 -1;43599 -1;43610 -1;43634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11902 B13824.93;21054 B13824.1;21472 B13824.2;21488 B13824.3;21549 B13824.4;36050 B13824.5;365\
    67 B13824.6;36603 B13824.7;36751 B13824.8;36066 B13824.9;36576 B13824.10;36603 B13824.94;3675\
    1 B13824.87;42980 B13824.13;43252 B13824.14;43293 B13824.15;43480 B13824.16;36068 B13824.17;36\
    578 B13824.18;36617 B13824.19;36756 B13824.20;42981 B13824.21;43253 B13824.22;43294 B13824.23;\
    43481 B13824.24;42988 B13824.25;43257 B13824.26;43294 B13824.95;43481 B13824.91;43564 B13824.6\
    7;43599 B13824.30;43610 B13824.68;43634 B13824.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-130701) 8388608, degreeTerms% "11899 1;1190\
    1 -1;35663 -1;35855 -1;36050 -1;36567 -1;36066 -1;36576 -1;36603 -1;36751 -1;40563 -1;4289\
    0 -1;42980 -2;43252 -2;43293 -1;43480 -1;40569 -1;42891 -1;42981 -1;43253 -1;42988 -1;4325\
    7 -1;43294 -1;43481 -1;43378 -1;43525 -1;43564 -2;43599 -2;43610 -1;43634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11901 B13824.93;35663 B13824.34;35855 B13824.35;36050 B13824.5;36567 B13824.6;36066 B13824.36;\
    36576 B13824.37;36603 B13824.7;36751 B13824.8;40563 B13824.38;42890 B13824.39;42980 B13824.13;\
    43252 B13824.14;42980 B13824.96;43252 B13824.88;43293 B13824.15;43480 B13824.16;40569 B13824.4\
    2;42891 B13824.43;42981 B13824.21;43253 B13824.22;42988 B13824.44;43257 B13824.45;43294 B13824\
    .23;43481 B13824.24;43378 B13824.46;43525 B13824.59;43564 B13824.67;43599 B13824.30;43564 B138\
    24.97;43599 B13824.92;43610 B13824.68;43634 B13824.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-130701) 8388608, degreeTerms% "11899 1;1190\
    1 -1;35663 -1;35855 -1;36066 -1;36576 -1;36050 -1;36567 -1;36603 -1;36751 -1;40563 -1;4289\
    0 -1;42980 -2;43252 -2;43293 -1;43480 -1;40569 -1;42891 -1;42988 -1;43257 -1;42981 -1;4325\
    3 -1;43294 -1;43481 -1;43378 -1;43525 -1;43564 -2;43599 -2;43610 -1;43634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11901 B13824.93;35663 B13824.34;35855 B13824.35;36050 B13824.5;36567 B13824.6;36066 B13824.36;\
    36576 B13824.37;36603 B13824.7;36751 B13824.8;40563 B13824.38;42890 B13824.39;42980 B13824.13;\
    43252 B13824.14;42980 B13824.96;43252 B13824.88;43293 B13824.15;43480 B13824.16;40569 B13824.4\
    2;42891 B13824.43;42981 B13824.21;43253 B13824.22;42988 B13824.44;43257 B13824.45;43294 B13824\
    .23;43481 B13824.24;43378 B13824.46;43525 B13824.59;43564 B13824.67;43599 B13824.30;43564 B138\
    24.97;43599 B13824.92;43610 B13824.68;43634 B13824.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-379023) 16777216, degreeTerms% "11899 1;11900 -\
    1;35668 -1;35860 -1;36068 -2;36578 -2;36617 -1;36756 -1;40569 -2;42891 -2;42981 -2;43253 -2;42\
    988 -2;43257 -2;43294 -2;43481 -2;43378 -1;43525 -1;43564 -2;43599 -2;43610 -1;43634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11900 B13824.50;35668 B13824.76;35860 B13824.55;36068 B13824.17;36578 B13824.18;36068 B13824.9\
    8;36578 B13824.89;36617 B13824.19;36756 B13824.20;40569 B13824.42;42891 B13824.43;42981 B13824\
    .21;43253 B13824.22;42988 B13824.44;43257 B13824.45;43294 B13824.23;43481 B13824.24;40569 B138\
    24.99;42891 B13824.90;42988 B13824.25;43257 B13824.26;42981 B13824.63;43253 B13824.58;43294 B1\
    3824.95;43481 B13824.91;43378 B13824.46;43525 B13824.59;43564 B13824.67;43599 B13824.30;43564 \
    B13824.97;43599 B13824.92;43610 B13824.68;43634 B13824.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11904 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2550267) 67108864, degreeTerms% "11904 1;11907 \
    -1;21068 -1;21497 -1;21502 -1;21550 -1;36094 -3;36629 -3;36637 -3;36759 -3;43018 -3;43314 -3;4\
    3322 -3;43489 -3;43571 -1;43613 -1;43617 -1;43635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11907 B13824.100;21068 B13824.101;21497 B13824.102;21502 B13824.103;21550 B13824.104;36094 B13\
    824.105;36629 B13824.106;36637 B13824.107;36759 B13824.108;36094 B13824.109;36629 B13824.110;3\
    6637 B13824.111;36759 B13824.112;43018 B13824.113;43314 B13824.114;43322 B13824.115;43489 B138\
    24.116;36094 B13824.117;36629 B13824.118;36637 B13824.119;36759 B13824.120;43018 B13824.121;43\
    314 B13824.122;43322 B13824.123;43489 B13824.124;43018 B13824.125;43314 B13824.126;43322 B1382\
    4.127;43489 B13824.128;43571 B13824.129;43613 B13824.130;43617 B13824.131;43635 B13824.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2550267) 67108864, degreeTerms% "11904 1;11907 \
    -1;21068 -1;21497 -1;21502 -1;21550 -1;36094 -3;36629 -3;36637 -3;36759 -3;43018 -3;43314 -3;4\
    3322 -3;43489 -3;43571 -1;43613 -1;43617 -1;43635 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11904 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-631059) 16777216, degreeTerms% "11904 1;11906 -\
    1;21084 -1;21502 -2;21550 -1;36125 -3;36637 -6;36759 -3;43050 -3;43322 -6;43489 -3;43591 -1;43\
    617 -2;43635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11906 B13824.133;21084 B13824.134;21502 B13824.103;21502 B13824.135;21550 B13824.104;36125 B13\
    824.136;36637 B13824.107;36637 B13824.137;36759 B13824.108;36125 B13824.138;36637 B13824.111;3\
    6637 B13824.139;36759 B13824.112;43050 B13824.140;43322 B13824.115;43322 B13824.141;43489 B138\
    24.116;36125 B13824.142;36637 B13824.119;36637 B13824.143;36759 B13824.120;43050 B13824.144;43\
    322 B13824.123;43322 B13824.145;43489 B13824.124;43050 B13824.146;43322 B13824.127;43322 B1382\
    4.147;43489 B13824.128;43591 B13824.148;43617 B13824.131;43617 B13824.149;43635 B13824.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11904 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-152221) 8388608, degreeTerms% "11904 1;11905 -\
    1;35863 -1;36094 -2;36629 -1;36125 -1;36637 -2;36759 -1;42895 -2;43018 -4;43314 -2;43050 -2;43\
    322 -4;43489 -2;43526 -1;43571 -2;43613 -1;43591 -1;43617 -2;43635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11905 B13824.150;35863 B13824.151;36094 B13824.105;36094 B13824.152;36629 B13824.106;36125 B13\
    824.136;36637 B13824.107;36637 B13824.137;36759 B13824.108;42895 B13824.153;43018 B13824.113;4\
    3018 B13824.154;43314 B13824.114;43050 B13824.140;43322 B13824.115;43322 B13824.141;43489 B138\
    24.116;42895 B13824.155;43018 B13824.121;43018 B13824.156;43314 B13824.122;43050 B13824.144;43\
    322 B13824.123;43322 B13824.145;43489 B13824.124;43526 B13824.157;43571 B13824.129;43571 B1382\
    4.158;43613 B13824.130;43591 B13824.148;43617 B13824.131;43617 B13824.149;43635 B13824.132"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-152221) 8388608, degreeTerms% "11904 1;11905 -\
    1;35863 -1;36094 -2;36629 -1;36125 -1;36637 -2;36759 -1;42895 -2;43018 -4;43314 -2;43050 -2;43\
    322 -4;43489 -2;43526 -1;43571 -2;43613 -1;43591 -1;43617 -2;43635 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-152221) 8388608, degreeTerms% "11904 1;11905 -\
    1;35863 -1;36094 -2;36629 -1;36125 -1;36637 -2;36759 -1;42895 -2;43018 -4;43314 -2;43050 -2;43\
    322 -4;43489 -2;43526 -1;43571 -2;43613 -1;43591 -1;43617 -2;43635 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11908 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-160509) 33554432, degreeTerms% "11908 1;11911 \
    -1;21069 -1;21498 -2;21551 -1;36095 -3;36630 -6;36760 -3;43019 -3;43315 -6;43490 -3;43572 -1;4\
    3614 -2;43636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11911 B13824.133;21069 B13824.101;21498 B13824.102;21498 B13824.103;21551 B13824.104;36095 B13\
    824.105;36630 B13824.106;36630 B13824.107;36760 B13824.108;36095 B13824.109;36630 B13824.110;3\
    6630 B13824.111;36760 B13824.112;43019 B13824.113;43315 B13824.114;43315 B13824.115;43490 B138\
    24.116;36095 B13824.117;36630 B13824.118;36630 B13824.119;36760 B13824.120;43019 B13824.121;43\
    315 B13824.122;43315 B13824.123;43490 B13824.124;43019 B13824.125;43315 B13824.126;43315 B1382\
    4.127;43490 B13824.128;43572 B13824.129;43614 B13824.130;43614 B13824.131;43636 B13824.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11908 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-958687) 67108864, degreeTerms% "11908 1;11910 \
    -1;21072 -1;21498 -1;21505 -1;21551 -1;36099 -3;36630 -3;36641 -3;36760 -3;43023 -3;43315 -3;4\
    3326 -3;43490 -3;43575 -1;43614 -1;43620 -1;43636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11910 B13824.159;21072 B13824.160;21498 B13824.102;21505 B13824.135;21551 B13824.104;36099 B13\
    824.152;36630 B13824.106;36641 B13824.137;36760 B13824.108;36099 B13824.161;36630 B13824.110;3\
    6641 B13824.139;36760 B13824.112;43023 B13824.154;43315 B13824.114;43326 B13824.141;43490 B138\
    24.116;36099 B13824.162;36630 B13824.118;36641 B13824.143;36760 B13824.120;43023 B13824.156;43\
    315 B13824.122;43326 B13824.145;43490 B13824.124;43023 B13824.163;43315 B13824.126;43326 B1382\
    4.147;43490 B13824.128;43575 B13824.158;43614 B13824.130;43620 B13824.149;43636 B13824.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-958687) 67108864, degreeTerms% "11908 1;11910 \
    -1;21072 -1;21498 -1;21505 -1;21551 -1;36099 -3;36630 -3;36641 -3;36760 -3;43023 -3;43315 -3;4\
    3326 -3;43490 -3;43575 -1;43614 -1;43620 -1;43636 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13904


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11908 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-572833) 67108864, degreeTerms% "11908 1;11909 -\
    1;35864 -1;36095 -1;36099 -2;36630 -2;36641 -1;36760 -1;42896 -2;43019 -2;43023 -4;43315 -4;43\
    326 -2;43490 -2;43527 -1;43572 -1;43575 -2;43614 -2;43620 -1;43636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11909 B13824.150;35864 B13824.151;36095 B13824.105;36099 B13824.152;36630 B13824.106;36099 B13\
    824.136;36630 B13824.107;36641 B13824.137;36760 B13824.108;42896 B13824.153;43019 B13824.113;4\
    3023 B13824.154;43315 B13824.114;43023 B13824.140;43315 B13824.115;43326 B13824.141;43490 B138\
    24.116;42896 B13824.155;43019 B13824.121;43023 B13824.156;43315 B13824.122;43023 B13824.144;43\
    315 B13824.123;43326 B13824.145;43490 B13824.124;43527 B13824.157;43572 B13824.129;43575 B1382\
    4.158;43614 B13824.130;43575 B13824.148;43614 B13824.131;43620 B13824.149;43636 B13824.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-572833) 67108864, degreeTerms% "11908 1;11909 -\
    1;35864 -1;36095 -1;36099 -2;36630 -2;36641 -1;36760 -1;42896 -2;43019 -2;43023 -4;43315 -4;43\
    326 -2;43490 -2;43527 -1;43572 -1;43575 -2;43614 -2;43620 -1;43636 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-572833) 67108864, degreeTerms% "11908 1;11909 -\
    1;35864 -1;36095 -1;36099 -2;36630 -2;36641 -1;36760 -1;42896 -2;43019 -2;43023 -4;43315 -4;43\
    326 -2;43490 -2;43527 -1;43572 -1;43575 -2;43614 -2;43620 -1;43636 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-343825) 67108864, degreeTerms% "11912 1;11917 -\
    1;21070 -1;21499 -1;21503 -1;21552 -1;36096 -1;36631 -1;36638 -1;36761 -1;36098 -2;36633 -2;36\
    640 -2;36762 -2;43021 -2;43317 -2;43324 -2;43492 -2;43022 -1;43318 -1;43325 -1;43493 -1;43574 \
    -1;43615 -1;43619 -1;43637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11917 B13824.133;21070 B13824.101;21499 B13824.102;21503 B13824.103;21552 B13824.104;36096 B13\
    824.105;36631 B13824.106;36638 B13824.107;36761 B13824.108;36098 B13824.109;36633 B13824.110;3\
    6640 B13824.111;36762 B13824.112;43021 B13824.113;43317 B13824.114;43324 B13824.115;43492 B138\
    24.116;36098 B13824.117;36633 B13824.118;36640 B13824.119;36762 B13824.120;43021 B13824.121;43\
    317 B13824.122;43324 B13824.123;43492 B13824.124;43022 B13824.125;43318 B13824.126;43325 B1382\
    4.127;43493 B13824.128;43574 B13824.129;43615 B13824.130;43619 B13824.131;43637 B13824.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-441451) 33554432, degreeTerms% "11912 1;11916 -\
    1;21073 -1;21499 -1;21508 -1;21552 -1;36100 -1;36631 -1;36645 -1;36761 -1;36101 -2;36633 -2;36\
    646 -2;36762 -2;43024 -2;43317 -2;43330 -2;43492 -2;43025 -1;43318 -1;43331 -1;43493 -1;43576 \
    -1;43615 -1;43623 -1;43637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11916 B13824.133;21073 B13824.160;21499 B13824.102;21508 B13824.135;21552 B13824.104;36100 B13\
    824.152;36631 B13824.106;36645 B13824.137;36761 B13824.108;36101 B13824.161;36633 B13824.110;3\
    6646 B13824.139;36762 B13824.112;43024 B13824.154;43317 B13824.114;43330 B13824.141;43492 B138\
    24.116;36101 B13824.162;36633 B13824.118;36646 B13824.143;36762 B13824.120;43024 B13824.156;43\
    317 B13824.122;43330 B13824.145;43492 B13824.124;43025 B13824.163;43318 B13824.126;43331 B1382\
    4.147;43493 B13824.128;43576 B13824.158;43615 B13824.130;43623 B13824.149;43637 B13824.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1176177) 67108864, degreeTerms% "11912 1;11915 \
    -1;21085 -1;21503 -1;21508 -1;21552 -1;36126 -1;36638 -1;36645 -1;36761 -1;36127 -2;36640 -2;3\
    6646 -2;36762 -2;43051 -2;43324 -2;43330 -2;43492 -2;43052 -1;43325 -1;43331 -1;43493 -1;4359\
    2 -1;43619 -1;43623 -1;43637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11915 B13824.133;21085 B13824.134;21503 B13824.103;21508 B13824.135;21552 B13824.104;36126 B13\
    824.136;36638 B13824.107;36645 B13824.137;36761 B13824.108;36127 B13824.138;36640 B13824.111;3\
    6646 B13824.139;36762 B13824.112;43051 B13824.140;43324 B13824.115;43330 B13824.141;43492 B138\
    24.116;36127 B13824.142;36640 B13824.119;36646 B13824.143;36762 B13824.120;43051 B13824.144;43\
    324 B13824.123;43330 B13824.145;43492 B13824.124;43052 B13824.146;43325 B13824.127;43331 B1382\
    4.147;43493 B13824.128;43592 B13824.148;43619 B13824.131;43623 B13824.149;43637 B13824.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-21537) 67108864, degreeTerms% "11912 1;1191\
    4 -1;35865 -1;36096 -1;36100 -1;36631 -1;36126 -1;36638 -1;36645 -1;36761 -1;42897 -2;4302\
    1 -2;43024 -2;43317 -2;43051 -2;43324 -2;43330 -2;43492 -2;43528 -1;43574 -1;43576 -1;4361\
    5 -1;43592 -1;43619 -1;43623 -1;43637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11914 B13824.133;35865 B13824.151;36096 B13824.105;36100 B13824.152;36631 B13824.106;36126 B13\
    824.136;36638 B13824.107;36645 B13824.137;36761 B13824.108;42897 B13824.153;43021 B13824.113;4\
    3024 B13824.154;43317 B13824.114;43051 B13824.140;43324 B13824.115;43330 B13824.141;43492 B138\
    24.116;42897 B13824.155;43021 B13824.121;43024 B13824.156;43317 B13824.122;43051 B13824.144;43\
    324 B13824.123;43330 B13824.145;43492 B13824.124;43528 B13824.157;43574 B13824.129;43576 B1382\
    4.158;43615 B13824.130;43592 B13824.148;43619 B13824.131;43623 B13824.149;43637 B13824.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-262961) 33554432, degreeTerms% "11912 1;11913 -\
    1;35866 -1;36098 -1;36101 -1;36633 -1;36127 -1;36640 -1;36646 -1;36762 -1;42897 -1;43021 -1;43\
    024 -1;43317 -1;43051 -1;43324 -1;43330 -1;43492 -1;42898 -1;43022 -1;43025 -1;43318 -1;43052 \
    -1;43325 -1;43331 -1;43493 -1;43528 -1;43574 -1;43576 -1;43615 -1;43592 -1;43619 -1;43623 -1;4\
    3637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11913 B13824.164;35866 B13824.165;36098 B13824.109;36101 B13824.161;36633 B13824.110;36127 B13\
    824.138;36640 B13824.111;36646 B13824.139;36762 B13824.112;42897 B13824.153;43021 B13824.113;4\
    3024 B13824.154;43317 B13824.114;43051 B13824.140;43324 B13824.115;43330 B13824.141;43492 B138\
    24.116;42898 B13824.166;43022 B13824.125;43025 B13824.163;43318 B13824.126;43052 B13824.146;43\
    325 B13824.127;43331 B13824.147;43493 B13824.128;43528 B13824.157;43574 B13824.129;43576 B1382\
    4.158;43615 B13824.130;43592 B13824.148;43619 B13824.131;43623 B13824.149;43637 B13824.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-262961) 33554432, degreeTerms% "11912 1;11913 -\
    1;35866 -1;36098 -1;36101 -1;36633 -1;36127 -1;36640 -1;36646 -1;36762 -1;42897 -1;43021 -1;43\
    024 -1;43317 -1;43051 -1;43324 -1;43330 -1;43492 -1;42898 -1;43022 -1;43025 -1;43318 -1;43052 \
    -1;43325 -1;43331 -1;43493 -1;43528 -1;43574 -1;43576 -1;43615 -1;43592 -1;43619 -1;43623 -1;4\
    3637 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11918 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-304169) 33554432, degreeTerms% "11918 1;11922 -\
    1;21074 -1;21501 -1;21506 -1;21553 -1;36102 -1;36634 -1;36642 -1;36763 -1;36103 -2;36635 -2;36\
    644 -2;36764 -2;43026 -2;43319 -2;43328 -2;43495 -2;43027 -1;43320 -1;43329 -1;43496 -1;43577 \
    -1;43616 -1;43622 -1;43639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11922 B13824.100;21074 B13824.101;21501 B13824.102;21506 B13824.103;21553 B13824.104;36102 B13\
    824.105;36634 B13824.106;36642 B13824.107;36763 B13824.108;36103 B13824.109;36635 B13824.110;3\
    6644 B13824.111;36764 B13824.112;43026 B13824.113;43319 B13824.114;43328 B13824.115;43495 B138\
    24.116;36103 B13824.117;36635 B13824.118;36644 B13824.119;36764 B13824.120;43026 B13824.121;43\
    319 B13824.122;43328 B13824.123;43495 B13824.124;43027 B13824.125;43320 B13824.126;43329 B1382\
    4.127;43496 B13824.128;43577 B13824.129;43616 B13824.130;43622 B13824.131;43639 B13824.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-304169) 33554432, degreeTerms% "11918 1;11922 \
    -1;21074 -1;21501 -1;21506 -1;21553 -1;36102 -1;36634 -1;36642 -1;36763 -1;36103 -2;36635 -2;3\
    6644 -2;36764 -2;43026 -2;43319 -2;43328 -2;43495 -2;43027 -1;43320 -1;43329 -1;43496 -1;4357\
    7 -1;43616 -1;43622 -1;43639 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11918 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-873921) 67108864, degreeTerms% "11918 1;11921 \
    -1;21078 -1;21506 -2;21553 -1;36108 -1;36642 -2;36763 -1;36120 -2;36644 -4;36764 -2;43039 -2;4\
    3328 -4;43495 -2;43046 -1;43329 -2;43496 -1;43586 -1;43622 -2;43639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11921 B13824.133;21078 B13824.134;21506 B13824.103;21506 B13824.135;21553 B13824.104;36108 B13\
    824.136;36642 B13824.107;36642 B13824.137;36763 B13824.108;36120 B13824.138;36644 B13824.111;3\
    6644 B13824.139;36764 B13824.112;43039 B13824.140;43328 B13824.115;43328 B13824.141;43495 B138\
    24.116;36120 B13824.142;36644 B13824.119;36644 B13824.143;36764 B13824.120;43039 B13824.144;43\
    328 B13824.123;43328 B13824.145;43495 B13824.124;43046 B13824.146;43329 B13824.127;43329 B1382\
    4.147;43496 B13824.128;43586 B13824.148;43622 B13824.131;43622 B13824.149;43639 B13824.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11918 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-411763) 67108864, degreeTerms% "11918 1;11920 \
    -1;35867 -1;36102 -2;36634 -1;36108 -1;36642 -2;36763 -1;42899 -2;43026 -4;43319 -2;43039 -2;4\
    3328 -4;43495 -2;43529 -1;43577 -2;43616 -1;43586 -1;43622 -2;43639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11920 B13824.133;35867 B13824.151;36102 B13824.105;36102 B13824.152;36634 B13824.106;36108 B13\
    824.136;36642 B13824.107;36642 B13824.137;36763 B13824.108;42899 B13824.153;43026 B13824.113;4\
    3026 B13824.154;43319 B13824.114;43039 B13824.140;43328 B13824.115;43328 B13824.141;43495 B138\
    24.116;42899 B13824.155;43026 B13824.121;43026 B13824.156;43319 B13824.122;43039 B13824.144;43\
    328 B13824.123;43328 B13824.145;43495 B13824.124;43529 B13824.157;43577 B13824.129;43577 B1382\
    4.158;43616 B13824.130;43586 B13824.148;43622 B13824.131;43622 B13824.149;43639 B13824.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11918 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1324581) 67108864, degreeTerms% "11918 1;1\
    1919 -1;35868 -1;36103 -2;36635 -1;36120 -1;36644 -2;36764 -1;42899 -1;43026 -2;43319 -1;4\
    3039 -1;43328 -2;43495 -1;42900 -1;43027 -2;43320 -1;43046 -1;43329 -2;43496 -1;43529 -1;4\
    3577 -2;43616 -1;43586 -1;43622 -2;43639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11919 B13824.164;35868 B13824.165;36103 B13824.109;36103 B13824.161;36635 B13824.110;36120 B13\
    824.138;36644 B13824.111;36644 B13824.139;36764 B13824.112;42899 B13824.153;43026 B13824.113;4\
    3026 B13824.154;43319 B13824.114;43039 B13824.140;43328 B13824.115;43328 B13824.141;43495 B138\
    24.116;42900 B13824.166;43027 B13824.125;43027 B13824.163;43320 B13824.126;43046 B13824.146;43\
    329 B13824.127;43329 B13824.147;43496 B13824.128;43529 B13824.157;43577 B13824.129;43577 B1382\
    4.158;43616 B13824.130;43586 B13824.148;43622 B13824.131;43622 B13824.149;43639 B13824.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1324581) 67108864, degreeTerms% "11918 1;1\
    1919 -1;35868 -1;36103 -2;36635 -1;36120 -1;36644 -2;36764 -1;42899 -1;43026 -2;43319 -1;4\
    3039 -1;43328 -2;43495 -1;42900 -1;43027 -2;43320 -1;43046 -1;43329 -2;43496 -1;43529 -1;4\
    3577 -2;43616 -1;43586 -1;43622 -2;43639 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11923 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1530961) 33554432, degreeTerms% "11923 1;1\
    1927 -1;21075 -1;21509 -2;21554 -1;36105 -1;36648 -2;36766 -1;36118 -2;36664 -4;36773 -2;4\
    3036 -2;43342 -4;43505 -2;43045 -1;43353 -2;43513 -1;43584 -1;43625 -2;43640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11927 B13824.133;21075 B13824.101;21509 B13824.102;21509 B13824.103;21554 B13824.104;36105 B13\
    824.105;36648 B13824.106;36648 B13824.107;36766 B13824.108;36118 B13824.109;36664 B13824.110;3\
    6664 B13824.111;36773 B13824.112;43036 B13824.113;43342 B13824.114;43342 B13824.115;43505 B138\
    24.116;36118 B13824.117;36664 B13824.118;36664 B13824.119;36773 B13824.120;43036 B13824.121;43\
    342 B13824.122;43342 B13824.123;43505 B13824.124;43045 B13824.125;43353 B13824.126;43353 B1382\
    4.127;43513 B13824.128;43584 B13824.129;43625 B13824.130;43625 B13824.131;43640 B13824.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13920


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11923 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1969811) 67108864, degreeTerms% "11923 1;11926 \
    -1;21086 -1;21509 -1;21520 -1;21554 -1;36129 -1;36648 -1;36672 -1;36766 -1;36134 -2;36664 -2;3\
    6675 -2;36773 -2;43054 -2;43342 -2;43358 -2;43505 -2;43062 -1;43353 -1;43363 -1;43513 -1;4359\
    4 -1;43625 -1;43631 -1;43640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11926 B13824.159;21086 B13824.160;21509 B13824.102;21520 B13824.135;21554 B13824.104;36129 B13\
    824.152;36648 B13824.106;36672 B13824.137;36766 B13824.108;36134 B13824.161;36664 B13824.110;3\
    6675 B13824.139;36773 B13824.112;43054 B13824.154;43342 B13824.114;43358 B13824.141;43505 B138\
    24.116;36134 B13824.162;36664 B13824.118;36675 B13824.143;36773 B13824.120;43054 B13824.156;43\
    342 B13824.122;43358 B13824.145;43505 B13824.124;43062 B13824.163;43353 B13824.126;43363 B1382\
    4.147;43513 B13824.128;43594 B13824.158;43625 B13824.130;43631 B13824.149;43640 B13824.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1969811) 67108864, degreeTerms% "11923 1;11926 \
    -1;21086 -1;21509 -1;21520 -1;21554 -1;36129 -1;36648 -1;36672 -1;36766 -1;36134 -2;36664 -2;3\
    6675 -2;36773 -2;43054 -2;43342 -2;43358 -2;43505 -2;43062 -1;43353 -1;43363 -1;43513 -1;4359\
    4 -1;43625 -1;43631 -1;43640 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11923 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1610319) 33554432, degreeTerms% "11923 1;11925 \
    -1;35870 -1;36105 -1;36129 -2;36648 -2;36672 -1;36766 -1;42902 -2;43036 -2;43054 -4;43342 -4;4\
    3358 -2;43505 -2;43531 -1;43584 -1;43594 -2;43625 -2;43631 -1;43640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11925 B13824.133;35870 B13824.151;36105 B13824.105;36129 B13824.152;36648 B13824.106;36129 B13\
    824.136;36648 B13824.107;36672 B13824.137;36766 B13824.108;42902 B13824.153;43036 B13824.113;4\
    3054 B13824.154;43342 B13824.114;43054 B13824.140;43342 B13824.115;43358 B13824.141;43505 B138\
    24.116;42902 B13824.155;43036 B13824.121;43054 B13824.156;43342 B13824.122;43054 B13824.144;43\
    342 B13824.123;43358 B13824.145;43505 B13824.124;43531 B13824.157;43584 B13824.129;43594 B1382\
    4.158;43625 B13824.130;43594 B13824.148;43625 B13824.131;43631 B13824.149;43640 B13824.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11923 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-367685) 16777216, degreeTerms% "11923 1;11924 -\
    1;35875 -1;36118 -1;36134 -2;36664 -2;36675 -1;36773 -1;42902 -1;43036 -1;43054 -2;43342 -2;43\
    358 -1;43505 -1;42910 -1;43045 -1;43062 -2;43353 -2;43363 -1;43513 -1;43531 -1;43584 -1;43594 \
    -2;43625 -2;43631 -1;43640 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11924 B13824.164;35875 B13824.165;36118 B13824.109;36134 B13824.161;36664 B13824.110;36134 B13\
    824.138;36664 B13824.111;36675 B13824.139;36773 B13824.112;42902 B13824.153;43036 B13824.113;4\
    3054 B13824.154;43342 B13824.114;43054 B13824.140;43342 B13824.115;43358 B13824.141;43505 B138\
    24.116;42910 B13824.166;43045 B13824.125;43062 B13824.163;43353 B13824.126;43062 B13824.146;43\
    353 B13824.127;43363 B13824.147;43513 B13824.128;43531 B13824.157;43584 B13824.129;43594 B1382\
    4.158;43625 B13824.130;43594 B13824.148;43625 B13824.131;43631 B13824.149;43640 B13824.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-367685) 16777216, degreeTerms% "11923 1;11924 -\
    1;35875 -1;36118 -1;36134 -2;36664 -2;36675 -1;36773 -1;42902 -1;43036 -1;43054 -2;43342 -2;43\
    358 -1;43505 -1;42910 -1;43045 -1;43062 -2;43353 -2;43363 -1;43513 -1;43531 -1;43584 -1;43594 \
    -2;43625 -2;43631 -1;43640 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11928 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-210433) 8388608, degreeTerms% "11928 1;1193\
    2 -1;21076 -1;21510 -2;21555 -1;36107 -2;36650 -4;36768 -2;43037 -1;43343 -2;43506 -1;3611\
    9 -1;36665 -2;36774 -1;43038 -2;43344 -4;43507 -2;43585 -1;43626 -2;43641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11932 B13824.133;21076 B13824.101;21510 B13824.102;21510 B13824.103;21555 B13824.104;36107 B13\
    824.105;36650 B13824.106;36650 B13824.107;36768 B13824.108;36107 B13824.109;36650 B13824.110;3\
    6650 B13824.111;36768 B13824.112;43037 B13824.113;43343 B13824.114;43343 B13824.115;43506 B138\
    24.116;36119 B13824.117;36665 B13824.118;36665 B13824.119;36774 B13824.120;43038 B13824.121;43\
    344 B13824.122;43344 B13824.123;43507 B13824.124;43038 B13824.125;43344 B13824.126;43344 B1382\
    4.127;43507 B13824.128;43585 B13824.129;43626 B13824.130;43626 B13824.131;43641 B13824.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11928 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2163689) 67108864, degreeTerms% "11928 1;11931 \
    -1;21087 -1;21510 -1;21521 -1;21555 -1;36130 -2;36650 -2;36673 -2;36768 -2;43055 -1;43343 -1;4\
    3359 -1;43506 -1;36135 -1;36665 -1;36676 -1;36774 -1;43056 -2;43344 -2;43360 -2;43507 -2;4359\
    5 -1;43626 -1;43632 -1;43641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11931 B13824.159;21087 B13824.160;21510 B13824.102;21521 B13824.135;21555 B13824.104;36130 B13\
    824.152;36650 B13824.106;36673 B13824.137;36768 B13824.108;36130 B13824.161;36650 B13824.110;3\
    6673 B13824.139;36768 B13824.112;43055 B13824.154;43343 B13824.114;43359 B13824.141;43506 B138\
    24.116;36135 B13824.162;36665 B13824.118;36676 B13824.143;36774 B13824.120;43056 B13824.156;43\
    344 B13824.122;43360 B13824.145;43507 B13824.124;43056 B13824.163;43344 B13824.126;43360 B1382\
    4.147;43507 B13824.128;43595 B13824.158;43626 B13824.130;43632 B13824.149;43641 B13824.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2163689) 67108864, degreeTerms% "11928 1;11931 \
    -1;21087 -1;21510 -1;21521 -1;21555 -1;36130 -2;36650 -2;36673 -2;36768 -2;43055 -1;43343 -1;4\
    3359 -1;43506 -1;36135 -1;36665 -1;36676 -1;36774 -1;43056 -2;43344 -2;43360 -2;43507 -2;4359\
    5 -1;43626 -1;43632 -1;43641 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11928 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-297117) 33554432, degreeTerms% "11928 1;11930 -\
    1;35871 -1;36107 -1;36130 -2;36650 -2;36673 -1;36768 -1;42903 -1;43037 -1;43055 -2;43343 -2;43\
    359 -1;43506 -1;42904 -1;43038 -1;43056 -2;43344 -2;43360 -1;43507 -1;43532 -1;43585 -1;43595 \
    -2;43626 -2;43632 -1;43641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11930 B13824.167;35871 B13824.151;36107 B13824.105;36130 B13824.152;36650 B13824.106;36130 B13\
    824.136;36650 B13824.107;36673 B13824.137;36768 B13824.108;42903 B13824.153;43037 B13824.113;4\
    3055 B13824.154;43343 B13824.114;43055 B13824.140;43343 B13824.115;43359 B13824.141;43506 B138\
    24.116;42904 B13824.155;43038 B13824.121;43056 B13824.156;43344 B13824.122;43056 B13824.144;43\
    344 B13824.123;43360 B13824.145;43507 B13824.124;43532 B13824.157;43585 B13824.129;43595 B1382\
    4.158;43626 B13824.130;43595 B13824.148;43626 B13824.131;43632 B13824.149;43641 B13824.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-297117) 33554432, degreeTerms% "11928 1;11930 -\
    1;35871 -1;36107 -1;36130 -2;36650 -2;36673 -1;36768 -1;42903 -1;43037 -1;43055 -2;43343 -2;43\
    359 -1;43506 -1;42904 -1;43038 -1;43056 -2;43344 -2;43360 -1;43507 -1;43532 -1;43585 -1;43595 \
    -2;43626 -2;43632 -1;43641 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11928 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3278507) 67108864, degreeTerms% "11928 1;1\
    1929 -1;35876 -1;36119 -1;36135 -2;36665 -2;36676 -1;36774 -1;42904 -2;43038 -2;43056 -4;4\
    3344 -4;43360 -2;43507 -2;43532 -1;43585 -1;43595 -2;43626 -2;43632 -1;43641 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11929 B13824.133;35876 B13824.168;36119 B13824.117;36135 B13824.162;36665 B13824.118;36135 B13\
    824.142;36665 B13824.119;36676 B13824.143;36774 B13824.120;42904 B13824.155;43038 B13824.121;4\
    3056 B13824.156;43344 B13824.122;43056 B13824.144;43344 B13824.123;43360 B13824.145;43507 B138\
    24.124;42904 B13824.166;43038 B13824.125;43056 B13824.163;43344 B13824.126;43056 B13824.146;43\
    344 B13824.127;43360 B13824.147;43507 B13824.128;43532 B13824.157;43585 B13824.129;43595 B1382\
    4.158;43626 B13824.130;43595 B13824.148;43626 B13824.131;43632 B13824.149;43641 B13824.132"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (66025) 16777216, degreeTerms% "11933 1;1193\
    7 -1;21079 -1;21512 -1;21515 -1;21556 -1;36109 -1;36651 -1;36654 -1;36769 -1;36122 -2;3666\
    6 -2;36669 -2;36775 -2;43040 -2;43345 -2;43348 -2;43508 -2;43048 -1;43354 -1;43356 -1;4351\
    4 -1;43587 -1;43627 -1;43629 -1;43642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11937 B13824.100;21079 B13824.101;21512 B13824.102;21515 B13824.103;21556 B13824.104;36109 B13\
    824.105;36651 B13824.106;36654 B13824.107;36769 B13824.108;36122 B13824.109;36666 B13824.110;3\
    6669 B13824.111;36775 B13824.112;43040 B13824.113;43345 B13824.114;43348 B13824.115;43508 B138\
    24.116;36122 B13824.117;36666 B13824.118;36669 B13824.119;36775 B13824.120;43040 B13824.121;43\
    345 B13824.122;43348 B13824.123;43508 B13824.124;43048 B13824.125;43354 B13824.126;43356 B1382\
    4.127;43514 B13824.128;43587 B13824.129;43627 B13824.130;43629 B13824.131;43642 B13824.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (66025) 16777216, degreeTerms% "11933 1;1193\
    7 -1;21079 -1;21512 -1;21515 -1;21556 -1;36109 -1;36651 -1;36654 -1;36769 -1;36122 -2;3666\
    6 -2;36669 -2;36775 -2;43040 -2;43345 -2;43348 -2;43508 -2;43048 -1;43354 -1;43356 -1;4351\
    4 -1;43587 -1;43627 -1;43629 -1;43642 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-458359) 16777216, degreeTerms% "11933 1;11936 \
    -1;21088 -1;21515 -2;21556 -1;36131 -1;36654 -2;36769 -1;36136 -2;36669 -4;36775 -2;43057 -2;4\
    3348 -4;43508 -2;43063 -1;43356 -2;43514 -1;43596 -1;43629 -2;43642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11936 B13824.133;21088 B13824.134;21515 B13824.103;21515 B13824.135;21556 B13824.104;36131 B13\
    824.136;36654 B13824.107;36654 B13824.137;36769 B13824.108;36136 B13824.138;36669 B13824.111;3\
    6669 B13824.139;36775 B13824.112;43057 B13824.140;43348 B13824.115;43348 B13824.141;43508 B138\
    24.116;36136 B13824.142;36669 B13824.119;36669 B13824.143;36775 B13824.120;43057 B13824.144;43\
    348 B13824.123;43348 B13824.145;43508 B13824.124;43063 B13824.146;43356 B13824.127;43356 B1382\
    4.147;43514 B13824.128;43596 B13824.148;43629 B13824.131;43629 B13824.149;43642 B13824.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (3097) 16777216, degreeTerms% "11933 1;11935 -1;\
    35872 -1;36109 -2;36651 -1;36131 -1;36654 -2;36769 -1;42905 -2;43040 -4;43345 -2;43057 -2;4334\
    8 -4;43508 -2;43533 -1;43587 -2;43627 -1;43596 -1;43629 -2;43642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11935 B13824.133;35872 B13824.151;36109 B13824.105;36109 B13824.152;36651 B13824.106;36131 B13\
    824.136;36654 B13824.107;36654 B13824.137;36769 B13824.108;42905 B13824.153;43040 B13824.113;4\
    3040 B13824.154;43345 B13824.114;43057 B13824.140;43348 B13824.115;43348 B13824.141;43508 B138\
    24.116;42905 B13824.155;43040 B13824.121;43040 B13824.156;43345 B13824.122;43057 B13824.144;43\
    348 B13824.123;43348 B13824.145;43508 B13824.124;43533 B13824.157;43587 B13824.129;43587 B1382\
    4.158;43627 B13824.130;43596 B13824.148;43629 B13824.131;43629 B13824.149;43642 B13824.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (227383) 67108864, degreeTerms% "11933 1;11934 -\
    1;35877 -1;36122 -2;36666 -1;36136 -1;36669 -2;36775 -1;42905 -1;43040 -2;43345 -1;43057 -1;43\
    348 -2;43508 -1;42911 -1;43048 -2;43354 -1;43063 -1;43356 -2;43514 -1;43533 -1;43587 -2;43627 \
    -1;43596 -1;43629 -2;43642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11934 B13824.164;35877 B13824.165;36122 B13824.109;36122 B13824.161;36666 B13824.110;36136 B13\
    824.138;36669 B13824.111;36669 B13824.139;36775 B13824.112;42905 B13824.153;43040 B13824.113;4\
    3040 B13824.154;43345 B13824.114;43057 B13824.140;43348 B13824.115;43348 B13824.141;43508 B138\
    24.116;42911 B13824.166;43048 B13824.125;43048 B13824.163;43354 B13824.126;43063 B13824.146;43\
    356 B13824.127;43356 B13824.147;43514 B13824.128;43533 B13824.157;43587 B13824.129;43587 B1382\
    4.158;43627 B13824.130;43596 B13824.148;43629 B13824.131;43629 B13824.149;43642 B13824.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13936


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (227383) 67108864, degreeTerms% "11933 1;1193\
    4 -1;35877 -1;36122 -2;36666 -1;36136 -1;36669 -2;36775 -1;42905 -1;43040 -2;43345 -1;4305\
    7 -1;43348 -2;43508 -1;42911 -1;43048 -2;43354 -1;43063 -1;43356 -2;43514 -1;43533 -1;4358\
    7 -2;43627 -1;43596 -1;43629 -2;43642 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11934 B13824.164;35877 B13824.165;36122 B13824.109;36122 B13824.161;36666 B13824.110;36136 B13\
    824.138;36669 B13824.111;36669 B13824.139;36775 B13824.112;42905 B13824.153;43040 B13824.113;4\
    3040 B13824.154;43345 B13824.114;43057 B13824.140;43348 B13824.115;43348 B13824.141;43508 B138\
    24.116;42911 B13824.166;43048 B13824.125;43048 B13824.163;43354 B13824.126;43063 B13824.146;43\
    356 B13824.127;43356 B13824.147;43514 B13824.128;43533 B13824.157;43587 B13824.129;43587 B1382\
    4.158;43627 B13824.130;43596 B13824.148;43629 B13824.131;43629 B13824.149;43642 B13824.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-516249) 33554432, degreeTerms% "11938 1;11942 -\
    1;21080 -1;21513 -1;21516 -1;21557 -1;36110 -1;36653 -2;36655 -1;36771 -2;36121 -1;36668 -1;43\
    041 -1;43346 -1;43349 -1;43509 -1;36123 -1;36667 -1;36670 -1;36776 -1;43042 -1;43347 -2;43350 \
    -1;43510 -2;43047 -1;43355 -1;43588 -1;43628 -1;43630 -1;43643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11942 B13824.169;21080 B13824.101;21513 B13824.102;21516 B13824.103;21557 B13824.104;36110 B13\
    824.105;36653 B13824.106;36655 B13824.107;36771 B13824.108;36121 B13824.109;36653 B13824.170;3\
    6668 B13824.111;36771 B13824.171;43041 B13824.113;43346 B13824.114;43349 B13824.115;43509 B138\
    24.116;36123 B13824.117;36667 B13824.118;36670 B13824.119;36776 B13824.120;43042 B13824.121;43\
    347 B13824.122;43350 B13824.123;43510 B13824.124;43047 B13824.125;43347 B13824.172;43355 B1382\
    4.127;43510 B13824.173;43588 B13824.129;43628 B13824.130;43630 B13824.131;43643 B13824.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-516249) 33554432, degreeTerms% "11938 1;11942 -\
    1;21080 -1;21513 -1;21516 -1;21557 -1;36121 -1;36653 -2;36668 -1;36771 -2;36110 -1;36655 -1;43\
    041 -1;43346 -1;43349 -1;43509 -1;36123 -1;36667 -1;36670 -1;36776 -1;43047 -1;43347 -2;43355 \
    -1;43510 -2;43042 -1;43350 -1;43588 -1;43628 -1;43630 -1;43643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11942 B13824.169;21080 B13824.101;21513 B13824.102;21516 B13824.103;21557 B13824.104;36110 B13\
    824.105;36653 B13824.106;36655 B13824.107;36771 B13824.108;36121 B13824.109;36653 B13824.170;3\
    6668 B13824.111;36771 B13824.171;43041 B13824.113;43346 B13824.114;43349 B13824.115;43509 B138\
    24.116;36123 B13824.117;36667 B13824.118;36670 B13824.119;36776 B13824.120;43042 B13824.121;43\
    347 B13824.122;43350 B13824.123;43510 B13824.124;43047 B13824.125;43347 B13824.172;43355 B1382\
    4.127;43510 B13824.173;43588 B13824.129;43628 B13824.130;43630 B13824.131;43643 B13824.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-968553) 67108864, degreeTerms% "11938 1;11941 -\
    1;21089 -1;21516 -2;21557 -1;36132 -2;36655 -2;36668 -2;36771 -2;43058 -1;43349 -2;43509 -1;36\
    137 -1;36670 -2;36776 -1;43059 -2;43350 -2;43355 -2;43510 -2;43597 -1;43630 -2;43643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11941 B13824.133;21089 B13824.134;21516 B13824.103;21516 B13824.174;21557 B13824.104;36132 B13\
    824.136;36655 B13824.107;36668 B13824.137;36771 B13824.108;36132 B13824.175;36668 B13824.111;3\
    6655 B13824.139;36771 B13824.171;43058 B13824.140;43349 B13824.115;43349 B13824.176;43509 B138\
    24.116;36137 B13824.142;36670 B13824.119;36670 B13824.177;36776 B13824.120;43059 B13824.144;43\
    350 B13824.123;43355 B13824.145;43510 B13824.124;43059 B13824.178;43355 B13824.127;43350 B1382\
    4.147;43510 B13824.173;43597 B13824.148;43630 B13824.131;43630 B13824.179;43643 B13824.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1272187) 67108864, degreeTerms% "11938 1;11940 \
    -1;35873 -1;36110 -1;36121 -1;36653 -1;36132 -1;36655 -1;36668 -1;36771 -1;42906 -1;43041 -2;4\
    3346 -1;43058 -1;43349 -2;43509 -1;42907 -1;43042 -1;43047 -1;43347 -1;43059 -1;43350 -1;4335\
    5 -1;43510 -1;43534 -1;43588 -2;43628 -1;43597 -1;43630 -2;43643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11940 B13824.169;35873 B13824.151;36110 B13824.105;36121 B13824.152;36653 B13824.106;36132 B13\
    824.136;36655 B13824.107;36668 B13824.137;36771 B13824.108;42906 B13824.153;43041 B13824.113;4\
    3041 B13824.180;43346 B13824.114;43058 B13824.140;43349 B13824.115;43349 B13824.176;43509 B138\
    24.116;42907 B13824.155;43042 B13824.121;43047 B13824.156;43347 B13824.122;43059 B13824.144;43\
    350 B13824.123;43355 B13824.145;43510 B13824.124;43534 B13824.157;43588 B13824.129;43588 B1382\
    4.181;43628 B13824.130;43597 B13824.148;43630 B13824.131;43630 B13824.179;43643 B13824.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1272187) 67108864, degreeTerms% "11938 1;11940 \
    -1;35873 -1;36121 -1;36110 -1;36653 -1;36132 -1;36668 -1;36655 -1;36771 -1;42906 -1;43041 -2;4\
    3346 -1;43058 -1;43349 -2;43509 -1;42907 -1;43047 -1;43042 -1;43347 -1;43059 -1;43355 -1;4335\
    0 -1;43510 -1;43534 -1;43588 -2;43628 -1;43597 -1;43630 -2;43643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11940 B13824.169;35873 B13824.151;36110 B13824.105;36121 B13824.152;36653 B13824.106;36132 B13\
    824.136;36655 B13824.107;36668 B13824.137;36771 B13824.108;42906 B13824.153;43041 B13824.113;4\
    3041 B13824.180;43346 B13824.114;43058 B13824.140;43349 B13824.115;43349 B13824.176;43509 B138\
    24.116;42907 B13824.155;43042 B13824.121;43047 B13824.156;43347 B13824.122;43059 B13824.144;43\
    350 B13824.123;43355 B13824.145;43510 B13824.124;43534 B13824.157;43588 B13824.129;43588 B1382\
    4.181;43628 B13824.130;43597 B13824.148;43630 B13824.131;43630 B13824.179;43643 B13824.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-555755) 33554432, degreeTerms% "11938 1;11939 -\
    1;35878 -1;36123 -2;36667 -1;36137 -1;36670 -2;36776 -1;42907 -2;43042 -2;43047 -2;43347 -2;43\
    059 -2;43350 -2;43355 -2;43510 -2;43534 -1;43588 -2;43628 -1;43597 -1;43630 -2;43643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11939 B13824.133;35878 B13824.168;36123 B13824.117;36123 B13824.182;36667 B13824.118;36137 B13\
    824.142;36670 B13824.119;36670 B13824.177;36776 B13824.120;42907 B13824.155;43042 B13824.121;4\
    3047 B13824.156;43347 B13824.122;43059 B13824.144;43350 B13824.123;43355 B13824.145;43510 B138\
    24.124;42907 B13824.183;43047 B13824.125;43042 B13824.163;43347 B13824.172;43059 B13824.178;43\
    355 B13824.127;43350 B13824.147;43510 B13824.173;43534 B13824.157;43588 B13824.129;43588 B1382\
    4.181;43628 B13824.130;43597 B13824.148;43630 B13824.131;43630 B13824.179;43643 B13824.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02362 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3238773) 67108864, degreeTerms% "02362 1;02363 \
    -1;11947 -1;12448 -1;13106 -3;13289 -3;13934 -3;14210 -3;14375 -1;14467 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02363 B13824.184;11947 B13824.185;12448 B13824.186;13106 B13824.187;13289 B13824.188;13106 B13\
    824.189;13289 B13824.190;13934 B13824.191;14210 B13824.192;13106 B13824.193;13289 B13824.194;1\
    3934 B13824.195;14210 B13824.196;13934 B13824.197;14210 B13824.198;14375 B13824.199;14467 B138\
    24.200"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02362 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (37523) 67108864, degreeTerms% "02362 1;02369 -1;\
    04671 -1;12448 -1;06942 -3;13289 -3;09440 -3;14210 -3;12263 -1;14467 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02369 B13824.184;04671 B13824.201;06942 B13824.202;06942 B13824.203;09440 B13824.204;06942 B13\
    824.205;09440 B13824.206;09440 B13824.207;12263 B13824.208;12448 B13824.186;13289 B13824.188;1\
    3289 B13824.190;14210 B13824.192;13289 B13824.194;14210 B13824.196;14210 B13824.198;14467 B138\
    24.200"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02362 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-405971) 33554432, degreeTerms% "02362 1;02365 -\
    1;05949 -1;13106 -1;06942 -1;13289 -1;09003 -2;13934 -2;09440 -2;14210 -2;12182 -1;14375 -1;12\
    263 -1;14467 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02365 B13824.209;05949 B13824.210;06942 B13824.202;09003 B13824.211;09440 B13824.204;09003 B13\
    824.212;09440 B13824.206;12182 B13824.213;12263 B13824.208;13106 B13824.187;13289 B13824.188;1\
    3934 B13824.191;14210 B13824.192;13934 B13824.195;14210 B13824.196;14375 B13824.199;14467 B138\
    24.200"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-405971) 33554432, degreeTerms% "02362 1;02365 \
    -1;05949 -1;13106 -1;06942 -1;13289 -1;09003 -2;13934 -2;09440 -2;14210 -2;12182 -1;14375 -1;1\
    2263 -1;14467 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-405971) 33554432, degreeTerms% "02362 1;02365 \
    -1;05949 -1;13106 -1;06942 -1;13289 -1;09003 -2;13934 -2;09440 -2;14210 -2;12182 -1;14375 -1;1\
    2263 -1;14467 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3449813) 67108864, degreeTerms% "11943 1;1\
    1947 -1;21558 -1;23217 -1;23241 -3;30891 -3;30975 -3;37873 -3;38010 -1;43658 -1;43736 -1;4\
    3818 -1;43840 -3;43897 -3;43948 -3;44009 -3;44071 -1;44135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11947 B13824.214;21558 B13824.215;23217 B13824.216;23241 B13824.217;30891 B13824.218;23241 B13\
    824.219;30891 B13824.220;30975 B13824.221;37873 B13824.222;23241 B13824.223;30891 B13824.224;3\
    0975 B13824.225;37873 B13824.226;30975 B13824.227;37873 B13824.228;38010 B13824.229;43658 B138\
    24.230;43736 B13824.231;43818 B13824.232;43840 B13824.233;43897 B13824.234;43840 B13824.235;43\
    897 B13824.236;43948 B13824.237;44009 B13824.238;43840 B13824.239;43897 B13824.240;43948 B1382\
    4.241;44009 B13824.242;43948 B13824.243;44009 B13824.244;44071 B13824.245;44135 B13824.246"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-19185) 33554432, degreeTerms% "11943 1;11946 -\
    1;21667 -1;23217 -1;25094 -3;30891 -3;34758 -3;37873 -3;43644 -1;43658 -1;23580 -1;43818 -1;32\
    444 -3;43897 -3;38637 -3;44009 -3;44098 -1;44135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11946 B13824.214;21667 B13824.247;23217 B13824.216;25094 B13824.248;30891 B13824.218;25094 B13\
    824.249;30891 B13824.220;34758 B13824.250;37873 B13824.222;25094 B13824.251;30891 B13824.224;3\
    4758 B13824.252;37873 B13824.226;34758 B13824.253;37873 B13824.228;43644 B13824.254;43658 B138\
    24.230;23580 B13824.255;43818 B13824.232;32444 B13824.256;43897 B13824.234;32444 B13824.257;43\
    897 B13824.236;38637 B13824.258;44009 B13824.238;32444 B13824.259;43897 B13824.240;38637 B1382\
    4.260;44009 B13824.242;38637 B13824.261;44009 B13824.244;44098 B13824.262;44135 B13824.246"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-70831) 67108864, degreeTerms% "11943 1;11945 -\
    1;21978 -1;23241 -1;25094 -1;30891 -1;28129 -2;30975 -2;34758 -2;37873 -2;37852 -1;38010 -1;43\
    644 -1;43658 -1;31646 -1;43840 -1;32444 -1;43897 -1;38371 -2;43948 -2;38637 -2;44009 -2;44042 \
    -1;44071 -1;44098 -1;44135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11945 B13824.263;21978 B13824.264;23241 B13824.217;25094 B13824.248;30891 B13824.218;28129 B13\
    824.265;30975 B13824.221;34758 B13824.250;37873 B13824.222;28129 B13824.266;30975 B13824.225;3\
    4758 B13824.252;37873 B13824.226;37852 B13824.267;38010 B13824.229;43644 B13824.254;43658 B138\
    24.230;31646 B13824.268;43840 B13824.233;32444 B13824.256;43897 B13824.234;38371 B13824.269;43\
    948 B13824.237;38637 B13824.258;44009 B13824.238;38371 B13824.270;43948 B13824.241;38637 B1382\
    4.260;44009 B13824.242;44042 B13824.271;44071 B13824.245;44098 B13824.262;44135 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-70831) 67108864, degreeTerms% "11943 1;11945 -\
    1;21978 -1;23241 -1;25094 -1;30891 -1;28129 -2;30975 -2;34758 -2;37873 -2;37852 -1;38010 -1;43\
    644 -1;43658 -1;31646 -1;43840 -1;32444 -1;43897 -1;38371 -2;43948 -2;38637 -2;44009 -2;44042 \
    -1;44071 -1;44098 -1;44135 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13936
end
end

/- ENReplay.Batches.Degree.B0218 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13952


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-70831) 67108864, degreeTerms% "11943 1;1194\
    5 -1;21978 -1;23241 -1;25094 -1;30891 -1;28129 -2;30975 -2;34758 -2;37873 -2;37852 -1;3801\
    0 -1;43644 -1;43658 -1;31646 -1;43840 -1;32444 -1;43897 -1;38371 -2;43948 -2;38637 -2;4400\
    9 -2;44042 -1;44071 -1;44098 -1;44135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11945 B13824.263;21978 B13824.264;23241 B13824.217;25094 B13824.248;30891 B13824.218;28129 B13\
    824.265;30975 B13824.221;34758 B13824.250;37873 B13824.222;28129 B13824.266;30975 B13824.225;3\
    4758 B13824.252;37873 B13824.226;37852 B13824.267;38010 B13824.229;43644 B13824.254;43658 B138\
    24.230;31646 B13824.268;43840 B13824.233;32444 B13824.256;43897 B13824.234;38371 B13824.269;43\
    948 B13824.237;38637 B13824.258;44009 B13824.238;38371 B13824.270;43948 B13824.241;38637 B1382\
    4.260;44009 B13824.242;44042 B13824.271;44071 B13824.245;44098 B13824.262;44135 B13824.246"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (556455) 33554432, degreeTerms% "11943 1;1194\
    4 -1;23213 -1;43736 -1;23580 -1;43818 -1;31646 -3;43840 -3;32444 -3;43897 -3;38371 -3;4394\
    8 -3;38637 -3;44009 -3;44042 -1;44071 -1;44098 -1;44135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11944 B13824.214;23213 B13824.272;43736 B13824.231;23580 B13824.255;43818 B13824.232;31646 B13\
    824.268;43840 B13824.233;32444 B13824.256;43897 B13824.234;31646 B13824.273;43840 B13824.235;3\
    2444 B13824.257;43897 B13824.236;38371 B13824.269;43948 B13824.237;38637 B13824.258;44009 B138\
    24.238;31646 B13824.274;43840 B13824.239;32444 B13824.259;43897 B13824.240;38371 B13824.270;43\
    948 B13824.241;38637 B13824.260;44009 B13824.242;38371 B13824.275;43948 B13824.243;38637 B1382\
    4.261;44009 B13824.244;44042 B13824.271;44071 B13824.245;44098 B13824.262;44135 B13824.246"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (778665) 67108864, degreeTerms% "11948 1;1195\
    2 -1;21559 -1;23219 -1;23243 -3;30893 -3;30977 -3;37875 -3;38012 -1;43660 -1;43731 -1;4381\
    9 -1;43841 -3;43898 -3;43949 -3;44010 -3;44072 -1;44136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11952 B13824.214;21559 B13824.215;23219 B13824.216;23243 B13824.217;30893 B13824.218;23243 B13\
    824.219;30893 B13824.220;30977 B13824.221;37875 B13824.222;23243 B13824.223;30893 B13824.224;3\
    0977 B13824.225;37875 B13824.226;30977 B13824.227;37875 B13824.228;38012 B13824.229;43660 B138\
    24.230;43731 B13824.231;43819 B13824.232;43841 B13824.233;43898 B13824.234;43841 B13824.235;43\
    898 B13824.236;43949 B13824.237;44010 B13824.238;43841 B13824.239;43898 B13824.240;43949 B1382\
    4.241;44010 B13824.242;43949 B13824.243;44010 B13824.244;44072 B13824.245;44136 B13824.246"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-584533) 33554432, degreeTerms% "11948 1;11951 -\
    1;21670 -1;23219 -1;25099 -3;30893 -3;34762 -3;37875 -3;43645 -1;43660 -1;23582 -1;43819 -1;32\
    446 -3;43898 -3;38639 -3;44010 -3;44100 -1;44136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11951 B13824.214;21670 B13824.247;23219 B13824.216;25099 B13824.248;30893 B13824.218;25099 B13\
    824.249;30893 B13824.220;34762 B13824.250;37875 B13824.222;25099 B13824.251;30893 B13824.224;3\
    4762 B13824.252;37875 B13824.226;34762 B13824.253;37875 B13824.228;43645 B13824.254;43660 B138\
    24.230;23582 B13824.255;43819 B13824.232;32446 B13824.256;43898 B13824.234;32446 B13824.257;43\
    898 B13824.236;38639 B13824.258;44010 B13824.238;32446 B13824.259;43898 B13824.240;38639 B1382\
    4.260;44010 B13824.242;38639 B13824.261;44010 B13824.244;44100 B13824.262;44136 B13824.246"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (99991) 33554432, degreeTerms% "11948 1;1195\
    0 -1;21979 -1;23243 -1;25099 -1;30893 -1;28130 -2;30977 -2;34762 -2;37875 -2;37853 -1;3801\
    2 -1;43645 -1;43660 -1;31633 -1;43841 -1;32446 -1;43898 -1;38373 -2;43949 -2;38639 -2;4401\
    0 -2;44044 -1;44072 -1;44100 -1;44136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11950 B13824.263;21979 B13824.264;23243 B13824.217;25099 B13824.248;30893 B13824.218;28130 B13\
    824.265;30977 B13824.221;34762 B13824.250;37875 B13824.222;28130 B13824.266;30977 B13824.225;3\
    4762 B13824.252;37875 B13824.226;37853 B13824.267;38012 B13824.229;43645 B13824.254;43660 B138\
    24.230;31633 B13824.276;43841 B13824.233;32446 B13824.256;43898 B13824.234;38373 B13824.269;43\
    949 B13824.237;38639 B13824.258;44010 B13824.238;38373 B13824.270;43949 B13824.241;38639 B1382\
    4.260;44010 B13824.242;44044 B13824.271;44072 B13824.245;44100 B13824.262;44136 B13824.246"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (99991) 33554432, degreeTerms% "11948 1;1195\
    0 -1;21979 -1;23243 -1;25099 -1;30893 -1;28130 -2;30977 -2;34762 -2;37875 -2;37853 -1;3801\
    2 -1;43645 -1;43660 -1;31633 -1;43841 -1;32446 -1;43898 -1;38373 -2;43949 -2;38639 -2;4401\
    0 -2;44044 -1;44072 -1;44100 -1;44136 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (99991) 33554432, degreeTerms% "11948 1;1195\
    0 -1;21979 -1;23243 -1;25099 -1;30893 -1;28130 -2;30977 -2;34762 -2;37875 -2;37853 -1;3801\
    2 -1;43645 -1;43660 -1;31633 -1;43841 -1;32446 -1;43898 -1;38373 -2;43949 -2;38639 -2;4401\
    0 -2;44044 -1;44072 -1;44100 -1;44136 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (290607) 8388608, degreeTerms% "11948 1;11949 -1;\
    23202 -1;43731 -1;23582 -1;43819 -1;31633 -3;43841 -3;32446 -3;43898 -3;38373 -3;43949 -3;3863\
    9 -3;44010 -3;44044 -1;44072 -1;44100 -1;44136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11949 B13824.214;23202 B13824.272;43731 B13824.231;23582 B13824.255;43819 B13824.232;31633 B13\
    824.276;43841 B13824.233;32446 B13824.256;43898 B13824.234;31633 B13824.277;43841 B13824.235;3\
    2446 B13824.257;43898 B13824.236;38373 B13824.269;43949 B13824.237;38639 B13824.258;44010 B138\
    24.238;31633 B13824.278;43841 B13824.239;32446 B13824.259;43898 B13824.240;38373 B13824.270;43\
    949 B13824.241;38639 B13824.260;44010 B13824.242;38373 B13824.275;43949 B13824.243;38639 B1382\
    4.261;44010 B13824.244;44044 B13824.271;44072 B13824.245;44100 B13824.262;44136 B13824.246"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-286881) 16777216, degreeTerms% "02309 1;02310 -\
    1;11958 -1;12454 -1;13042 -1;13203 -1;13069 -2;13247 -2;13847 -2;14123 -2;13902 -1;14178 -1;14\
    340 -1;14432 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02310 B13824.184;11958 B13824.185;12454 B13824.186;13042 B13824.187;13203 B13824.188;13069 B13\
    824.189;13247 B13824.190;13847 B13824.191;14123 B13824.192;13069 B13824.193;13247 B13824.194;1\
    3847 B13824.195;14123 B13824.196;13902 B13824.197;14178 B13824.198;14340 B13824.199;14432 B138\
    24.200"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-352637) 67108864, degreeTerms% "02309 1;02320 -\
    1;04654 -1;12454 -1;06831 -1;13203 -1;06876 -2;13247 -2;09377 -2;14123 -2;09414 -1;14178 -1;12\
    246 -1;14432 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02320 B13824.184;04654 B13824.201;06831 B13824.202;06876 B13824.203;09377 B13824.204;06876 B13\
    824.205;09377 B13824.206;09414 B13824.207;12246 B13824.208;12454 B13824.186;13203 B13824.188;1\
    3247 B13824.190;14123 B13824.192;13247 B13824.194;14123 B13824.196;14178 B13824.198;14432 B138\
    24.200"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-570045) 33554432, degreeTerms% "02309 1;02316 \
    -1;05896 -1;13042 -1;06831 -1;13203 -1;08929 -2;13847 -2;09377 -2;14123 -2;12150 -1;14340 -1;1\
    2246 -1;14432 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02316 B13824.184;05896 B13824.210;06831 B13824.202;08929 B13824.211;09377 B13824.204;08929 B13\
    824.212;09377 B13824.206;12150 B13824.213;12246 B13824.208;13042 B13824.187;13203 B13824.188;1\
    3847 B13824.191;14123 B13824.192;13847 B13824.195;14123 B13824.196;14340 B13824.199;14432 B138\
    24.200"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-921197) 67108864, degreeTerms% "02309 1;02312 \
    -1;05919 -1;13069 -1;06876 -1;13247 -1;08929 -1;13847 -1;09377 -1;14123 -1;08977 -1;13902 -1;0\
    9414 -1;14178 -1;12150 -1;14340 -1;12246 -1;14432 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02312 B13824.279;05919 B13824.280;06876 B13824.203;08929 B13824.211;09377 B13824.204;08977 B13\
    824.281;09414 B13824.207;12150 B13824.213;12246 B13824.208;13069 B13824.189;13247 B13824.190;1\
    3847 B13824.191;14123 B13824.192;13902 B13824.197;14178 B13824.198;14340 B13824.199;14432 B138\
    24.200"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-921197) 67108864, degreeTerms% "02309 1;02312 \
    -1;05919 -1;13069 -1;06876 -1;13247 -1;08929 -1;13847 -1;09377 -1;14123 -1;08977 -1;13902 -1;0\
    9414 -1;14178 -1;12150 -1;14340 -1;12246 -1;14432 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (419369) 16777216, degreeTerms% "11953 1;11958 -\
    1;21560 -1;23220 -1;23244 -1;30894 -1;23247 -2;30895 -2;30979 -2;37876 -2;30982 -1;37878 -1;38\
    014 -1;43662 -1;43738 -1;43822 -1;43844 -1;43899 -1;43846 -2;43900 -2;43950 -2;44011 -2;43951 \
    -1;44012 -1;44073 -1;44137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11958 B13824.214;21560 B13824.215;23220 B13824.216;23244 B13824.217;30894 B13824.218;23247 B13\
    824.219;30895 B13824.220;30979 B13824.221;37876 B13824.222;23247 B13824.223;30895 B13824.224;3\
    0979 B13824.225;37876 B13824.226;30982 B13824.227;37878 B13824.228;38014 B13824.229;43662 B138\
    24.230;43738 B13824.231;43822 B13824.232;43844 B13824.233;43899 B13824.234;43846 B13824.235;43\
    900 B13824.236;43950 B13824.237;44011 B13824.238;43846 B13824.239;43900 B13824.240;43950 B1382\
    4.241;44011 B13824.242;43951 B13824.243;44012 B13824.244;44073 B13824.245;44137 B13824.246"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-938313) 33554432, degreeTerms% "11953 1;11957 \
    -1;21668 -1;23220 -1;25087 -1;30894 -1;25095 -2;30895 -2;34752 -2;37876 -2;34759 -1;37878 -1;4\
    3646 -1;43662 -1;23576 -1;43822 -1;32421 -1;43899 -1;32430 -2;43900 -2;38614 -2;44011 -2;3863\
    1 -1;44012 -1;44091 -1;44137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11957 B13824.214;21668 B13824.247;23220 B13824.216;25087 B13824.248;30894 B13824.218;25095 B13\
    824.249;30895 B13824.220;34752 B13824.250;37876 B13824.222;25095 B13824.251;30895 B13824.224;3\
    4752 B13824.252;37876 B13824.226;34759 B13824.253;37878 B13824.228;43646 B13824.254;43662 B138\
    24.230;23576 B13824.255;43822 B13824.232;32421 B13824.256;43899 B13824.234;32430 B13824.257;43\
    900 B13824.236;38614 B13824.258;44011 B13824.238;32430 B13824.259;43900 B13824.240;38614 B1382\
    4.260;44011 B13824.242;38631 B13824.261;44012 B13824.244;44091 B13824.262;44137 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-218917) 67108864, degreeTerms% "11953 1;11956 \
    -1;21961 -1;23244 -1;25087 -1;30894 -1;28114 -2;30979 -2;34752 -2;37876 -2;37855 -1;38014 -1;4\
    3646 -1;43662 -1;31637 -1;43844 -1;32421 -1;43899 -1;38356 -2;43950 -2;38614 -2;44011 -2;4403\
    5 -1;44073 -1;44091 -1;44137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11956 B13824.214;21961 B13824.264;23244 B13824.217;25087 B13824.248;30894 B13824.218;28114 B13\
    824.265;30979 B13824.221;34752 B13824.250;37876 B13824.222;28114 B13824.266;30979 B13824.225;3\
    4752 B13824.252;37876 B13824.226;37855 B13824.267;38014 B13824.229;43646 B13824.254;43662 B138\
    24.230;31637 B13824.268;43844 B13824.233;32421 B13824.256;43899 B13824.234;38356 B13824.269;43\
    950 B13824.237;38614 B13824.258;44011 B13824.238;38356 B13824.270;43950 B13824.241;38614 B1382\
    4.260;44011 B13824.242;44035 B13824.271;44073 B13824.245;44091 B13824.262;44137 B13824.246"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13968


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (82943) 8388608, degreeTerms% "11953 1;11955 \
    -1;21980 -1;23247 -1;25095 -1;30895 -1;28114 -1;30979 -1;34752 -1;37876 -1;28131 -1;30982 \
    -1;34759 -1;37878 -1;37855 -1;38014 -1;43646 -1;43662 -1;31641 -1;43846 -1;32430 -1;43900 \
    -1;38356 -1;43950 -1;38614 -1;44011 -1;38365 -1;43951 -1;38631 -1;44012 -1;44035 -1;44073 \
    -1;44091 -1;44137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11955 B13824.282;21980 B13824.283;23247 B13824.219;25095 B13824.249;30895 B13824.220;28114 B13\
    824.265;30979 B13824.221;34752 B13824.250;37876 B13824.222;28131 B13824.284;30982 B13824.227;3\
    4759 B13824.253;37878 B13824.228;37855 B13824.267;38014 B13824.229;43646 B13824.254;43662 B138\
    24.230;31641 B13824.273;43846 B13824.235;32430 B13824.257;43900 B13824.236;38356 B13824.269;43\
    950 B13824.237;38614 B13824.258;44011 B13824.238;38365 B13824.275;43951 B13824.243;38631 B1382\
    4.261;44012 B13824.244;44035 B13824.271;44073 B13824.245;44091 B13824.262;44137 B13824.246"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (82943) 8388608, degreeTerms% "11953 1;11955 \
    -1;21980 -1;23247 -1;25095 -1;30895 -1;28114 -1;30979 -1;34752 -1;37876 -1;28131 -1;30982 \
    -1;34759 -1;37878 -1;37855 -1;38014 -1;43646 -1;43662 -1;31641 -1;43846 -1;32430 -1;43900 \
    -1;38356 -1;43950 -1;38614 -1;44011 -1;38365 -1;43951 -1;38631 -1;44012 -1;44035 -1;44073 \
    -1;44091 -1;44137 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4007027) 67108864, degreeTerms% "11953 1;11954 \
    -1;23210 -1;43738 -1;23576 -1;43822 -1;31637 -1;43844 -1;32421 -1;43899 -1;31641 -2;43846 -2;3\
    2430 -2;43900 -2;38356 -2;43950 -2;38614 -2;44011 -2;38365 -1;43951 -1;38631 -1;44012 -1;4403\
    5 -1;44073 -1;44091 -1;44137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11954 B13824.214;23210 B13824.272;43738 B13824.231;23576 B13824.255;43822 B13824.232;31637 B13\
    824.268;43844 B13824.233;32421 B13824.256;43899 B13824.234;31641 B13824.273;43846 B13824.235;3\
    2430 B13824.257;43900 B13824.236;38356 B13824.269;43950 B13824.237;38614 B13824.258;44011 B138\
    24.238;31641 B13824.274;43846 B13824.239;32430 B13824.259;43900 B13824.240;38356 B13824.270;43\
    950 B13824.241;38614 B13824.260;44011 B13824.242;38365 B13824.275;43951 B13824.243;38631 B1382\
    4.261;44012 B13824.244;44035 B13824.271;44073 B13824.245;44091 B13824.262;44137 B13824.246"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1787959) 33554432, degreeTerms% "02373 1;02374 \
    -1;11964 -1;12469 -1;13080 -2;13307 -2;13953 -1;14229 -1;13122 -1;13314 -1;13959 -2;14235 -2;1\
    4384 -1;14476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02374 B13824.184;11964 B13824.185;12469 B13824.186;13080 B13824.285;13307 B13824.188;13080 B13\
    824.286;13307 B13824.190;13953 B13824.191;14229 B13824.192;13122 B13824.193;13314 B13824.194;1\
    3959 B13824.195;14235 B13824.196;13959 B13824.197;14235 B13824.198;14384 B13824.199;14476 B138\
    24.200"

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
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1366395) 67108864, degreeTerms% "02373 1;02384 \
    -1;04680 -1;12469 -1;06948 -2;13307 -2;09445 -1;14229 -1;06961 -1;13314 -1;09450 -2;14235 -2;1\
    2267 -1;14476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02384 B13824.184;04680 B13824.201;06948 B13824.202;06948 B13824.203;09445 B13824.204;06961 B13\
    824.205;09450 B13824.206;09450 B13824.207;12267 B13824.208;12469 B13824.186;13307 B13824.188;1\
    3307 B13824.190;14229 B13824.192;13314 B13824.194;14235 B13824.196;14235 B13824.198;14476 B138\
    24.200"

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
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-28855) 8388608, degreeTerms% "02373 1;02379 -1;\
    05936 -1;13080 -1;06948 -1;13307 -1;09009 -1;13953 -1;09445 -1;14229 -1;09015 -1;13959 -1;0945\
    0 -1;14235 -1;12187 -1;14384 -1;12267 -1;14476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02379 B13824.287;05936 B13824.288;06948 B13824.202;09009 B13824.211;09445 B13824.204;09015 B13\
    824.212;09450 B13824.206;12187 B13824.213;12267 B13824.208;13080 B13824.285;13307 B13824.188;1\
    3953 B13824.191;14229 B13824.192;13959 B13824.195;14235 B13824.196;14384 B13824.199;14476 B138\
    24.200"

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
noncomputable def row6 : WeightedRow := ⟨mkRat (-28855) 8388608, degreeTerms% "02373 1;02379 -1;\
    05936 -1;13080 -1;06948 -1;13307 -1;09009 -1;13953 -1;09445 -1;14229 -1;09015 -1;13959 -1;0945\
    0 -1;14235 -1;12187 -1;14384 -1;12267 -1;14476 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1212135) 67108864, degreeTerms% "02373 1;02376 \
    -1;05959 -1;13122 -1;06961 -1;13314 -1;09015 -2;13959 -2;09450 -2;14235 -2;12187 -1;14384 -1;1\
    2267 -1;14476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02376 B13824.184;05959 B13824.289;06961 B13824.205;09015 B13824.212;09450 B13824.206;09015 B13\
    824.281;09450 B13824.207;12187 B13824.213;12267 B13824.208;13122 B13824.193;13314 B13824.194;1\
    3959 B13824.195;14235 B13824.196;13959 B13824.197;14235 B13824.198;14384 B13824.199;14476 B138\
    24.200"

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
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (197041) 16777216, degreeTerms% "11959 1;1196\
    4 -1;21561 -1;23222 -1;23245 -2;30897 -2;30978 -1;37879 -1;23248 -1;30899 -1;30980 -2;3788\
    1 -2;38013 -1;43664 -1;43739 -1;43823 -1;43845 -2;43901 -2;43952 -1;44013 -1;43847 -1;4390\
    2 -1;43953 -2;44014 -2;44074 -1;44138 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11964 B13824.214;21561 B13824.215;23222 B13824.216;23245 B13824.217;30897 B13824.218;23245 B13\
    824.219;30897 B13824.220;30978 B13824.221;37879 B13824.222;23248 B13824.223;30899 B13824.224;3\
    0980 B13824.225;37881 B13824.226;30980 B13824.227;37881 B13824.228;38013 B13824.229;43664 B138\
    24.230;43739 B13824.231;43823 B13824.232;43845 B13824.233;43901 B13824.234;43845 B13824.235;43\
    901 B13824.236;43952 B13824.237;44013 B13824.238;43847 B13824.239;43902 B13824.240;43953 B1382\
    4.241;44014 B13824.242;43953 B13824.243;44014 B13824.244;44074 B13824.245;44138 B13824.246"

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
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-101719) 8388608, degreeTerms% "11959 1;1196\
    3 -1;21671 -1;23222 -1;25097 -2;30897 -2;34760 -1;37879 -1;25100 -1;30899 -1;34761 -2;3788\
    1 -2;43647 -1;43664 -1;23584 -1;43823 -1;32447 -2;43901 -2;38640 -1;44013 -1;32449 -1;4390\
    2 -1;38642 -2;44014 -2;44101 -1;44138 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11963 B13824.214;21671 B13824.247;23222 B13824.216;25097 B13824.248;30897 B13824.218;25097 B13\
    824.249;30897 B13824.220;34760 B13824.250;37879 B13824.222;25100 B13824.251;30899 B13824.224;3\
    4761 B13824.252;37881 B13824.226;34761 B13824.253;37881 B13824.228;43647 B13824.254;43664 B138\
    24.230;23584 B13824.255;43823 B13824.232;32447 B13824.256;43901 B13824.234;32447 B13824.257;43\
    901 B13824.236;38640 B13824.258;44013 B13824.238;32449 B13824.259;43902 B13824.240;38642 B1382\
    4.260;44014 B13824.242;38642 B13824.261;44014 B13824.244;44101 B13824.262;44138 B13824.246"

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
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (3449) 2097152, degreeTerms% "11959 1;11962 \
    -1;21968 -1;23245 -1;25097 -1;30897 -1;28105 -1;30978 -1;34760 -1;37879 -1;28121 -1;30980 \
    -1;34761 -1;37881 -1;37854 -1;38013 -1;43647 -1;43664 -1;31644 -1;43845 -1;32447 -1;43901 \
    -1;38374 -1;43952 -1;38640 -1;44013 -1;38376 -1;43953 -1;38642 -1;44014 -1;44045 -1;44074 \
    -1;44101 -1;44138 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11962 B13824.290;21968 B13824.264;23245 B13824.217;25097 B13824.248;30897 B13824.218;28105 B13\
    824.265;30978 B13824.221;34760 B13824.250;37879 B13824.222;28121 B13824.266;30980 B13824.225;3\
    4761 B13824.252;37881 B13824.226;37854 B13824.267;38013 B13824.229;43647 B13824.254;43664 B138\
    24.230;31644 B13824.276;43845 B13824.233;32447 B13824.256;43901 B13824.234;38374 B13824.269;43\
    952 B13824.237;38640 B13824.258;44013 B13824.238;38376 B13824.270;43953 B13824.241;38642 B1382\
    4.260;44014 B13824.242;44045 B13824.271;44074 B13824.245;44101 B13824.262;44138 B13824.246"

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
noncomputable def row11 : WeightedRow := ⟨mkRat (3449) 2097152, degreeTerms% "11959 1;11962 \
    -1;21968 -1;23245 -1;25097 -1;30897 -1;28105 -1;30978 -1;34760 -1;37879 -1;28121 -1;30980 \
    -1;34761 -1;37881 -1;37854 -1;38013 -1;43647 -1;43664 -1;31644 -1;43845 -1;32447 -1;43901 \
    -1;38374 -1;43952 -1;38640 -1;44013 -1;38376 -1;43953 -1;38642 -1;44014 -1;44045 -1;44074 \
    -1;44101 -1;44138 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-122555) 16777216, degreeTerms% "11959 1;11961 \
    -1;21981 -1;23248 -1;25100 -1;30899 -1;28121 -2;30980 -2;34761 -2;37881 -2;37854 -1;38013 -1;4\
    3647 -1;43664 -1;31648 -1;43847 -1;32449 -1;43902 -1;38376 -2;43953 -2;38642 -2;44014 -2;4404\
    5 -1;44074 -1;44101 -1;44138 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11961 B13824.214;21981 B13824.291;23248 B13824.223;25100 B13824.251;30899 B13824.224;28121 B13\
    824.266;30980 B13824.225;34761 B13824.252;37881 B13824.226;28121 B13824.284;30980 B13824.227;3\
    4761 B13824.253;37881 B13824.228;37854 B13824.267;38013 B13824.229;43647 B13824.254;43664 B138\
    24.230;31648 B13824.274;43847 B13824.239;32449 B13824.259;43902 B13824.240;38376 B13824.270;43\
    953 B13824.241;38642 B13824.260;44014 B13824.242;38376 B13824.275;43953 B13824.243;38642 B1382\
    4.261;44014 B13824.244;44045 B13824.271;44074 B13824.245;44101 B13824.262;44138 B13824.246"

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
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (71945) 67108864, degreeTerms% "11959 1;1196\
    0 -1;23214 -1;43739 -1;23584 -1;43823 -1;31644 -2;43845 -2;32447 -2;43901 -2;38374 -1;4395\
    2 -1;38640 -1;44013 -1;31648 -1;43847 -1;32449 -1;43902 -1;38376 -2;43953 -2;38642 -2;4401\
    4 -2;44045 -1;44074 -1;44101 -1;44138 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11960 B13824.214;23214 B13824.272;43739 B13824.231;23584 B13824.255;43823 B13824.232;31644 B13\
    824.276;43845 B13824.233;32447 B13824.256;43901 B13824.234;31644 B13824.277;43845 B13824.235;3\
    2447 B13824.257;43901 B13824.236;38374 B13824.269;43952 B13824.237;38640 B13824.258;44013 B138\
    24.238;31648 B13824.274;43847 B13824.239;32449 B13824.259;43902 B13824.240;38376 B13824.270;43\
    953 B13824.241;38642 B13824.260;44014 B13824.242;38376 B13824.275;43953 B13824.243;38642 B1382\
    4.261;44014 B13824.244;44045 B13824.271;44074 B13824.245;44101 B13824.262;44138 B13824.246"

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
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3092697) 67108864, degreeTerms% "11965 1;1\
    1969 -1;21562 -1;23228 -1;23256 -3;30908 -3;30990 -3;37890 -3;38016 -1;43665 -1;43730 -1;4\
    3824 -1;43848 -3;43903 -3;43954 -3;44015 -3;44075 -1;44139 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11969 B13824.214;21562 B13824.215;23228 B13824.216;23256 B13824.217;30908 B13824.218;23256 B13\
    824.219;30908 B13824.220;30990 B13824.221;37890 B13824.222;23256 B13824.223;30908 B13824.224;3\
    0990 B13824.225;37890 B13824.226;30990 B13824.227;37890 B13824.228;38016 B13824.229;43665 B138\
    24.230;43730 B13824.231;43824 B13824.232;43848 B13824.233;43903 B13824.234;43848 B13824.235;43\
    903 B13824.236;43954 B13824.237;44015 B13824.238;43848 B13824.239;43903 B13824.240;43954 B1382\
    4.241;44015 B13824.242;43954 B13824.243;44015 B13824.244;44075 B13824.245;44139 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-422017) 8388608, degreeTerms% "11965 1;11968 -\
    1;21681 -1;23228 -1;25122 -3;30908 -3;34777 -3;37890 -3;43648 -1;43665 -1;23585 -1;43824 -1;32\
    455 -3;43903 -3;38648 -3;44015 -3;44102 -1;44139 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11968 B13824.214;21681 B13824.247;23228 B13824.216;25122 B13824.248;30908 B13824.218;25122 B13\
    824.249;30908 B13824.220;34777 B13824.250;37890 B13824.222;25122 B13824.251;30908 B13824.224;3\
    4777 B13824.252;37890 B13824.226;34777 B13824.253;37890 B13824.228;43648 B13824.254;43665 B138\
    24.230;23585 B13824.255;43824 B13824.232;32455 B13824.256;43903 B13824.234;32455 B13824.257;43\
    903 B13824.236;38648 B13824.258;44015 B13824.238;32455 B13824.259;43903 B13824.240;38648 B1382\
    4.260;44015 B13824.242;38648 B13824.261;44015 B13824.244;44102 B13824.292;44139 B13824.246"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13984


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (460685) 67108864, degreeTerms% "11965 1;1196\
    7 -1;21982 -1;23256 -1;25122 -1;30908 -1;28132 -2;30990 -2;34777 -2;37890 -2;37857 -1;3801\
    6 -1;43648 -1;43665 -1;31627 -1;43848 -1;32455 -1;43903 -1;38382 -2;43954 -2;38648 -2;4401\
    5 -2;44046 -1;44075 -1;44102 -1;44139 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11967 B13824.263;21982 B13824.264;23256 B13824.217;25122 B13824.248;30908 B13824.218;28132 B13\
    824.265;30990 B13824.221;34777 B13824.250;37890 B13824.222;28132 B13824.266;30990 B13824.225;3\
    4777 B13824.252;37890 B13824.226;37857 B13824.267;38016 B13824.229;43648 B13824.254;43665 B138\
    24.230;31627 B13824.276;43848 B13824.233;32455 B13824.256;43903 B13824.234;38382 B13824.269;43\
    954 B13824.237;38648 B13824.258;44015 B13824.238;38382 B13824.270;43954 B13824.241;38648 B1382\
    4.260;44015 B13824.242;44046 B13824.293;44075 B13824.245;44102 B13824.292;44139 B13824.246"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (460685) 67108864, degreeTerms% "11965 1;1196\
    7 -1;21982 -1;23256 -1;25122 -1;30908 -1;28132 -2;30990 -2;34777 -2;37890 -2;37857 -1;3801\
    6 -1;43648 -1;43665 -1;31627 -1;43848 -1;32455 -1;43903 -1;38382 -2;43954 -2;38648 -2;4401\
    5 -2;44046 -1;44075 -1;44102 -1;44139 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (460685) 67108864, degreeTerms% "11965 1;1196\
    7 -1;21982 -1;23256 -1;25122 -1;30908 -1;28132 -2;30990 -2;34777 -2;37890 -2;37857 -1;3801\
    6 -1;43648 -1;43665 -1;31627 -1;43848 -1;32455 -1;43903 -1;38382 -2;43954 -2;38648 -2;4401\
    5 -2;44046 -1;44075 -1;44102 -1;44139 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1004237) 67108864, degreeTerms% "11965 1;11966 \
    -1;23199 -1;43730 -1;23585 -1;43824 -1;31627 -3;43848 -3;32455 -3;43903 -3;38382 -3;43954 -3;3\
    8648 -3;44015 -3;44046 -1;44075 -1;44102 -1;44139 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11966 B13824.214;23199 B13824.272;43730 B13824.231;23585 B13824.255;43824 B13824.232;31627 B13\
    824.276;43848 B13824.233;32455 B13824.256;43903 B13824.234;31627 B13824.277;43848 B13824.235;3\
    2455 B13824.257;43903 B13824.236;38382 B13824.269;43954 B13824.237;38648 B13824.258;44015 B138\
    24.238;31627 B13824.278;43848 B13824.239;32455 B13824.259;43903 B13824.240;38382 B13824.270;43\
    954 B13824.241;38648 B13824.260;44015 B13824.242;38382 B13824.275;43954 B13824.243;38648 B1382\
    4.261;44015 B13824.244;44046 B13824.293;44075 B13824.245;44102 B13824.292;44139 B13824.246"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (212909) 33554432, degreeTerms% "11970 1;1197\
    5 -1;21564 -1;23229 -1;23257 -1;30909 -1;23260 -2;30910 -2;30992 -2;37891 -2;30995 -1;3789\
    3 -1;38018 -1;43667 -1;43734 -1;43826 -1;43850 -1;43904 -1;43852 -2;43905 -2;43955 -2;4401\
    6 -2;43956 -1;44017 -1;44076 -1;44140 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11975 B13824.214;21564 B13824.215;23229 B13824.216;23257 B13824.217;30909 B13824.218;23260 B13\
    824.219;30910 B13824.220;30992 B13824.221;37891 B13824.222;23260 B13824.223;30910 B13824.224;3\
    0992 B13824.225;37891 B13824.226;30995 B13824.227;37893 B13824.228;38018 B13824.229;43667 B138\
    24.230;43734 B13824.231;43826 B13824.232;43850 B13824.233;43904 B13824.234;43852 B13824.235;43\
    905 B13824.236;43955 B13824.237;44016 B13824.238;43852 B13824.239;43905 B13824.240;43955 B1382\
    4.241;44016 B13824.242;43956 B13824.243;44017 B13824.244;44076 B13824.245;44140 B13824.246"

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
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (6845) 2097152, degreeTerms% "11970 1;11974 -1;21\
    675 -1;23229 -1;25092 -1;30909 -1;25107 -2;30910 -2;34757 -2;37891 -2;34768 -1;37893 -1;43649 \
    -1;43667 -1;23577 -1;43826 -1;32423 -1;43904 -1;32432 -2;43905 -2;38616 -2;44016 -2;38633 -1;4\
    4017 -1;44093 -1;44140 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11974 B13824.214;21675 B13824.247;23229 B13824.216;25092 B13824.248;30909 B13824.218;25107 B13\
    824.249;30910 B13824.220;34757 B13824.250;37891 B13824.222;25107 B13824.251;30910 B13824.224;3\
    4757 B13824.252;37891 B13824.226;34768 B13824.253;37893 B13824.228;43649 B13824.254;43667 B138\
    24.230;23577 B13824.255;43826 B13824.232;32423 B13824.256;43904 B13824.234;32432 B13824.257;43\
    905 B13824.236;38616 B13824.258;44016 B13824.238;32432 B13824.259;43905 B13824.240;38616 B1382\
    4.260;44016 B13824.242;38633 B13824.261;44017 B13824.244;44093 B13824.262;44140 B13824.246"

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
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1731947) 67108864, degreeTerms% "11970 1;11973 \
    -1;21962 -1;23257 -1;25092 -1;30909 -1;28115 -2;30992 -2;34757 -2;37891 -2;37859 -1;38018 -1;4\
    3649 -1;43667 -1;31629 -1;43850 -1;32423 -1;43904 -1;38358 -2;43955 -2;38616 -2;44016 -2;4403\
    7 -1;44076 -1;44093 -1;44140 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11973 B13824.214;21962 B13824.264;23257 B13824.217;25092 B13824.248;30909 B13824.218;28115 B13\
    824.265;30992 B13824.221;34757 B13824.250;37891 B13824.222;28115 B13824.266;30992 B13824.225;3\
    4757 B13824.252;37891 B13824.226;37859 B13824.267;38018 B13824.229;43649 B13824.254;43667 B138\
    24.230;31629 B13824.276;43850 B13824.233;32423 B13824.256;43904 B13824.234;38358 B13824.269;43\
    955 B13824.237;38616 B13824.258;44016 B13824.238;38358 B13824.270;43955 B13824.241;38616 B1382\
    4.260;44016 B13824.242;44037 B13824.271;44076 B13824.245;44093 B13824.262;44140 B13824.246"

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
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (271933) 67108864, degreeTerms% "11970 1;1197\
    2 -1;21983 -1;23260 -1;25107 -1;30910 -1;28115 -1;30992 -1;34757 -1;37891 -1;28133 -1;3099\
    5 -1;34768 -1;37893 -1;37859 -1;38018 -1;43649 -1;43667 -1;31632 -1;43852 -1;32432 -1;4390\
    5 -1;38358 -1;43955 -1;38616 -1;44016 -1;38367 -1;43956 -1;38633 -1;44017 -1;44037 -1;4407\
    6 -1;44093 -1;44140 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11972 B13824.282;21983 B13824.283;23260 B13824.219;25107 B13824.249;30910 B13824.220;28115 B13\
    824.265;30992 B13824.221;34757 B13824.250;37891 B13824.222;28133 B13824.284;30995 B13824.227;3\
    4768 B13824.253;37893 B13824.228;37859 B13824.267;38018 B13824.229;43649 B13824.254;43667 B138\
    24.230;31632 B13824.277;43852 B13824.235;32432 B13824.257;43905 B13824.236;38358 B13824.269;43\
    955 B13824.237;38616 B13824.258;44016 B13824.238;38367 B13824.275;43956 B13824.243;38633 B1382\
    4.261;44017 B13824.244;44037 B13824.271;44076 B13824.245;44093 B13824.262;44140 B13824.246"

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
noncomputable def row8 : WeightedRow := ⟨mkRat (271933) 67108864, degreeTerms% "11970 1;1197\
    2 -1;21983 -1;23260 -1;25107 -1;30910 -1;28115 -1;30992 -1;34757 -1;37891 -1;28133 -1;3099\
    5 -1;34768 -1;37893 -1;37859 -1;38018 -1;43649 -1;43667 -1;31632 -1;43852 -1;32432 -1;4390\
    5 -1;38358 -1;43955 -1;38616 -1;44016 -1;38367 -1;43956 -1;38633 -1;44017 -1;44037 -1;4407\
    6 -1;44093 -1;44140 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3128179) 33554432, degreeTerms% "11970 1;11971 \
    -1;23201 -1;43734 -1;23577 -1;43826 -1;31629 -1;43850 -1;32423 -1;43904 -1;31632 -2;43852 -2;3\
    2432 -2;43905 -2;38358 -2;43955 -2;38616 -2;44016 -2;38367 -1;43956 -1;38633 -1;44017 -1;4403\
    7 -1;44076 -1;44093 -1;44140 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11971 B13824.214;23201 B13824.272;43734 B13824.231;23577 B13824.255;43826 B13824.232;31629 B13\
    824.276;43850 B13824.233;32423 B13824.256;43904 B13824.234;31632 B13824.277;43852 B13824.235;3\
    2432 B13824.257;43905 B13824.236;38358 B13824.269;43955 B13824.237;38616 B13824.258;44016 B138\
    24.238;31632 B13824.278;43852 B13824.239;32432 B13824.259;43905 B13824.240;38358 B13824.270;43\
    955 B13824.241;38616 B13824.260;44016 B13824.242;38367 B13824.275;43956 B13824.243;38633 B1382\
    4.261;44017 B13824.244;44037 B13824.271;44076 B13824.245;44093 B13824.262;44140 B13824.246"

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
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (2063629) 67108864, degreeTerms% "11976 1;11981 \
    -1;21565 -1;23231 -1;23258 -2;30912 -2;30991 -1;37894 -1;23261 -1;30914 -1;30993 -2;37896 -2;3\
    8017 -1;43668 -1;43735 -1;43827 -1;43851 -2;43906 -2;43957 -1;44018 -1;43853 -1;43907 -1;4395\
    8 -2;44019 -2;44077 -1;44141 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11981 B13824.214;21565 B13824.215;23231 B13824.216;23258 B13824.217;30912 B13824.218;23258 B13\
    824.219;30912 B13824.220;30991 B13824.221;37894 B13824.222;23261 B13824.223;30914 B13824.224;3\
    0993 B13824.225;37896 B13824.226;30993 B13824.227;37896 B13824.228;38017 B13824.229;43668 B138\
    24.230;43735 B13824.231;43827 B13824.232;43851 B13824.233;43906 B13824.234;43851 B13824.235;43\
    906 B13824.236;43957 B13824.237;44018 B13824.238;43853 B13824.239;43907 B13824.240;43958 B1382\
    4.241;44019 B13824.242;43958 B13824.243;44019 B13824.244;44077 B13824.245;44141 B13824.246"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-39747) 33554432, degreeTerms% "11976 1;11980 -\
    1;21682 -1;23231 -1;25117 -2;30912 -2;34771 -1;37894 -1;25123 -1;30914 -1;34776 -2;37896 -2;43\
    650 -1;43668 -1;23587 -1;43827 -1;32456 -2;43906 -2;38649 -1;44018 -1;32458 -1;43907 -1;38651 \
    -2;44019 -2;44103 -1;44141 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11980 B13824.214;21682 B13824.247;23231 B13824.216;25117 B13824.248;30912 B13824.218;25117 B13\
    824.249;30912 B13824.220;34771 B13824.250;37894 B13824.222;25123 B13824.251;30914 B13824.224;3\
    4776 B13824.252;37896 B13824.226;34776 B13824.253;37896 B13824.228;43650 B13824.254;43668 B138\
    24.230;23587 B13824.255;43827 B13824.232;32456 B13824.256;43906 B13824.234;32456 B13824.257;43\
    906 B13824.236;38649 B13824.258;44018 B13824.238;32458 B13824.259;43907 B13824.240;38651 B1382\
    4.260;44019 B13824.242;38651 B13824.261;44019 B13824.244;44103 B13824.292;44141 B13824.246"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-25801) 33554432, degreeTerms% "11976 1;11979 -\
    1;21969 -1;23258 -1;25117 -1;30912 -1;28106 -1;30991 -1;34771 -1;37894 -1;28122 -1;30993 -1;34\
    776 -1;37896 -1;37858 -1;38017 -1;43650 -1;43668 -1;31630 -1;43851 -1;32456 -1;43906 -1;38383 \
    -1;43957 -1;38649 -1;44018 -1;38385 -1;43958 -1;38651 -1;44019 -1;44047 -1;44077 -1;44103 -1;4\
    4141 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11979 B13824.290;21969 B13824.264;23258 B13824.217;25117 B13824.248;30912 B13824.218;28106 B13\
    824.265;30991 B13824.221;34771 B13824.250;37894 B13824.222;28122 B13824.266;30993 B13824.225;3\
    4776 B13824.252;37896 B13824.226;37858 B13824.267;38017 B13824.229;43650 B13824.254;43668 B138\
    24.230;31630 B13824.276;43851 B13824.233;32456 B13824.256;43906 B13824.234;38383 B13824.269;43\
    957 B13824.237;38649 B13824.258;44018 B13824.238;38385 B13824.270;43958 B13824.241;38651 B1382\
    4.260;44019 B13824.242;44047 B13824.293;44077 B13824.245;44103 B13824.292;44141 B13824.246"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-25801) 33554432, degreeTerms% "11976 1;11979 -\
    1;21969 -1;23258 -1;25117 -1;30912 -1;28106 -1;30991 -1;34771 -1;37894 -1;28122 -1;30993 -1;34\
    776 -1;37896 -1;37858 -1;38017 -1;43650 -1;43668 -1;31630 -1;43851 -1;32456 -1;43906 -1;38383 \
    -1;43957 -1;38649 -1;44018 -1;38385 -1;43958 -1;38651 -1;44019 -1;44047 -1;44077 -1;44103 -1;4\
    4141 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (31543) 16777216, degreeTerms% "11976 1;1197\
    8 -1;21984 -1;23261 -1;25123 -1;30914 -1;28122 -2;30993 -2;34776 -2;37896 -2;37858 -1;3801\
    7 -1;43650 -1;43668 -1;31634 -1;43853 -1;32458 -1;43907 -1;38385 -2;43958 -2;38651 -2;4401\
    9 -2;44047 -1;44077 -1;44103 -1;44141 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11978 B13824.214;21984 B13824.291;23261 B13824.223;25123 B13824.251;30914 B13824.224;28122 B13\
    824.266;30993 B13824.225;34776 B13824.252;37896 B13824.226;28122 B13824.284;30993 B13824.227;3\
    4776 B13824.253;37896 B13824.228;37858 B13824.267;38017 B13824.229;43650 B13824.254;43668 B138\
    24.230;31634 B13824.278;43853 B13824.239;32458 B13824.259;43907 B13824.240;38385 B13824.270;43\
    958 B13824.241;38651 B13824.260;44019 B13824.242;38385 B13824.275;43958 B13824.243;38651 B1382\
    4.261;44019 B13824.244;44047 B13824.293;44077 B13824.245;44103 B13824.292;44141 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (138107) 33554432, degreeTerms% "11976 1;11977 -\
    1;23203 -1;43735 -1;23587 -1;43827 -1;31630 -2;43851 -2;32456 -2;43906 -2;38383 -1;43957 -1;38\
    649 -1;44018 -1;31634 -1;43853 -1;32458 -1;43907 -1;38385 -2;43958 -2;38651 -2;44019 -2;44047 \
    -1;44077 -1;44103 -1;44141 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11977 B13824.214;23203 B13824.272;43735 B13824.231;23587 B13824.255;43827 B13824.232;31630 B13\
    824.276;43851 B13824.233;32456 B13824.256;43906 B13824.234;31630 B13824.277;43851 B13824.235;3\
    2456 B13824.257;43906 B13824.236;38383 B13824.269;43957 B13824.237;38649 B13824.258;44018 B138\
    24.238;31634 B13824.278;43853 B13824.239;32458 B13824.259;43907 B13824.240;38385 B13824.270;43\
    958 B13824.241;38651 B13824.260;44019 B13824.242;38385 B13824.275;43958 B13824.243;38651 B1382\
    4.261;44019 B13824.244;44047 B13824.293;44077 B13824.245;44103 B13824.292;44141 B13824.246"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14000


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-539465) 8388608, degreeTerms% "00683 1;0068\
    7 -1;02287 -1;03281 -1;03350 -2;03648 -2;03713 -1;03763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00687 B13824.294;02287 B13824.295;03281 B13824.296;03350 B13824.297;03648 B13824.298;03350 B13\
    824.299;03648 B13824.300;03713 B13824.301;03763 B13824.302"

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
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1978923) 67108864, degreeTerms% "00683 1;00690 \
    -1;02283 -1;03281 -1;03341 -2;03648 -2;03705 -1;03763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00690 B13824.294;02283 B13824.184;03281 B13824.296;03341 B13824.303;03648 B13824.298;03341 B13\
    824.304;03648 B13824.300;03705 B13824.305;03763 B13824.302"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-298517) 16777216, degreeTerms% "00683 1;00684 -\
    1;02394 -1;03350 -1;03341 -1;03648 -1;03511 -1;03713 -1;03705 -1;03763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00684 B13824.306;02394 B13824.307;03341 B13824.303;03350 B13824.297;03648 B13824.298;03511 B13\
    824.308;03705 B13824.305;03713 B13824.301;03763 B13824.302"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-298517) 16777216, degreeTerms% "00683 1;00684 -\
    1;02394 -1;03350 -1;03341 -1;03648 -1;03511 -1;03713 -1;03705 -1;03763 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2241757) 67108864, degreeTerms% "02277 1;02278 \
    -1;11987 -1;12472 -1;13031 -1;13190 -1;13056 -2;13234 -2;13827 -2;14103 -2;13896 -1;14172 -1;1\
    4328 -1;14420 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02278 B13824.184;11987 B13824.185;12472 B13824.309;13031 B13824.187;13190 B13824.188;13056 B13\
    824.189;13234 B13824.190;13827 B13824.191;14103 B13824.192;13056 B13824.193;13234 B13824.194;1\
    3827 B13824.195;14103 B13824.196;13896 B13824.197;14172 B13824.198;14328 B13824.199;14420 B138\
    24.200"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-883685) 67108864, degreeTerms% "02277 1;02288 -\
    1;04643 -1;12472 -1;06812 -1;13190 -1;06856 -2;13234 -2;09359 -2;14103 -2;09403 -1;14172 -1;12\
    236 -1;14420 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02288 B13824.184;04643 B13824.310;06812 B13824.202;06856 B13824.203;09359 B13824.204;06856 B13\
    824.205;09359 B13824.206;09403 B13824.207;12236 B13824.208;12472 B13824.309;13190 B13824.188;1\
    3234 B13824.190;14103 B13824.192;13234 B13824.194;14103 B13824.196;14172 B13824.198;14420 B138\
    24.200"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (26213) 67108864, degreeTerms% "02277 1;02284 -1;\
    05885 -1;13031 -1;06812 -1;13190 -1;08909 -2;13827 -2;09359 -2;14103 -2;12138 -1;14328 -1;1223\
    6 -1;14420 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02284 B13824.184;05885 B13824.210;06812 B13824.202;08909 B13824.211;09359 B13824.204;08909 B13\
    824.212;09359 B13824.206;12138 B13824.213;12236 B13824.208;13031 B13824.187;13190 B13824.188;1\
    3827 B13824.191;14103 B13824.192;13827 B13824.195;14103 B13824.196;14328 B13824.199;14420 B138\
    24.200"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (105969) 67108864, degreeTerms% "02277 1;0228\
    0 -1;05906 -1;13056 -1;06856 -1;13234 -1;08909 -1;13827 -1;09359 -1;14103 -1;08971 -1;1389\
    6 -1;09403 -1;14172 -1;12138 -1;14328 -1;12236 -1;14420 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02280 B13824.279;05906 B13824.280;06856 B13824.203;08909 B13824.211;09359 B13824.204;08971 B13\
    824.281;09403 B13824.207;12138 B13824.213;12236 B13824.208;13056 B13824.189;13234 B13824.190;1\
    3827 B13824.191;14103 B13824.192;13896 B13824.197;14172 B13824.198;14328 B13824.199;14420 B138\
    24.200"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (105969) 67108864, degreeTerms% "02277 1;0228\
    0 -1;05906 -1;13056 -1;06856 -1;13234 -1;08909 -1;13827 -1;09359 -1;14103 -1;08971 -1;1389\
    6 -1;09403 -1;14172 -1;12138 -1;14328 -1;12236 -1;14420 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4361113) 67108864, degreeTerms% "11982 1;11987 \
    -1;21566 -1;23232 -1;23262 -1;30915 -1;23276 -2;30921 -2;31001 -2;37897 -2;31016 -1;37911 -1;3\
    8023 -1;43672 -1;43743 -1;43828 -1;43854 -1;43908 -1;43857 -2;43912 -2;43959 -2;44020 -2;4396\
    5 -1;44026 -1;44078 -1;44142 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11987 B13824.214;21566 B13824.215;23232 B13824.216;23262 B13824.217;30915 B13824.218;23276 B13\
    824.219;30921 B13824.220;31001 B13824.221;37897 B13824.222;23276 B13824.223;30921 B13824.224;3\
    1001 B13824.225;37897 B13824.226;31016 B13824.227;37911 B13824.228;38023 B13824.229;43672 B138\
    24.230;43743 B13824.231;43828 B13824.232;43854 B13824.233;43908 B13824.234;43857 B13824.311;43\
    912 B13824.236;43959 B13824.237;44020 B13824.238;43857 B13824.312;43912 B13824.240;43959 B1382\
    4.241;44020 B13824.242;43965 B13824.243;44026 B13824.244;44078 B13824.245;44142 B13824.246"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (339591) 33554432, degreeTerms% "11982 1;11986 -\
    1;21672 -1;23232 -1;25086 -1;30915 -1;25101 -2;30921 -2;34750 -2;37897 -2;34763 -1;37911 -1;43\
    651 -1;43672 -1;23574 -1;43828 -1;32418 -1;43908 -1;32427 -2;43912 -2;38610 -2;44020 -2;38630 \
    -1;44026 -1;44089 -1;44142 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11986 B13824.214;21672 B13824.247;23232 B13824.216;25086 B13824.248;30915 B13824.218;25101 B13\
    824.249;30921 B13824.220;34750 B13824.250;37897 B13824.222;25101 B13824.251;30921 B13824.224;3\
    4750 B13824.252;37897 B13824.226;34763 B13824.253;37911 B13824.228;43651 B13824.254;43672 B138\
    24.230;23574 B13824.255;43828 B13824.232;32418 B13824.256;43908 B13824.234;32427 B13824.257;43\
    912 B13824.236;38610 B13824.258;44020 B13824.238;32427 B13824.259;43912 B13824.240;38610 B1382\
    4.260;44020 B13824.242;38630 B13824.261;44026 B13824.244;44089 B13824.262;44142 B13824.246"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-338997) 67108864, degreeTerms% "11982 1;11985 \
    -1;21958 -1;23262 -1;25086 -1;30915 -1;28108 -2;31001 -2;34750 -2;37897 -2;37867 -1;38023 -1;4\
    3651 -1;43672 -1;31635 -1;43854 -1;32418 -1;43908 -1;38353 -2;43959 -2;38610 -2;44020 -2;4403\
    3 -1;44078 -1;44089 -1;44142 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11985 B13824.214;21958 B13824.264;23262 B13824.217;25086 B13824.248;30915 B13824.218;28108 B13\
    824.265;31001 B13824.221;34750 B13824.250;37897 B13824.222;28108 B13824.266;31001 B13824.225;3\
    4750 B13824.252;37897 B13824.226;37867 B13824.267;38023 B13824.229;43651 B13824.254;43672 B138\
    24.230;31635 B13824.268;43854 B13824.233;32418 B13824.256;43908 B13824.234;38353 B13824.269;43\
    959 B13824.237;38610 B13824.258;44020 B13824.238;38353 B13824.270;43959 B13824.241;38610 B1382\
    4.260;44020 B13824.242;44033 B13824.271;44078 B13824.245;44089 B13824.262;44142 B13824.246"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (33077) 16777216, degreeTerms% "11982 1;1198\
    4 -1;21985 -1;23276 -1;25101 -1;30921 -1;28108 -1;31001 -1;34750 -1;37897 -1;28134 -1;3101\
    6 -1;34763 -1;37911 -1;37867 -1;38023 -1;43651 -1;43672 -1;31639 -1;43857 -1;32427 -1;4391\
    2 -1;38353 -1;43959 -1;38610 -1;44020 -1;38364 -1;43965 -1;38630 -1;44026 -1;44033 -1;4407\
    8 -1;44089 -1;44142 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11984 B13824.282;21985 B13824.283;23276 B13824.219;25101 B13824.249;30921 B13824.220;28108 B13\
    824.265;31001 B13824.221;34750 B13824.250;37897 B13824.222;28134 B13824.284;31016 B13824.227;3\
    4763 B13824.253;37911 B13824.228;37867 B13824.267;38023 B13824.229;43651 B13824.254;43672 B138\
    24.230;31639 B13824.273;43857 B13824.311;32427 B13824.257;43912 B13824.236;38353 B13824.269;43\
    959 B13824.237;38610 B13824.258;44020 B13824.238;38364 B13824.275;43965 B13824.243;38630 B1382\
    4.261;44026 B13824.244;44033 B13824.271;44078 B13824.245;44089 B13824.262;44142 B13824.246"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (33077) 16777216, degreeTerms% "11982 1;1198\
    4 -1;21985 -1;23276 -1;25101 -1;30921 -1;28108 -1;31001 -1;34750 -1;37897 -1;28134 -1;3101\
    6 -1;34763 -1;37911 -1;37867 -1;38023 -1;43651 -1;43672 -1;31639 -1;43857 -1;32427 -1;4391\
    2 -1;38353 -1;43959 -1;38610 -1;44020 -1;38364 -1;43965 -1;38630 -1;44026 -1;44033 -1;4407\
    8 -1;44089 -1;44142 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-284795) 4194304, degreeTerms% "11982 1;11983 -\
    1;23208 -1;43743 -1;23574 -1;43828 -1;31635 -1;43854 -1;32418 -1;43908 -1;31639 -2;43857 -2;32\
    427 -2;43912 -2;38353 -2;43959 -2;38610 -2;44020 -2;38364 -1;43965 -1;38630 -1;44026 -1;44033 \
    -1;44078 -1;44089 -1;44142 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "11983 B13824.214;23208 B13824.272;43743 B13824.231;23574 B13824.255;43828 B13824.232;31635 B13\
    824.268;43854 B13824.233;32418 B13824.256;43908 B13824.234;31639 B13824.273;43857 B13824.311;3\
    2427 B13824.257;43912 B13824.236;38353 B13824.269;43959 B13824.237;38610 B13824.258;44020 B138\
    24.238;31639 B13824.274;43857 B13824.312;32427 B13824.259;43912 B13824.240;38353 B13824.270;43\
    959 B13824.241;38610 B13824.260;44020 B13824.242;38364 B13824.275;43965 B13824.243;38630 B1382\
    4.261;44026 B13824.244;44033 B13824.271;44078 B13824.245;44089 B13824.262;44142 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1035257) 16777216, degreeTerms% "00706 1;0071\
    3 -1;02303 -1;03301 -2;03661 -1;03367 -1;03680 -2;03775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00713 B13824.294;02303 B13824.184;03301 B13824.296;03301 B13824.303;03661 B13824.298;03367 B13\
    824.304;03680 B13824.300;03680 B13824.305;03775 B13824.302"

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

end EN.Certificate.ReplayDegreeRows.Rows14000
end
end
end
