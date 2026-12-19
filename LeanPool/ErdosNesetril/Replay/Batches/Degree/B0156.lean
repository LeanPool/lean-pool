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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows09600
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008



public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007

public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023

public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P063

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0156 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09984


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-476239) 67108864, degreeTerms% "08418 1;08422 -\
    1;18506 -1;19177 -1;20384 -1;20871 -1;25810 -1;26254 -1;28954 -1;30382 -1;25892 -1;26354 -1;30\
    470 -1;30610 -1;30549 -1;30686 -1;36882 -1;36937 -1;28703 -1;32768 -1;29936 -1;33871 -1;37115 \
    -1;37169 -1;37508 -1;37535 -1;37280 -1;37358 -1;37563 -1;37594 -1;37632 -1;37683 -1;37742 -1;3\
    7807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08422 B09984.0;18506 B09984.1;19177 B09984.2;20384 B09984.3;20871 B09984.4;25810 B09984.5;2625\
    4 B09984.6;28954 B09984.7;30382 B09984.8;25892 B09984.9;26354 B09984.10;30470 B09984.11;30610 \
    B09984.12;30549 B09984.13;30686 B09984.14;36882 B09984.15;36937 B09984.16;28703 B09984.17;3276\
    8 B09984.18;29936 B09984.19;33871 B09984.20;37115 B09984.21;37169 B09984.22;37508 B09984.23;37\
    535 B09984.24;37280 B09984.25;37358 B09984.26;37563 B09984.27;37594 B09984.28;37632 B09984.29;\
    37683 B09984.30;37742 B09984.31;37807 B09984.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1500505) 33554432, degreeTerms% "08418 1;08421 -\
    1;18854 -1;19246 -1;25810 -2;26254 -2;28954 -1;30382 -1;20839 -1;20905 -1;30549 -2;30686 -2;36\
    882 -1;36937 -1;34910 -1;35018 -1;37115 -2;37169 -2;37508 -1;37535 -1;35692 -1;35791 -1;37632 \
    -2;37683 -2;37742 -1;37807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08421 B09984.33;18854 B09984.34;19246 B09984.35;25810 B09984.5;26254 B09984.6;25810 B09984.36;\
    26254 B09984.37;28954 B09984.7;30382 B09984.8;20839 B09984.38;20905 B09984.39;30549 B09984.13;\
    30686 B09984.14;30549 B09984.40;30686 B09984.41;36882 B09984.15;36937 B09984.16;34910 B09984.4\
    2;35018 B09984.43;37115 B09984.21;37169 B09984.22;37115 B09984.44;37169 B09984.45;37508 B09984\
    .23;37535 B09984.24;35692 B09984.46;35791 B09984.47;37632 B09984.29;37683 B09984.30;37632 B099\
    84.48;37683 B09984.49;37742 B09984.31;37807 B09984.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-968349) 33554432, degreeTerms% "08418 1;08420 -\
    1;18873 -1;19280 -1;25892 -2;26354 -2;30470 -1;30610 -1;20839 -1;20905 -1;30549 -2;30686 -2;36\
    882 -1;36937 -1;34934 -1;35060 -1;37280 -2;37358 -2;37563 -1;37594 -1;35692 -1;35791 -1;37632 \
    -2;37683 -2;37742 -1;37807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08420 B09984.33;18873 B09984.50;19280 B09984.51;25892 B09984.9;26354 B09984.10;25892 B099\
      84.52;26354 B09984.53;30470 B09984.11;30610 B09984.12;20839 B09984.38;20905 B09984.39;30\
      549 B09984.13;30686 B09984.14;30549 B09984.40;30686 B09984.41;36882 B09984.15;36937 B099\
      84.16;34934 B09984.54;35060 B09984.55;37280 B09984.25;37358 B09984.26;37280 B09984.56;37\
      358 B09984.57;37563 B09984.27;37594 B09984.28;35692 B09984.46;35791 B09984.47;37632 B099\
      84.29;37683 B09984.30;37632 B09984.48;37683 B09984.49;37742 B09984.31;37807 B09984.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-351325) 33554432, degreeTerms% "08418 1;08419 -\
    1;28095 -1;32545 -1;28703 -2;32768 -2;29936 -1;33871 -1;34910 -1;35018 -1;37115 -2;37169 -2;37\
    508 -1;37535 -1;34934 -1;35060 -1;37280 -2;37358 -2;37563 -1;37594 -1;35692 -1;35791 -1;37632 \
    -2;37683 -2;37742 -1;37807 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08419 B09984.33;28095 B09984.58;32545 B09984.59;28703 B09984.17;32768 B09984.18;28703 B09984.6\
    0;32768 B09984.61;29936 B09984.19;33871 B09984.20;34910 B09984.42;35018 B09984.43;37115 B09984\
    .21;37169 B09984.22;37115 B09984.44;37169 B09984.45;37508 B09984.23;37535 B09984.24;34934 B099\
    84.54;35060 B09984.55;37280 B09984.25;37358 B09984.26;37280 B09984.56;37358 B09984.57;37563 B0\
    9984.27;37594 B09984.28;35692 B09984.46;35791 B09984.47;37632 B09984.29;37683 B09984.30;37632 \
    B09984.48;37683 B09984.49;37742 B09984.31;37807 B09984.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08424 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1469027) 33554432, degreeTerms% "08424 1;08\
    430 -1;17712 -1;19178 -1;19181 -1;20872 -1;19247 -1;26255 -1;26258 -1;30383 -1;19283 -1;26\
    356 -1;26360 -1;30613 -1;20906 -1;30687 -1;30688 -1;36941 -1;32537 -1;32735 -1;32756 -1;33\
    858 -1;35021 -1;37173 -1;37175 -1;37537 -1;35064 -1;37363 -1;37365 -1;37597 -1;35794 -1;37\
    685 -1;37686 -1;37808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08430 B09984.33;17712 B09984.62;19178 B09984.2;19181 B09984.63;20872 B09984.4;19247 B09984.35;\
    26255 B09984.6;26258 B09984.37;30383 B09984.8;19283 B09984.51;26356 B09984.10;26360 B09984.53;\
    30613 B09984.12;20906 B09984.39;30687 B09984.14;30688 B09984.41;36941 B09984.16;32537 B09984.5\
    9;32735 B09984.18;32756 B09984.61;33858 B09984.20;35021 B09984.43;37173 B09984.22;37175 B09984\
    .45;37537 B09984.24;35064 B09984.55;37363 B09984.26;37365 B09984.57;37597 B09984.28;35794 B099\
    84.47;37685 B09984.30;37686 B09984.49;37808 B09984.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08424 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (544785) 33554432, degreeTerms% "08424 1;0842\
    9 -1;18481 -1;19178 -1;20375 -1;20872 -1;25811 -1;26255 -1;28937 -1;30383 -1;25894 -1;2635\
    6 -1;30472 -1;30613 -1;30550 -1;30687 -1;36886 -1;36941 -1;28670 -1;32735 -1;29928 -1;3385\
    8 -1;37112 -1;37173 -1;37507 -1;37537 -1;37285 -1;37363 -1;37566 -1;37597 -1;37634 -1;3768\
    5 -1;37743 -1;37808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08429 B09984.33;18481 B09984.1;19178 B09984.2;20375 B09984.3;20872 B09984.4;25811 B09984.5;262\
    55 B09984.6;28937 B09984.7;30383 B09984.8;25894 B09984.9;26356 B09984.10;30472 B09984.11;3061\
    3 B09984.12;30550 B09984.13;30687 B09984.14;36886 B09984.15;36941 B09984.16;28670 B09984.17;32\
    735 B09984.18;29928 B09984.19;33858 B09984.20;37112 B09984.64;37173 B09984.22;37507 B09984.65;\
    37537 B09984.24;37285 B09984.25;37363 B09984.26;37566 B09984.27;37597 B09984.28;37634 B09984.2\
    9;37685 B09984.30;37743 B09984.31;37808 B09984.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08424 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1563549) 67108864, degreeTerms% "08424 1;08428 -\
    1;18507 -1;19181 -1;20375 -1;20872 -1;25814 -1;26258 -1;28937 -1;30383 -1;25898 -1;26360 -1;30\
    472 -1;30613 -1;30552 -1;30688 -1;36886 -1;36941 -1;28696 -1;32756 -1;29928 -1;33858 -1;37119 \
    -1;37175 -1;37507 -1;37537 -1;37287 -1;37365 -1;37566 -1;37597 -1;37635 -1;37686 -1;37743 -1;3\
    7808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08428 B09984.33;18507 B09984.66;19181 B09984.63;20375 B09984.3;20872 B09984.4;25814 B09984.36;\
    26258 B09984.37;28937 B09984.7;30383 B09984.8;25898 B09984.52;26360 B09984.53;30472 B09984.11;\
    30613 B09984.12;30552 B09984.40;30688 B09984.41;36886 B09984.15;36941 B09984.16;28696 B09984.6\
    0;32756 B09984.61;29928 B09984.19;33858 B09984.20;37119 B09984.44;37175 B09984.45;37507 B09984\
    .65;37537 B09984.24;37287 B09984.56;37365 B09984.57;37566 B09984.27;37597 B09984.28;37635 B099\
    84.48;37686 B09984.49;37743 B09984.31;37808 B09984.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08424 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-13581523) 67108864, degreeTerms% "08424 1;0\
    8427 -1;18851 -1;19247 -1;25811 -1;26255 -1;25814 -1;26258 -1;28937 -1;30383 -1;20840 -1;2\
    0906 -1;30550 -1;30687 -1;30552 -1;30688 -1;36886 -1;36941 -1;34913 -1;35021 -1;37112 -1;3\
    7173 -1;37119 -1;37175 -1;37507 -1;37537 -1;35695 -1;35794 -1;37634 -1;37685 -1;37635 -1;3\
    7686 -1;37743 -1;37808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08427 B09984.33;18851 B09984.67;19247 B09984.35;25811 B09984.5;26255 B09984.6;25814 B09984.36;\
    26258 B09984.37;28937 B09984.7;30383 B09984.8;20840 B09984.38;20906 B09984.39;30550 B09984.13;\
    30687 B09984.14;30552 B09984.40;30688 B09984.41;36886 B09984.15;36941 B09984.16;34913 B09984.4\
    2;35021 B09984.43;37112 B09984.64;37173 B09984.22;37119 B09984.44;37175 B09984.45;37507 B09984\
    .65;37537 B09984.24;35695 B09984.46;35794 B09984.47;37634 B09984.29;37685 B09984.30;37635 B099\
    84.48;37686 B09984.49;37743 B09984.31;37808 B09984.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08424 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (5068397) 67108864, degreeTerms% "08424 1;08426 -\
    1;18876 -1;19283 -1;25894 -1;26356 -1;25898 -1;26360 -1;30472 -1;30613 -1;20840 -1;20906 -1;30\
    550 -1;30687 -1;30552 -1;30688 -1;36886 -1;36941 -1;34938 -1;35064 -1;37285 -1;37363 -1;37287 \
    -1;37365 -1;37566 -1;37597 -1;35695 -1;35794 -1;37634 -1;37685 -1;37635 -1;37686 -1;37743 -1;3\
    7808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08426 B09984.33;18876 B09984.50;19283 B09984.51;25894 B09984.9;26356 B09984.10;25898 B099\
      84.52;26360 B09984.53;30472 B09984.11;30613 B09984.12;20840 B09984.38;20906 B09984.39;30\
      550 B09984.13;30687 B09984.14;30552 B09984.40;30688 B09984.41;36886 B09984.15;36941 B099\
      84.16;34938 B09984.54;35064 B09984.55;37285 B09984.25;37363 B09984.26;37287 B09984.56;37\
      365 B09984.57;37566 B09984.27;37597 B09984.28;35695 B09984.46;35794 B09984.47;37634 B099\
      84.29;37685 B09984.30;37635 B09984.48;37686 B09984.49;37743 B09984.31;37808 B09984.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08424 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3776837) 67108864, degreeTerms% "08424 1;08\
    425 -1;28087 -1;32537 -1;28670 -1;32735 -1;28696 -1;32756 -1;29928 -1;33858 -1;34913 -1;35\
    021 -1;37112 -1;37173 -1;37119 -1;37175 -1;37507 -1;37537 -1;34938 -1;35064 -1;37285 -1;37\
    363 -1;37287 -1;37365 -1;37566 -1;37597 -1;35695 -1;35794 -1;37634 -1;37685 -1;37635 -1;37\
    686 -1;37743 -1;37808 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08425 B09984.33;28087 B09984.58;32537 B09984.59;28670 B09984.17;32735 B09984.18;28696 B09984.6\
    0;32756 B09984.61;29928 B09984.19;33858 B09984.20;34913 B09984.42;35021 B09984.43;37112 B09984\
    .64;37173 B09984.22;37119 B09984.44;37175 B09984.45;37507 B09984.65;37537 B09984.24;34938 B099\
    84.54;35064 B09984.55;37285 B09984.25;37363 B09984.26;37287 B09984.56;37365 B09984.57;37566 B0\
    9984.27;37597 B09984.28;35695 B09984.46;35794 B09984.47;37634 B09984.29;37685 B09984.30;37635 \
    B09984.48;37686 B09984.49;37743 B09984.31;37808 B09984.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08431 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (226951) 16777216, degreeTerms% "08431 1;08437 -\
    1;17713 -1;19179 -1;19182 -1;20873 -1;19249 -1;26256 -1;26260 -1;30384 -1;19281 -1;26355 -1;26\
    358 -1;30612 -1;20907 -1;30689 -1;30690 -1;36942 -1;32542 -1;32743 -1;32761 -1;33864 -1;35022 \
    -1;37174 -1;37176 -1;37538 -1;35063 -1;37362 -1;37364 -1;37596 -1;35796 -1;37687 -1;37688 -1;3\
    7809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08437 B09984.33;17713 B09984.62;19179 B09984.2;19182 B09984.63;20873 B09984.4;19249 B09984.35;\
    26256 B09984.6;26260 B09984.37;30384 B09984.8;19281 B09984.51;26355 B09984.10;26358 B09984.53;\
    30612 B09984.12;20907 B09984.39;30689 B09984.14;30690 B09984.41;36942 B09984.16;32542 B09984.5\
    9;32743 B09984.18;32761 B09984.61;33864 B09984.20;35022 B09984.43;37174 B09984.22;37176 B09984\
    .45;37538 B09984.24;35063 B09984.55;37362 B09984.26;37364 B09984.57;37596 B09984.28;35796 B099\
    84.47;37687 B09984.30;37688 B09984.49;37809 B09984.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08431 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1200967) 67108864, degreeTerms% "08431 1;08\
    436 -1;18488 -1;19179 -1;20381 -1;20873 -1;25812 -1;26256 -1;28949 -1;30384 -1;25893 -1;26\
    355 -1;30471 -1;30612 -1;30553 -1;30689 -1;36887 -1;36942 -1;28685 -1;32743 -1;29933 -1;33\
    864 -1;37118 -1;37174 -1;37510 -1;37538 -1;37284 -1;37362 -1;37565 -1;37596 -1;37636 -1;37\
    687 -1;37744 -1;37809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08436 B09984.33;18488 B09984.1;19179 B09984.2;20381 B09984.3;20873 B09984.4;25812 B09984.5;262\
    56 B09984.6;28949 B09984.7;30384 B09984.8;25893 B09984.9;26355 B09984.10;30471 B09984.11;3061\
    2 B09984.12;30553 B09984.13;30689 B09984.14;36887 B09984.15;36942 B09984.16;28685 B09984.17;32\
    743 B09984.18;29933 B09984.19;33864 B09984.20;37118 B09984.64;37174 B09984.22;37510 B09984.65;\
    37538 B09984.24;37284 B09984.25;37362 B09984.26;37565 B09984.27;37596 B09984.28;37636 B09984.2\
    9;37687 B09984.30;37744 B09984.31;37809 B09984.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08431 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1135529) 67108864, degreeTerms% "08431 1;08\
    435 -1;18508 -1;19182 -1;20381 -1;20873 -1;25816 -1;26260 -1;28949 -1;30384 -1;25896 -1;26\
    358 -1;30471 -1;30612 -1;30555 -1;30690 -1;36887 -1;36942 -1;28700 -1;32761 -1;29933 -1;33\
    864 -1;37120 -1;37176 -1;37510 -1;37538 -1;37286 -1;37364 -1;37565 -1;37596 -1;37637 -1;37\
    688 -1;37744 -1;37809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08435 B09984.33;18508 B09984.66;19182 B09984.63;20381 B09984.3;20873 B09984.4;25816 B09984.36;\
    26260 B09984.37;28949 B09984.7;30384 B09984.8;25896 B09984.52;26358 B09984.53;30471 B09984.11;\
    30612 B09984.12;30555 B09984.40;30690 B09984.41;36887 B09984.15;36942 B09984.16;28700 B09984.6\
    0;32761 B09984.61;29933 B09984.19;33864 B09984.20;37120 B09984.44;37176 B09984.45;37510 B09984\
    .65;37538 B09984.24;37286 B09984.56;37364 B09984.57;37565 B09984.27;37596 B09984.28;37637 B099\
    84.48;37688 B09984.49;37744 B09984.31;37809 B09984.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08431 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-11636355) 67108864, degreeTerms% "08431 1;\
    08434 -1;18856 -1;19249 -1;25812 -1;26256 -1;25816 -1;26260 -1;28949 -1;30384 -1;20842 -1;\
    20907 -1;30553 -1;30689 -1;30555 -1;30690 -1;36887 -1;36942 -1;34914 -1;35022 -1;37118 -1;\
    37174 -1;37120 -1;37176 -1;37510 -1;37538 -1;35697 -1;35796 -1;37636 -1;37687 -1;37637 -1;\
    37688 -1;37744 -1;37809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08434 B09984.33;18856 B09984.34;19249 B09984.35;25812 B09984.5;26256 B09984.6;25816 B09984.36;\
    26260 B09984.37;28949 B09984.7;30384 B09984.8;20842 B09984.38;20907 B09984.39;30553 B09984.13;\
    30689 B09984.14;30555 B09984.40;30690 B09984.41;36887 B09984.15;36942 B09984.16;34914 B09984.4\
    2;35022 B09984.43;37118 B09984.64;37174 B09984.22;37120 B09984.44;37176 B09984.45;37510 B09984\
    .65;37538 B09984.24;35697 B09984.46;35796 B09984.47;37636 B09984.29;37687 B09984.30;37637 B099\
    84.48;37688 B09984.49;37744 B09984.31;37809 B09984.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08431 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (7696047) 67108864, degreeTerms% "08431 1;08\
    433 -1;18874 -1;19281 -1;25893 -1;26355 -1;25896 -1;26358 -1;30471 -1;30612 -1;20842 -1;20\
    907 -1;30553 -1;30689 -1;30555 -1;30690 -1;36887 -1;36942 -1;34937 -1;35063 -1;37284 -1;37\
    362 -1;37286 -1;37364 -1;37565 -1;37596 -1;35697 -1;35796 -1;37636 -1;37687 -1;37637 -1;37\
    688 -1;37744 -1;37809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08433 B09984.33;18874 B09984.50;19281 B09984.51;25893 B09984.9;26355 B09984.10;25896 B099\
      84.52;26358 B09984.53;30471 B09984.11;30612 B09984.12;20842 B09984.38;20907 B09984.39;30\
      553 B09984.13;30689 B09984.14;30555 B09984.40;30690 B09984.41;36887 B09984.15;36942 B099\
      84.16;34937 B09984.54;35063 B09984.55;37284 B09984.25;37362 B09984.26;37286 B09984.56;37\
      364 B09984.57;37565 B09984.27;37596 B09984.28;35697 B09984.46;35796 B09984.47;37636 B099\
      84.29;37687 B09984.30;37637 B09984.48;37688 B09984.49;37744 B09984.31;37809 B09984.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08431 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3024855) 67108864, degreeTerms% "08431 1;0\
    8432 -1;28092 -1;32542 -1;28685 -1;32743 -1;28700 -1;32761 -1;29933 -1;33864 -1;34914 -1;3\
    5022 -1;37118 -1;37174 -1;37120 -1;37176 -1;37510 -1;37538 -1;34937 -1;35063 -1;37284 -1;3\
    7362 -1;37286 -1;37364 -1;37565 -1;37596 -1;35697 -1;35796 -1;37636 -1;37687 -1;37637 -1;3\
    7688 -1;37744 -1;37809 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08432 B09984.33;28092 B09984.58;32542 B09984.59;28685 B09984.17;32743 B09984.18;28700 B09984.6\
    0;32761 B09984.61;29933 B09984.19;33864 B09984.20;34914 B09984.42;35022 B09984.43;37118 B09984\
    .64;37174 B09984.22;37120 B09984.44;37176 B09984.45;37510 B09984.65;37538 B09984.24;34937 B099\
    84.54;35063 B09984.55;37284 B09984.25;37362 B09984.26;37286 B09984.56;37364 B09984.57;37565 B0\
    9984.27;37596 B09984.28;35697 B09984.46;35796 B09984.47;37636 B09984.29;37687 B09984.30;37637 \
    B09984.48;37688 B09984.49;37744 B09984.31;37809 B09984.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10000


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03092 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-403805) 67108864, degreeTerms% "03092 1;03094 -\
    1;08444 -1;10479 -1;10710 -1;11529 -1;11000 -1;13829 -1;13968 -1;14329 -1;11249 -1;14831 -1;14\
    874 -1;15200 -1;11791 -1;15456 -1;15489 -1;15634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03094 B09984.68;08444 B09984.69;10479 B09984.70;10710 B09984.71;11529 B09984.72;11000 B09984.7\
    3;13829 B09984.74;13968 B09984.75;14329 B09984.76;11249 B09984.77;14831 B09984.78;14874 B09984\
    .79;15200 B09984.80;11791 B09984.81;15456 B09984.82;15489 B09984.83;15634 B09984.84"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03092 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-968413) 67108864, degreeTerms% "03092 1;03106 -\
    1;06658 -1;10479 -1;08069 -1;11529 -1;10414 -1;13829 -1;11483 -1;14329 -1;12876 -1;14831 -1;14\
    492 -1;15200 -1;14685 -1;15456 -1;15127 -1;15634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03106 B09984.68;06658 B09984.85;08069 B09984.86;10414 B09984.87;11483 B09984.88;10479 B09984.7\
    0;11529 B09984.72;13829 B09984.74;14329 B09984.76;12876 B09984.89;14492 B09984.90;14685 B09984\
    .91;15127 B09984.92;14831 B09984.78;15200 B09984.80;15456 B09984.82;15634 B09984.84"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03092 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1034457) 67108864, degreeTerms% "03092 1;03101 \
    -1;06769 -1;10710 -1;08069 -1;11529 -1;10624 -1;13968 -1;11483 -1;14329 -1;13006 -1;14874 -1;1\
    4492 -1;15200 -1;14722 -1;15489 -1;15127 -1;15634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03101 B09984.68;06769 B09984.93;08069 B09984.86;10624 B09984.94;11483 B09984.88;10710 B09984.7\
    1;11529 B09984.72;13968 B09984.75;14329 B09984.76;13006 B09984.95;14492 B09984.90;14722 B09984\
    .96;15127 B09984.92;14874 B09984.79;15200 B09984.80;15489 B09984.83;15634 B09984.84"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03092 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-260991) 67108864, degreeTerms% "03092 1;03097 -\
    1;08340 -1;11000 -1;10414 -1;13829 -1;10624 -1;13968 -1;11483 -1;14329 -1;11119 -1;11791 -1;14\
    685 -1;15456 -1;14722 -1;15489 -1;15127 -1;15634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03097 B09984.68;08340 B09984.97;10414 B09984.87;10624 B09984.94;11483 B09984.88;11000 B09984.7\
    3;13829 B09984.74;13968 B09984.75;14329 B09984.76;11119 B09984.98;14685 B09984.91;14722 B09984\
    .96;15127 B09984.92;11791 B09984.81;15456 B09984.82;15489 B09984.83;15634 B09984.84"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03092 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1604901) 67108864, degreeTerms% "03092 1;03093 \
    -1;09158 -1;11249 -1;12876 -1;14831 -1;13006 -1;14874 -1;14492 -1;15200 -1;11119 -1;11791 -1;1\
    4685 -1;15456 -1;14722 -1;15489 -1;15127 -1;15634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03093 B09984.68;09158 B09984.99;12876 B09984.89;13006 B09984.95;14492 B09984.90;11119 B09984.9\
    8;14685 B09984.91;14722 B09984.96;15127 B09984.92;11249 B09984.77;14831 B09984.78;14874 B09984\
    .79;15200 B09984.80;11791 B09984.81;15456 B09984.82;15489 B09984.83;15634 B09984.84"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08438 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-701755) 67108864, degreeTerms% "08438 1;08444 -\
    1;17714 -1;19183 -1;19195 -1;20874 -1;19250 -1;26261 -1;26276 -1;30386 -1;19291 -1;26367 -1;26\
    381 -1;30627 -1;20908 -1;30692 -1;30699 -1;36958 -1;32533 -1;32729 -1;32753 -1;33853 -1;35036 \
    -1;37195 -1;37202 -1;37539 -1;35083 -1;37388 -1;37393 -1;37598 -1;35812 -1;37689 -1;37692 -1;3\
    7810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08444 B09984.33;17714 B09984.62;19183 B09984.2;19195 B09984.63;20874 B09984.4;19250 B09984.35;\
    26261 B09984.6;26276 B09984.37;30386 B09984.8;19291 B09984.51;26367 B09984.10;26381 B09984.53;\
    30627 B09984.12;20908 B09984.39;30692 B09984.14;30699 B09984.41;36958 B09984.16;32533 B09984.5\
    9;32729 B09984.18;32753 B09984.61;33853 B09984.20;35036 B09984.43;37195 B09984.22;37202 B09984\
    .45;37539 B09984.24;35083 B09984.55;37388 B09984.26;37393 B09984.57;37598 B09984.100;35812 B09\
    984.47;37689 B09984.30;37692 B09984.49;37810 B09984.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08438 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-19807) 67108864, degreeTerms% "08438 1;0844\
    3 -1;18476 -1;19183 -1;20370 -1;20874 -1;25817 -1;26261 -1;28930 -1;30386 -1;25905 -1;2636\
    7 -1;30481 -1;30627 -1;30557 -1;30692 -1;36903 -1;36958 -1;28664 -1;32729 -1;29924 -1;3385\
    3 -1;37107 -1;37195 -1;37502 -1;37539 -1;37310 -1;37388 -1;37567 -1;37598 -1;37638 -1;3768\
    9 -1;37745 -1;37810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08443 B09984.33;18476 B09984.1;19183 B09984.2;20370 B09984.3;20874 B09984.4;25817 B09984.5;262\
    61 B09984.6;28930 B09984.7;30386 B09984.8;25905 B09984.9;26367 B09984.10;30481 B09984.11;3062\
    7 B09984.12;30557 B09984.13;30692 B09984.14;36903 B09984.15;36958 B09984.16;28664 B09984.17;32\
    729 B09984.18;29924 B09984.19;33853 B09984.20;37107 B09984.64;37195 B09984.22;37502 B09984.65;\
    37539 B09984.24;37310 B09984.25;37388 B09984.26;37567 B09984.101;37598 B09984.100;37638 B09984\
    .29;37689 B09984.30;37745 B09984.31;37810 B09984.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08438 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (235) 33554432, degreeTerms% "08438 1;08442 -1;18\
    509 -1;19195 -1;20370 -1;20874 -1;25832 -1;26276 -1;28930 -1;30386 -1;25919 -1;26381 -1;30481 \
    -1;30627 -1;30570 -1;30699 -1;36903 -1;36958 -1;28694 -1;32753 -1;29924 -1;33853 -1;37121 -1;3\
    7202 -1;37502 -1;37539 -1;37315 -1;37393 -1;37567 -1;37598 -1;37641 -1;37692 -1;37745 -1;3781\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08442 B09984.33;18509 B09984.66;19195 B09984.63;20370 B09984.3;20874 B09984.4;25832 B09984.36;\
    26276 B09984.37;28930 B09984.7;30386 B09984.8;25919 B09984.52;26381 B09984.53;30481 B09984.11;\
    30627 B09984.12;30570 B09984.40;30699 B09984.41;36903 B09984.15;36958 B09984.16;28694 B09984.6\
    0;32753 B09984.61;29924 B09984.19;33853 B09984.20;37121 B09984.102;37202 B09984.45;37502 B0998\
    4.65;37539 B09984.24;37315 B09984.56;37393 B09984.57;37567 B09984.101;37598 B09984.100;37641 B\
    09984.48;37692 B09984.49;37745 B09984.31;37810 B09984.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08438 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1680495) 67108864, degreeTerms% "08438 1;08\
    441 -1;18846 -1;19250 -1;25817 -1;26261 -1;25832 -1;26276 -1;28930 -1;30386 -1;20844 -1;20\
    908 -1;30557 -1;30692 -1;30570 -1;30699 -1;36903 -1;36958 -1;34916 -1;35036 -1;37107 -1;37\
    195 -1;37121 -1;37202 -1;37502 -1;37539 -1;35713 -1;35812 -1;37638 -1;37689 -1;37641 -1;37\
    692 -1;37745 -1;37810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08441 B09984.33;18846 B09984.67;19250 B09984.35;25817 B09984.5;26261 B09984.6;25832 B09984.36;\
    26276 B09984.37;28930 B09984.7;30386 B09984.8;20844 B09984.38;20908 B09984.39;30557 B09984.13;\
    30692 B09984.14;30570 B09984.40;30699 B09984.41;36903 B09984.15;36958 B09984.16;34916 B09984.1\
    03;35036 B09984.43;37107 B09984.64;37195 B09984.22;37121 B09984.102;37202 B09984.45;37502 B099\
    84.65;37539 B09984.24;35713 B09984.46;35812 B09984.47;37638 B09984.29;37689 B09984.30;37641 B0\
    9984.48;37692 B09984.49;37745 B09984.31;37810 B09984.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08438 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1664531) 67108864, degreeTerms% "08438 1;08440 -\
    1;18884 -1;19291 -1;25905 -1;26367 -1;25919 -1;26381 -1;30481 -1;30627 -1;20844 -1;20908 -1;30\
    557 -1;30692 -1;30570 -1;30699 -1;36903 -1;36958 -1;34957 -1;35083 -1;37310 -1;37388 -1;37315 \
    -1;37393 -1;37567 -1;37598 -1;35713 -1;35812 -1;37638 -1;37689 -1;37641 -1;37692 -1;37745 -1;3\
    7810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08440 B09984.33;18884 B09984.50;19291 B09984.51;25905 B09984.9;26367 B09984.10;25919 B099\
      84.52;26381 B09984.53;30481 B09984.11;30627 B09984.12;20844 B09984.38;20908 B09984.39;30\
      557 B09984.13;30692 B09984.14;30570 B09984.40;30699 B09984.41;36903 B09984.15;36958 B099\
      84.16;34957 B09984.54;35083 B09984.55;37310 B09984.25;37388 B09984.26;37315 B09984.56;37\
      393 B09984.57;37567 B09984.101;37598 B09984.100;35713 B09984.46;35812 B09984.47;37638 B0\
      9984.29;37689 B09984.30;37641 B09984.48;37692 B09984.49;37745 B09984.31;37810 B09984.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08438 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-136505) 8388608, degreeTerms% "08438 1;08439 -\
    1;28083 -1;32533 -1;28664 -1;32729 -1;28694 -1;32753 -1;29924 -1;33853 -1;34916 -1;35036 -1;37\
    107 -1;37195 -1;37121 -1;37202 -1;37502 -1;37539 -1;34957 -1;35083 -1;37310 -1;37388 -1;37315 \
    -1;37393 -1;37567 -1;37598 -1;35713 -1;35812 -1;37638 -1;37689 -1;37641 -1;37692 -1;37745 -1;3\
    7810 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08439 B09984.33;28083 B09984.58;32533 B09984.59;28664 B09984.17;32729 B09984.18;28694 B09984.6\
    0;32753 B09984.61;29924 B09984.19;33853 B09984.20;34916 B09984.103;35036 B09984.43;37107 B0998\
    4.64;37195 B09984.22;37121 B09984.102;37202 B09984.45;37502 B09984.65;37539 B09984.24;34957 B0\
    9984.54;35083 B09984.55;37310 B09984.25;37388 B09984.26;37315 B09984.56;37393 B09984.57;37567 \
    B09984.101;37598 B09984.100;35713 B09984.46;35812 B09984.47;37638 B09984.29;37689 B09984.30;37\
    641 B09984.48;37692 B09984.49;37745 B09984.31;37810 B09984.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03129 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-245089) 8388608, degreeTerms% "03129 1;03131 -\
    1;08451 -1;10486 -1;10717 -1;11542 -1;11038 -1;13849 -1;13981 -1;14341 -1;11222 -1;14739 -1;14\
    867 -1;15206 -1;11813 -1;15466 -1;15504 -1;15647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03131 B09984.68;08451 B09984.69;10486 B09984.70;10717 B09984.71;11542 B09984.72;11038 B09984.7\
    3;13849 B09984.74;13981 B09984.75;14341 B09984.76;11222 B09984.77;14739 B09984.78;14867 B09984\
    .79;15206 B09984.80;11813 B09984.81;15466 B09984.82;15504 B09984.83;15647 B09984.84"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03129 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-101095) 16777216, degreeTerms% "03129 1;03143 \
    -1;06671 -1;10486 -1;08081 -1;11542 -1;10428 -1;13849 -1;11496 -1;14341 -1;12838 -1;14739 -1;1\
    4498 -1;15206 -1;14689 -1;15466 -1;15139 -1;15647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03143 B09984.68;06671 B09984.85;08081 B09984.86;10428 B09984.87;11496 B09984.88;10486 B09984.7\
    0;11542 B09984.72;13849 B09984.74;14341 B09984.76;12838 B09984.89;14498 B09984.90;14689 B09984\
    .91;15139 B09984.92;14739 B09984.78;15206 B09984.80;15466 B09984.82;15647 B09984.84"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03129 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-223843) 8388608, degreeTerms% "03129 1;03138 -\
    1;06782 -1;10717 -1;08081 -1;11542 -1;10652 -1;13981 -1;11496 -1;14341 -1;12974 -1;14867 -1;14\
    498 -1;15206 -1;14761 -1;15504 -1;15139 -1;15647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03138 B09984.68;06782 B09984.93;08081 B09984.86;10652 B09984.94;11496 B09984.88;10717 B09984.7\
    1;11542 B09984.72;13981 B09984.75;14341 B09984.76;12974 B09984.95;14498 B09984.90;14761 B09984\
    .96;15139 B09984.92;14867 B09984.79;15206 B09984.80;15504 B09984.83;15647 B09984.84"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03129 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2365971) 67108864, degreeTerms% "03129 1;0\
    3134 -1;08374 -1;11038 -1;10428 -1;13849 -1;10652 -1;13981 -1;11496 -1;14341 -1;11139 -1;1\
    1813 -1;14689 -1;15466 -1;14761 -1;15504 -1;15139 -1;15647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03134 B09984.68;08374 B09984.97;10428 B09984.87;10652 B09984.94;11496 B09984.88;11038 B09984.7\
    3;13849 B09984.74;13981 B09984.75;14341 B09984.76;11139 B09984.98;14689 B09984.91;14761 B09984\
    .96;15139 B09984.92;11813 B09984.81;15466 B09984.82;15504 B09984.83;15647 B09984.84"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03129 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-201859) 33554432, degreeTerms% "03129 1;03130 \
    -1;09115 -1;11222 -1;12838 -1;14739 -1;12974 -1;14867 -1;14498 -1;15206 -1;11139 -1;11813 -1;1\
    4689 -1;15466 -1;14761 -1;15504 -1;15139 -1;15647 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03130 B09984.68;09115 B09984.99;12838 B09984.89;12974 B09984.95;14498 B09984.90;11139 B09984.9\
    8;14689 B09984.91;14761 B09984.96;15139 B09984.92;11222 B09984.77;14739 B09984.78;14867 B09984\
    .79;15206 B09984.80;11813 B09984.81;15466 B09984.82;15504 B09984.83;15647 B09984.84"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10016


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08445 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2713893) 67108864, degreeTerms% "08445 1;08\
    451 -1;17715 -1;19184 -1;19196 -1;20876 -1;19253 -1;26262 -1;26278 -1;30388 -1;19287 -1;26\
    362 -1;26378 -1;30623 -1;20910 -1;30695 -1;30701 -1;36959 -1;32534 -1;32730 -1;32754 -1;33\
    854 -1;35038 -1;37196 -1;37203 -1;37540 -1;35080 -1;37385 -1;37392 -1;37599 -1;35815 -1;37\
    690 -1;37694 -1;37811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08451 B09984.33;17715 B09984.62;19184 B09984.2;19196 B09984.63;20876 B09984.4;19253 B09984.35;\
    26262 B09984.6;26278 B09984.37;30388 B09984.8;19287 B09984.51;26362 B09984.10;26378 B09984.53;\
    30623 B09984.12;20910 B09984.39;30695 B09984.14;30701 B09984.41;36959 B09984.16;32534 B09984.5\
    9;32730 B09984.18;32754 B09984.61;33854 B09984.20;35038 B09984.43;37196 B09984.22;37203 B09984\
    .45;37540 B09984.24;35080 B09984.55;37385 B09984.26;37392 B09984.57;37599 B09984.28;35815 B099\
    84.47;37690 B09984.104;37694 B09984.49;37811 B09984.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08445 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (676173) 67108864, degreeTerms% "08445 1;0845\
    0 -1;18477 -1;19184 -1;20371 -1;20876 -1;25818 -1;26262 -1;28932 -1;30388 -1;25900 -1;2636\
    2 -1;30476 -1;30623 -1;30560 -1;30695 -1;36904 -1;36959 -1;28666 -1;32730 -1;29925 -1;3385\
    4 -1;37108 -1;37196 -1;37503 -1;37540 -1;37307 -1;37385 -1;37568 -1;37599 -1;37639 -1;3769\
    0 -1;37746 -1;37811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08450 B09984.33;18477 B09984.1;19184 B09984.2;20371 B09984.3;20876 B09984.4;25818 B09984.5;262\
    62 B09984.6;28932 B09984.7;30388 B09984.8;25900 B09984.9;26362 B09984.10;30476 B09984.11;3062\
    3 B09984.12;30560 B09984.13;30695 B09984.14;36904 B09984.15;36959 B09984.16;28666 B09984.17;32\
    730 B09984.18;29925 B09984.19;33854 B09984.20;37108 B09984.64;37196 B09984.22;37503 B09984.65;\
    37540 B09984.24;37307 B09984.25;37385 B09984.26;37568 B09984.27;37599 B09984.28;37639 B09984.1\
    05;37690 B09984.104;37746 B09984.31;37811 B09984.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08445 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1634727) 67108864, degreeTerms% "08445 1;08\
    449 -1;18510 -1;19196 -1;20371 -1;20876 -1;25834 -1;26278 -1;28932 -1;30388 -1;25916 -1;26\
    378 -1;30476 -1;30623 -1;30573 -1;30701 -1;36904 -1;36959 -1;28695 -1;32754 -1;29925 -1;33\
    854 -1;37122 -1;37203 -1;37503 -1;37540 -1;37314 -1;37392 -1;37568 -1;37599 -1;37643 -1;37\
    694 -1;37746 -1;37811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08449 B09984.33;18510 B09984.66;19196 B09984.63;20371 B09984.3;20876 B09984.4;25834 B09984.36;\
    26278 B09984.37;28932 B09984.7;30388 B09984.8;25916 B09984.52;26378 B09984.53;30476 B09984.11;\
    30623 B09984.12;30573 B09984.40;30701 B09984.41;36904 B09984.15;36959 B09984.16;28695 B09984.6\
    0;32754 B09984.61;29925 B09984.19;33854 B09984.20;37122 B09984.102;37203 B09984.45;37503 B0998\
    4.65;37540 B09984.24;37314 B09984.56;37392 B09984.57;37568 B09984.27;37599 B09984.28;37643 B09\
    984.48;37694 B09984.49;37746 B09984.31;37811 B09984.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08445 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-772351) 8388608, degreeTerms% "08445 1;0844\
    8 -1;18852 -1;19253 -1;25818 -1;26262 -1;25834 -1;26278 -1;28932 -1;30388 -1;20847 -1;2091\
    0 -1;30560 -1;30695 -1;30573 -1;30701 -1;36904 -1;36959 -1;34920 -1;35038 -1;37108 -1;3719\
    6 -1;37122 -1;37203 -1;37503 -1;37540 -1;35716 -1;35815 -1;37639 -1;37690 -1;37643 -1;3769\
    4 -1;37746 -1;37811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08448 B09984.33;18852 B09984.67;19253 B09984.35;25818 B09984.5;26262 B09984.6;25834 B09984.36;\
    26278 B09984.37;28932 B09984.7;30388 B09984.8;20847 B09984.38;20910 B09984.39;30560 B09984.13;\
    30695 B09984.14;30573 B09984.40;30701 B09984.41;36904 B09984.15;36959 B09984.16;34920 B09984.1\
    03;35038 B09984.43;37108 B09984.64;37196 B09984.22;37122 B09984.102;37203 B09984.45;37503 B099\
    84.65;37540 B09984.24;35716 B09984.46;35815 B09984.47;37639 B09984.105;37690 B09984.104;37643 \
    B09984.48;37694 B09984.49;37746 B09984.31;37811 B09984.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08445 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1090145) 33554432, degreeTerms% "08445 1;08447 -\
    1;18880 -1;19287 -1;25900 -1;26362 -1;25916 -1;26378 -1;30476 -1;30623 -1;20847 -1;20910 -1;30\
    560 -1;30695 -1;30573 -1;30701 -1;36904 -1;36959 -1;34954 -1;35080 -1;37307 -1;37385 -1;37314 \
    -1;37392 -1;37568 -1;37599 -1;35716 -1;35815 -1;37639 -1;37690 -1;37643 -1;37694 -1;37746 -1;3\
    7811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08447 B09984.33;18880 B09984.50;19287 B09984.51;25900 B09984.9;26362 B09984.10;25916 B099\
      84.52;26378 B09984.53;30476 B09984.11;30623 B09984.12;20847 B09984.38;20910 B09984.39;30\
      560 B09984.13;30695 B09984.14;30573 B09984.40;30701 B09984.41;36904 B09984.15;36959 B099\
      84.16;34954 B09984.54;35080 B09984.55;37307 B09984.25;37385 B09984.26;37314 B09984.56;37\
      392 B09984.57;37568 B09984.27;37599 B09984.28;35716 B09984.46;35815 B09984.47;37639 B099\
      84.105;37690 B09984.104;37643 B09984.48;37694 B09984.49;37746 B09984.31;37811 B09984.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08445 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-401507) 16777216, degreeTerms% "08445 1;08446 -\
    1;28084 -1;32534 -1;28666 -1;32730 -1;28695 -1;32754 -1;29925 -1;33854 -1;34920 -1;35038 -1;37\
    108 -1;37196 -1;37122 -1;37203 -1;37503 -1;37540 -1;34954 -1;35080 -1;37307 -1;37385 -1;37314 \
    -1;37392 -1;37568 -1;37599 -1;35716 -1;35815 -1;37639 -1;37690 -1;37643 -1;37694 -1;37746 -1;3\
    7811 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08446 B09984.33;28084 B09984.58;32534 B09984.59;28666 B09984.17;32730 B09984.18;28695 B09984.6\
    0;32754 B09984.61;29925 B09984.19;33854 B09984.20;34920 B09984.103;35038 B09984.43;37108 B0998\
    4.64;37196 B09984.22;37122 B09984.102;37203 B09984.45;37503 B09984.65;37540 B09984.24;34954 B0\
    9984.54;35080 B09984.55;37307 B09984.25;37385 B09984.26;37314 B09984.56;37392 B09984.57;37568 \
    B09984.27;37599 B09984.28;35716 B09984.46;35815 B09984.47;37639 B09984.105;37690 B09984.104;37\
    643 B09984.48;37694 B09984.49;37746 B09984.31;37811 B09984.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03150 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1107151) 33554432, degreeTerms% "03150 1;03152 \
    -1;08457 -1;10521 -2;11549 -1;11006 -1;13856 -2;14347 -1;11255 -1;14849 -2;15212 -1;11797 -1;1\
    5469 -2;15654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03152 B09984.68;08457 B09984.69;10521 B09984.70;10521 B09984.71;11549 B09984.72;11006 B09984.7\
    3;13856 B09984.74;13856 B09984.75;14347 B09984.76;11255 B09984.77;14849 B09984.78;14849 B09984\
    .79;15212 B09984.80;11797 B09984.81;15469 B09984.106;15469 B09984.83;15654 B09984.84"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03150 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-814491) 67108864, degreeTerms% "03150 1;03159 -\
    1;06685 -1;10521 -1;08087 -1;11549 -1;10442 -1;13856 -1;11502 -1;14347 -1;12910 -1;14849 -1;14\
    508 -1;15212 -1;14690 -1;15469 -1;15153 -1;15654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03159 B09984.107;06685 B09984.85;08087 B09984.86;10442 B09984.87;11502 B09984.88;10521 B09984.\
    70;11549 B09984.72;13856 B09984.74;14347 B09984.76;12910 B09984.89;14508 B09984.90;14690 B0998\
    4.108;15153 B09984.92;14849 B09984.78;15212 B09984.80;15469 B09984.106;15654 B09984.84"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-814491) 67108864, degreeTerms% "03150 1;03159 -\
    1;06685 -1;10521 -1;08087 -1;11549 -1;10442 -1;13856 -1;11502 -1;14347 -1;12910 -1;14849 -1;14\
    508 -1;15212 -1;14690 -1;15469 -1;15153 -1;15654 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03150 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1010379) 67108864, degreeTerms% "03150 1;03155 -\
    1;08347 -1;11006 -1;10442 -2;13856 -2;11502 -1;14347 -1;11125 -1;11797 -1;14690 -2;15469 -2;15\
    153 -1;15654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03155 B09984.68;08347 B09984.97;10442 B09984.87;10442 B09984.94;11502 B09984.88;11006 B09984.7\
    3;13856 B09984.74;13856 B09984.75;14347 B09984.76;11125 B09984.98;14690 B09984.108;14690 B0998\
    4.96;15153 B09984.92;11797 B09984.81;15469 B09984.106;15469 B09984.83;15654 B09984.84"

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

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03150 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (16911) 16777216, degreeTerms% "03150 1;0315\
    1 -1;09164 -1;11255 -1;12910 -2;14849 -2;14508 -1;15212 -1;11125 -1;11797 -1;14690 -2;1546\
    9 -2;15153 -1;15654 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03151 B09984.68;09164 B09984.99;12910 B09984.89;12910 B09984.95;14508 B09984.90;11125 B09984.9\
    8;14690 B09984.108;14690 B09984.96;15153 B09984.92;11255 B09984.77;14849 B09984.78;14849 B0998\
    4.79;15212 B09984.80;11797 B09984.81;15469 B09984.106;15469 B09984.83;15654 B09984.84"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08452 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1458893) 67108864, degreeTerms% "08452 1;0\
    8457 -1;17716 -1;19186 -2;20877 -1;19251 -1;26264 -2;30389 -1;19292 -1;26371 -2;30628 -1;2\
    0909 -1;30694 -2;36960 -1;32535 -1;32732 -2;33855 -1;35037 -1;37197 -2;37541 -1;35084 -1;3\
    7390 -2;37600 -1;35813 -1;37690 -2;37812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08457 B09984.33;17716 B09984.62;19186 B09984.2;19186 B09984.63;20877 B09984.4;19251 B09984.35;\
    26264 B09984.6;26264 B09984.37;30389 B09984.8;19292 B09984.51;26371 B09984.10;26371 B09984.53;\
    30628 B09984.12;20909 B09984.39;30694 B09984.14;30694 B09984.41;36960 B09984.16;32535 B09984.5\
    9;32732 B09984.18;32732 B09984.61;33855 B09984.20;35037 B09984.43;37197 B09984.22;37197 B09984\
    .45;37541 B09984.24;35084 B09984.55;37390 B09984.26;37390 B09984.57;37600 B09984.100;35813 B09\
    984.47;37690 B09984.30;37690 B09984.49;37812 B09984.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08452 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-29245) 67108864, degreeTerms% "08452 1;08456 -\
    1;18482 -1;19186 -1;20372 -1;20877 -1;25820 -1;26264 -1;28933 -1;30389 -1;25909 -1;26371 -1;30\
    482 -1;30628 -1;30559 -1;30694 -1;36905 -1;36960 -1;28668 -1;32732 -1;29926 -1;33855 -1;37109 \
    -1;37197 -1;37504 -1;37541 -1;37312 -1;37390 -1;37569 -1;37600 -1;37639 -1;37690 -1;37747 -1;3\
    7812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08456 B09984.0;18482 B09984.1;19186 B09984.2;20372 B09984.3;20877 B09984.4;25820 B09984.5;2626\
    4 B09984.6;28933 B09984.7;30389 B09984.8;25909 B09984.9;26371 B09984.10;30482 B09984.11;30628 \
    B09984.12;30559 B09984.13;30694 B09984.14;36905 B09984.15;36960 B09984.16;28668 B09984.17;3273\
    2 B09984.18;29926 B09984.19;33855 B09984.20;37109 B09984.64;37197 B09984.22;37504 B09984.65;37\
    541 B09984.24;37312 B09984.25;37390 B09984.26;37569 B09984.101;37600 B09984.100;37639 B09984.2\
    9;37690 B09984.30;37747 B09984.31;37812 B09984.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-29245) 67108864, degreeTerms% "08452 1;08456 -\
    1;18482 -1;19186 -1;20372 -1;20877 -1;25820 -1;26264 -1;28933 -1;30389 -1;25909 -1;26371 -1;30\
    482 -1;30628 -1;30559 -1;30694 -1;36905 -1;36960 -1;28668 -1;32732 -1;29926 -1;33855 -1;37109 \
    -1;37197 -1;37504 -1;37541 -1;37312 -1;37390 -1;37569 -1;37600 -1;37639 -1;37690 -1;37747 -1;3\
    7812 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08452 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-309575) 16777216, degreeTerms% "08452 1;08455 \
    -1;18847 -1;19251 -1;25820 -2;26264 -2;28933 -1;30389 -1;20845 -1;20909 -1;30559 -2;30694 -2;3\
    6905 -1;36960 -1;34917 -1;35037 -1;37109 -2;37197 -2;37504 -1;37541 -1;35714 -1;35813 -1;3763\
    9 -2;37690 -2;37747 -1;37812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08455 B09984.33;18847 B09984.67;19251 B09984.35;25820 B09984.5;26264 B09984.6;25820 B09984.36;\
    26264 B09984.37;28933 B09984.7;30389 B09984.8;20845 B09984.38;20909 B09984.39;30559 B09984.13;\
    30694 B09984.14;30559 B09984.40;30694 B09984.41;36905 B09984.15;36960 B09984.16;34917 B09984.1\
    03;35037 B09984.43;37109 B09984.64;37197 B09984.22;37109 B09984.102;37197 B09984.45;37504 B099\
    84.65;37541 B09984.24;35714 B09984.46;35813 B09984.47;37639 B09984.29;37690 B09984.30;37639 B0\
    9984.48;37690 B09984.49;37747 B09984.31;37812 B09984.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08452 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-90109) 4194304, degreeTerms% "08452 1;0845\
    4 -1;18885 -1;19292 -1;25909 -2;26371 -2;30482 -1;30628 -1;20845 -1;20909 -1;30559 -2;3069\
    4 -2;36905 -1;36960 -1;34958 -1;35084 -1;37312 -2;37390 -2;37569 -1;37600 -1;35714 -1;3581\
    3 -1;37639 -2;37690 -2;37747 -1;37812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08454 B09984.33;18885 B09984.50;19292 B09984.51;25909 B09984.9;26371 B09984.10;25909 B099\
      84.52;26371 B09984.53;30482 B09984.11;30628 B09984.12;20845 B09984.38;20909 B09984.39;30\
      559 B09984.13;30694 B09984.14;30559 B09984.40;30694 B09984.41;36905 B09984.15;36960 B099\
      84.16;34958 B09984.54;35084 B09984.55;37312 B09984.25;37390 B09984.26;37312 B09984.56;37\
      390 B09984.57;37569 B09984.101;37600 B09984.100;35714 B09984.46;35813 B09984.47;37639 B0\
      9984.29;37690 B09984.30;37639 B09984.48;37690 B09984.49;37747 B09984.31;37812 B09984.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10032


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08452 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-936633) 33554432, degreeTerms% "08452 1;08453 -\
    1;28085 -1;32535 -1;28668 -2;32732 -2;29926 -1;33855 -1;34917 -1;35037 -1;37109 -2;37197 -2;37\
    504 -1;37541 -1;34958 -1;35084 -1;37312 -2;37390 -2;37569 -1;37600 -1;35714 -1;35813 -1;37639 \
    -2;37690 -2;37747 -1;37812 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08453 B09984.33;28085 B09984.58;32535 B09984.59;28668 B09984.17;32732 B09984.18;28668 B09984.6\
    0;32732 B09984.61;29926 B09984.19;33855 B09984.20;34917 B09984.103;35037 B09984.43;37109 B0998\
    4.64;37197 B09984.22;37109 B09984.102;37197 B09984.45;37504 B09984.65;37541 B09984.24;34958 B0\
    9984.54;35084 B09984.55;37312 B09984.25;37390 B09984.26;37312 B09984.56;37390 B09984.57;37569 \
    B09984.101;37600 B09984.100;35714 B09984.46;35813 B09984.47;37639 B09984.29;37690 B09984.30;37\
    639 B09984.48;37690 B09984.49;37747 B09984.31;37812 B09984.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03179 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2782313) 67108864, degreeTerms% "03179 1;03181 \
    -1;08464 -1;10528 -1;10570 -1;11560 -1;11045 -1;13870 -1;13942 -1;14357 -1;11229 -1;14842 -1;1\
    4771 -1;15217 -1;11820 -1;15483 -1;15498 -1;15665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03181 B09984.68;08464 B09984.69;10528 B09984.70;10570 B09984.71;11560 B09984.72;11045 B09984.7\
    3;13870 B09984.74;13942 B09984.75;14357 B09984.76;11229 B09984.109;14842 B09984.78;14771 B0998\
    4.79;15217 B09984.80;11820 B09984.81;15483 B09984.82;15498 B09984.110;15665 B09984.84"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03179 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-115493) 8388608, degreeTerms% "03179 1;0319\
    3 -1;06699 -1;10528 -1;08097 -1;11560 -1;10470 -1;13870 -1;11514 -1;14357 -1;12896 -1;1484\
    2 -1;14513 -1;15217 -1;14710 -1;15483 -1;15163 -1;15665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03193 B09984.68;06699 B09984.85;08097 B09984.86;10470 B09984.87;11514 B09984.88;10528 B09984.7\
    0;11560 B09984.72;13870 B09984.74;14357 B09984.76;12896 B09984.89;14513 B09984.90;14710 B09984\
    .91;15163 B09984.92;14842 B09984.78;15217 B09984.80;15483 B09984.82;15665 B09984.84"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03179 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-534863) 33554432, degreeTerms% "03179 1;03188 -\
    1;06725 -1;10570 -1;08097 -1;11560 -1;10547 -1;13942 -1;11514 -1;14357 -1;12863 -1;14771 -1;14\
    513 -1;15217 -1;14742 -1;15498 -1;15163 -1;15665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03188 B09984.68;06725 B09984.93;08097 B09984.86;10547 B09984.94;11514 B09984.88;10570 B09984.7\
    1;11560 B09984.72;13942 B09984.75;14357 B09984.76;12863 B09984.95;14513 B09984.90;14742 B09984\
    .111;15163 B09984.92;14771 B09984.79;15217 B09984.80;15498 B09984.110;15665 B09984.84"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03179 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4750203) 67108864, degreeTerms% "03179 1;03184 \
    -1;08388 -1;11045 -1;10470 -1;13870 -1;10547 -1;13942 -1;11514 -1;14357 -1;11146 -1;11820 -1;1\
    4710 -1;15483 -1;14742 -1;15498 -1;15163 -1;15665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03184 B09984.68;08388 B09984.97;10470 B09984.87;10547 B09984.94;11514 B09984.88;11045 B09984.7\
    3;13870 B09984.74;13942 B09984.75;14357 B09984.76;11146 B09984.98;14710 B09984.91;14742 B09984\
    .111;15163 B09984.92;11820 B09984.81;15483 B09984.82;15498 B09984.110;15665 B09984.84"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03179 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (9841) 8388608, degreeTerms% "03179 1;03180 -1;09\
    122 -1;11229 -1;12896 -1;14842 -1;12863 -1;14771 -1;14513 -1;15217 -1;11146 -1;11820 -1;14710 \
    -1;15483 -1;14742 -1;15498 -1;15163 -1;15665 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03180 B09984.68;09122 B09984.112;12896 B09984.89;12863 B09984.95;14513 B09984.90;11146 B09984.\
    98;14710 B09984.91;14742 B09984.111;15163 B09984.92;11229 B09984.109;14842 B09984.78;14771 B09\
    984.79;15217 B09984.80;11820 B09984.81;15483 B09984.82;15498 B09984.110;15665 B09984.84"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08458 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2194451) 33554432, degreeTerms% "08458 1;08\
    464 -1;17717 -1;19187 -1;19190 -1;20879 -1;19254 -1;26266 -1;26269 -1;30391 -1;19288 -1;26\
    369 -1;26366 -1;30625 -1;20911 -1;30697 -1;30700 -1;36961 -1;32536 -1;32733 -1;32740 -1;33\
    856 -1;35039 -1;37198 -1;37200 -1;37542 -1;35081 -1;37389 -1;37387 -1;37601 -1;35816 -1;37\
    691 -1;37693 -1;37813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08464 B09984.33;17717 B09984.62;19187 B09984.2;19190 B09984.63;20879 B09984.4;19254 B0998\
      4.35;26266 B09984.6;26269 B09984.37;30391 B09984.8;19288 B09984.113;26369 B09984.10;2636\
      6 B09984.53;30625 B09984.114;20911 B09984.39;30697 B09984.14;30700 B09984.41;36961 B0998\
      4.16;32536 B09984.59;32733 B09984.18;32740 B09984.61;33856 B09984.20;35039 B09984.43;371\
      98 B09984.22;37200 B09984.45;37542 B09984.24;35081 B09984.115;37389 B09984.26;37387 B099\
      84.57;37601 B09984.116;35816 B09984.47;37691 B09984.30;37693 B09984.49;37813 B09984.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08458 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1163175) 67108864, degreeTerms% "08458 1;08463 -\
    1;18483 -1;19187 -1;20373 -1;20879 -1;25822 -1;26266 -1;28935 -1;30391 -1;25907 -1;26369 -1;30\
    479 -1;30625 -1;30562 -1;30697 -1;36906 -1;36961 -1;28669 -1;32733 -1;29927 -1;33856 -1;37110 \
    -1;37198 -1;37505 -1;37542 -1;37311 -1;37389 -1;37570 -1;37601 -1;37640 -1;37691 -1;37748 -1;3\
    7813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08463 B09984.33;18483 B09984.1;19187 B09984.2;20373 B09984.3;20879 B09984.4;25822 B09984.\
      5;26266 B09984.6;28935 B09984.7;30391 B09984.8;25907 B09984.9;26369 B09984.10;30479 B099\
      84.117;30625 B09984.114;30562 B09984.13;30697 B09984.14;36906 B09984.15;36961 B09984.16;\
      28669 B09984.17;32733 B09984.18;29927 B09984.19;33856 B09984.20;37110 B09984.64;37198 B0\
      9984.22;37505 B09984.65;37542 B09984.24;37311 B09984.25;37389 B09984.26;37570 B09984.118\
      \x3b37601 B09984.116;37640 B09984.29;37691 B09984.30;37748 B09984.31;37813 B09984.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08458 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2307327) 67108864, degreeTerms% "08458 1;08\
    462 -1;18489 -1;19190 -1;20373 -1;20879 -1;25825 -1;26269 -1;28935 -1;30391 -1;25904 -1;26\
    366 -1;30479 -1;30625 -1;30571 -1;30700 -1;36906 -1;36961 -1;28683 -1;32740 -1;29927 -1;33\
    856 -1;37116 -1;37200 -1;37505 -1;37542 -1;37309 -1;37387 -1;37570 -1;37601 -1;37642 -1;37\
    693 -1;37748 -1;37813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08462 B09984.33;18489 B09984.66;19190 B09984.63;20373 B09984.3;20879 B09984.4;25825 B0998\
      4.36;26269 B09984.37;28935 B09984.7;30391 B09984.8;25904 B09984.52;26366 B09984.53;3047\
      9 B09984.117;30625 B09984.114;30571 B09984.40;30700 B09984.41;36906 B09984.15;36961 B099\
      84.16;28683 B09984.60;32740 B09984.61;29927 B09984.19;33856 B09984.20;37116 B09984.102;3\
      7200 B09984.45;37505 B09984.65;37542 B09984.24;37309 B09984.56;37387 B09984.57;37570 B09\
      984.118;37601 B09984.116;37642 B09984.48;37693 B09984.49;37748 B09984.31;37813 B09984.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08458 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-7957375) 67108864, degreeTerms% "08458 1;08\
    461 -1;18853 -1;19254 -1;25822 -1;26266 -1;25825 -1;26269 -1;28935 -1;30391 -1;20848 -1;20\
    911 -1;30562 -1;30697 -1;30571 -1;30700 -1;36906 -1;36961 -1;34921 -1;35039 -1;37110 -1;37\
    198 -1;37116 -1;37200 -1;37505 -1;37542 -1;35717 -1;35816 -1;37640 -1;37691 -1;37642 -1;37\
    693 -1;37748 -1;37813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08461 B09984.33;18853 B09984.67;19254 B09984.35;25822 B09984.5;26266 B09984.6;25825 B09984.36;\
    26269 B09984.37;28935 B09984.7;30391 B09984.8;20848 B09984.38;20911 B09984.39;30562 B09984.13;\
    30697 B09984.14;30571 B09984.40;30700 B09984.41;36906 B09984.15;36961 B09984.16;34921 B09984.1\
    03;35039 B09984.43;37110 B09984.64;37198 B09984.22;37116 B09984.102;37200 B09984.45;37505 B099\
    84.65;37542 B09984.24;35717 B09984.46;35816 B09984.47;37640 B09984.29;37691 B09984.30;37642 B0\
    9984.48;37693 B09984.49;37748 B09984.31;37813 B09984.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08458 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (125139) 16777216, degreeTerms% "08458 1;08460 -\
    1;18881 -1;19288 -1;25907 -1;26369 -1;25904 -1;26366 -1;30479 -1;30625 -1;20848 -1;20911 -1;30\
    562 -1;30697 -1;30571 -1;30700 -1;36906 -1;36961 -1;34955 -1;35081 -1;37311 -1;37389 -1;37309 \
    -1;37387 -1;37570 -1;37601 -1;35717 -1;35816 -1;37640 -1;37691 -1;37642 -1;37693 -1;37748 -1;3\
    7813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08460 B09984.33;18881 B09984.119;19288 B09984.113;25907 B09984.9;26369 B09984.10;25904 B0\
      9984.52;26366 B09984.53;30479 B09984.117;30625 B09984.114;20848 B09984.38;20911 B09984.3\
      9;30562 B09984.13;30697 B09984.14;30571 B09984.40;30700 B09984.41;36906 B09984.15;36961 \
      B09984.16;34955 B09984.120;35081 B09984.115;37311 B09984.25;37389 B09984.26;37309 B09984\
      .56;37387 B09984.57;37570 B09984.118;37601 B09984.116;35717 B09984.46;35816 B09984.47;37\
      640 B09984.29;37691 B09984.30;37642 B09984.48;37693 B09984.49;37748 B09984.31;37813 B099\
      84.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08458 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-996025) 16777216, degreeTerms% "08458 1;08\
    459 -1;28086 -1;32536 -1;28669 -1;32733 -1;28683 -1;32740 -1;29927 -1;33856 -1;34921 -1;35\
    039 -1;37110 -1;37198 -1;37116 -1;37200 -1;37505 -1;37542 -1;34955 -1;35081 -1;37311 -1;37\
    389 -1;37309 -1;37387 -1;37570 -1;37601 -1;35717 -1;35816 -1;37640 -1;37691 -1;37642 -1;37\
    693 -1;37748 -1;37813 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08459 B09984.33;28086 B09984.58;32536 B09984.59;28669 B09984.17;32733 B09984.18;28683 B09984.6\
    0;32740 B09984.61;29927 B09984.19;33856 B09984.20;34921 B09984.103;35039 B09984.43;37110 B0998\
    4.64;37198 B09984.22;37116 B09984.102;37200 B09984.45;37505 B09984.65;37542 B09984.24;34955 B0\
    9984.120;35081 B09984.115;37311 B09984.25;37389 B09984.26;37309 B09984.56;37387 B09984.57;3757\
    0 B09984.118;37601 B09984.116;35717 B09984.46;35816 B09984.47;37640 B09984.29;37691 B09984.30;\
    37642 B09984.48;37693 B09984.49;37748 B09984.31;37813 B09984.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03221 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1513381) 33554432, degreeTerms% "03221 1;0\
    3223 -1;08471 -1;10535 -1;10724 -1;11580 -1;11070 -1;13936 -1;14009 -1;14376 -1;11202 -1;1\
    4725 -1;14861 -1;15201 -1;11826 -1;15487 -1;15508 -1;15679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03223 B09984.68;08471 B09984.69;10535 B09984.70;10724 B09984.71;11580 B09984.72;11070 B09984.7\
    3;13936 B09984.74;14009 B09984.75;14376 B09984.76;11202 B09984.77;14725 B09984.78;14861 B09984\
    .79;15201 B09984.121;11826 B09984.81;15487 B09984.82;15508 B09984.110;15679 B09984.84"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03221 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-578347) 33554432, degreeTerms% "03221 1;03231 \
    -1;06713 -1;10535 -1;08110 -1;11580 -1;10533 -1;13936 -1;11579 -1;14376 -1;12832 -1;14725 -1;1\
    4493 -1;15201 -1;14721 -1;15487 -1;15198 -1;15679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03231 B09984.68;06713 B09984.85;08110 B09984.86;10533 B09984.87;11579 B09984.88;10535 B09984.7\
    0;11580 B09984.72;13936 B09984.74;14376 B09984.76;12832 B09984.89;14493 B09984.122;14721 B0998\
    4.91;15198 B09984.92;14725 B09984.78;15201 B09984.121;15487 B09984.82;15679 B09984.84"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03221 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2612927) 67108864, degreeTerms% "03221 1;0\
    3227 -1;06796 -1;10724 -1;08110 -1;11580 -1;10722 -1;14009 -1;11579 -1;14376 -1;12962 -1;1\
    4861 -1;14493 -1;15201 -1;14859 -1;15508 -1;15198 -1;15679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03227 B09984.68;06796 B09984.93;08110 B09984.86;10722 B09984.94;11579 B09984.88;10724 B09984.7\
    1;11580 B09984.72;14009 B09984.75;14376 B09984.76;12962 B09984.95;14493 B09984.122;14859 B0998\
    4.111;15198 B09984.92;14861 B09984.79;15201 B09984.121;15508 B09984.110;15679 B09984.84"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03221 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3580461) 67108864, degreeTerms% "03221 1;0\
    3224 -1;08468 -1;11070 -1;10533 -1;13936 -1;10722 -1;14009 -1;11579 -1;14376 -1;11200 -1;1\
    1826 -1;14721 -1;15487 -1;14859 -1;15508 -1;15198 -1;15679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03224 B09984.68;08468 B09984.97;10533 B09984.87;10722 B09984.94;11579 B09984.88;11070 B09984.7\
    3;13936 B09984.74;14009 B09984.75;14376 B09984.76;11200 B09984.98;14721 B09984.91;14859 B09984\
    .111;15198 B09984.92;11826 B09984.81;15487 B09984.82;15508 B09984.110;15679 B09984.84"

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

end EN.Certificate.ReplayDegreeRows.Rows10032
end
end

/- ENReplay.Batches.Degree.B0157 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10048


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03221 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3001729) 67108864, degreeTerms% "03221 1;03222 \
    -1;09092 -1;11202 -1;12832 -1;14725 -1;12962 -1;14861 -1;14493 -1;15201 -1;11200 -1;11826 -1;1\
    4721 -1;15487 -1;14859 -1;15508 -1;15198 -1;15679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03222 B09984.68;09092 B09984.99;12832 B09984.89;12962 B09984.95;14493 B09984.122;11200 B09984.\
    98;14721 B09984.91;14859 B09984.111;15198 B09984.92;11202 B09984.77;14725 B09984.78;14861 B099\
    84.79;15201 B09984.121;11826 B09984.81;15487 B09984.82;15508 B09984.110;15679 B09984.84"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1217119) 33554432, degreeTerms% "08465 1;08471 -\
    1;17718 -1;19188 -1;19197 -1;20880 -1;19257 -1;26267 -1;26281 -1;30393 -1;19284 -1;26361 -1;26\
    376 -1;30622 -1;20912 -1;30703 -1;30707 -1;36962 -1;32540 -1;32738 -1;32759 -1;33861 -1;35041 \
    -1;37199 -1;37204 -1;37543 -1;35078 -1;37384 -1;37391 -1;37598 -1;35821 -1;37692 -1;37695 -1;3\
    7814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08471 B09984.33;17718 B09984.62;19188 B09984.2;19197 B09984.63;20880 B09984.4;19257 B09984.35;\
    26267 B09984.6;26281 B09984.37;30393 B09984.8;19284 B09984.51;26361 B09984.10;26376 B09984.53;\
    30622 B09984.12;20912 B09984.39;30703 B09984.14;30707 B09984.41;36962 B09984.16;32540 B09984.5\
    9;32738 B09984.18;32759 B09984.61;33861 B09984.20;35041 B09984.43;37199 B09984.22;37204 B09984\
    .45;37543 B09984.24;35078 B09984.55;37384 B09984.26;37391 B09984.57;37598 B09984.28;35821 B099\
    84.47;37692 B09984.104;37695 B09984.49;37814 B09984.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-223415) 33554432, degreeTerms% "08465 1;08470 -\
    1;18484 -1;19188 -1;20376 -1;20880 -1;25823 -1;26267 -1;28946 -1;30393 -1;25899 -1;26361 -1;30\
    474 -1;30622 -1;30575 -1;30703 -1;36907 -1;36962 -1;28681 -1;32738 -1;29931 -1;33861 -1;37115 \
    -1;37199 -1;37508 -1;37543 -1;37306 -1;37384 -1;37567 -1;37598 -1;37641 -1;37692 -1;37749 -1;3\
    7814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08470 B09984.33;18484 B09984.1;19188 B09984.2;20376 B09984.3;20880 B09984.4;25823 B09984.5;262\
    67 B09984.6;28946 B09984.7;30393 B09984.8;25899 B09984.9;26361 B09984.10;30474 B09984.11;3062\
    2 B09984.12;30575 B09984.13;30703 B09984.14;36907 B09984.15;36962 B09984.16;28681 B09984.17;32\
    738 B09984.18;29931 B09984.19;33861 B09984.20;37115 B09984.64;37199 B09984.22;37508 B09984.65;\
    37543 B09984.24;37306 B09984.25;37384 B09984.26;37567 B09984.27;37598 B09984.28;37641 B09984.1\
    05;37692 B09984.104;37749 B09984.31;37814 B09984.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (717077) 67108864, degreeTerms% "08465 1;0846\
    9 -1;18511 -1;19197 -1;20376 -1;20880 -1;25837 -1;26281 -1;28946 -1;30393 -1;25914 -1;2637\
    6 -1;30474 -1;30622 -1;30582 -1;30707 -1;36907 -1;36962 -1;28699 -1;32759 -1;29931 -1;3386\
    1 -1;37125 -1;37204 -1;37508 -1;37543 -1;37313 -1;37391 -1;37567 -1;37598 -1;37644 -1;3769\
    5 -1;37749 -1;37814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08469 B09984.33;18511 B09984.66;19197 B09984.63;20376 B09984.3;20880 B09984.4;25837 B09984.36;\
    26281 B09984.37;28946 B09984.7;30393 B09984.8;25914 B09984.52;26376 B09984.53;30474 B09984.11;\
    30622 B09984.12;30582 B09984.40;30707 B09984.41;36907 B09984.15;36962 B09984.16;28699 B09984.6\
    0;32759 B09984.61;29931 B09984.19;33861 B09984.20;37125 B09984.102;37204 B09984.45;37508 B0998\
    4.65;37543 B09984.24;37313 B09984.56;37391 B09984.57;37567 B09984.27;37598 B09984.28;37644 B09\
    984.48;37695 B09984.49;37749 B09984.31;37814 B09984.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1916847) 33554432, degreeTerms% "08465 1;08\
    468 -1;18857 -1;19257 -1;25823 -1;26267 -1;25837 -1;26281 -1;28946 -1;30393 -1;20853 -1;20\
    912 -1;30575 -1;30703 -1;30582 -1;30707 -1;36907 -1;36962 -1;34923 -1;35041 -1;37115 -1;37\
    199 -1;37125 -1;37204 -1;37508 -1;37543 -1;35722 -1;35821 -1;37641 -1;37692 -1;37644 -1;37\
    695 -1;37749 -1;37814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08468 B09984.33;18857 B09984.34;19257 B09984.35;25823 B09984.5;26267 B09984.6;25837 B09984.36;\
    26281 B09984.37;28946 B09984.7;30393 B09984.8;20853 B09984.38;20912 B09984.39;30575 B09984.13;\
    30703 B09984.14;30582 B09984.40;30707 B09984.41;36907 B09984.15;36962 B09984.16;34923 B09984.4\
    2;35041 B09984.43;37115 B09984.64;37199 B09984.22;37125 B09984.102;37204 B09984.45;37508 B0998\
    4.65;37543 B09984.24;35722 B09984.46;35821 B09984.47;37641 B09984.105;37692 B09984.104;37644 B\
    09984.48;37695 B09984.49;37749 B09984.31;37814 B09984.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (4171371) 67108864, degreeTerms% "08465 1;08467 -\
    1;18877 -1;19284 -1;25899 -1;26361 -1;25914 -1;26376 -1;30474 -1;30622 -1;20853 -1;20912 -1;30\
    575 -1;30703 -1;30582 -1;30707 -1;36907 -1;36962 -1;34952 -1;35078 -1;37306 -1;37384 -1;37313 \
    -1;37391 -1;37567 -1;37598 -1;35722 -1;35821 -1;37641 -1;37692 -1;37644 -1;37695 -1;37749 -1;3\
    7814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08467 B09984.33;18877 B09984.50;19284 B09984.51;25899 B09984.9;26361 B09984.10;25914 B099\
      84.52;26376 B09984.53;30474 B09984.11;30622 B09984.12;20853 B09984.38;20912 B09984.39;30\
      575 B09984.13;30703 B09984.14;30582 B09984.40;30707 B09984.41;36907 B09984.15;36962 B099\
      84.16;34952 B09984.54;35078 B09984.55;37306 B09984.25;37384 B09984.26;37313 B09984.56;37\
      391 B09984.57;37567 B09984.27;37598 B09984.28;35722 B09984.46;35821 B09984.47;37641 B099\
      84.105;37692 B09984.104;37644 B09984.48;37695 B09984.49;37749 B09984.31;37814 B09984.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (312163) 8388608, degreeTerms% "08465 1;0846\
    6 -1;28090 -1;32540 -1;28681 -1;32738 -1;28699 -1;32759 -1;29931 -1;33861 -1;34923 -1;3504\
    1 -1;37115 -1;37199 -1;37125 -1;37204 -1;37508 -1;37543 -1;34952 -1;35078 -1;37306 -1;3738\
    4 -1;37313 -1;37391 -1;37567 -1;37598 -1;35722 -1;35821 -1;37641 -1;37692 -1;37644 -1;3769\
    5 -1;37749 -1;37814 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08466 B09984.33;28090 B09984.58;32540 B09984.59;28681 B09984.17;32738 B09984.18;28699 B09984.6\
    0;32759 B09984.61;29931 B09984.19;33861 B09984.20;34923 B09984.42;35041 B09984.43;37115 B09984\
    .64;37199 B09984.22;37125 B09984.102;37204 B09984.45;37508 B09984.65;37543 B09984.24;34952 B09\
    984.54;35078 B09984.55;37306 B09984.25;37384 B09984.26;37313 B09984.56;37391 B09984.57;37567 B\
    09984.27;37598 B09984.28;35722 B09984.46;35821 B09984.47;37641 B09984.105;37692 B09984.104;376\
    44 B09984.48;37695 B09984.49;37749 B09984.31;37814 B09984.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03237 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1831671) 67108864, degreeTerms% "03237 1;03239 \
    -1;08477 -1;10577 -2;11586 -1;11075 -1;13949 -2;14381 -1;11208 -1;14764 -2;15213 -1;11831 -1;1\
    5502 -2;15685 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03239 B09984.68;08477 B09984.69;10577 B09984.70;10577 B09984.71;11586 B09984.72;11075 B09984.7\
    3;13949 B09984.74;13949 B09984.75;14381 B09984.76;11208 B09984.77;14764 B09984.78;14764 B09984\
    .79;15213 B09984.121;11831 B09984.81;15502 B09984.82;15502 B09984.110;15685 B09984.84"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03237 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-817887) 33554432, degreeTerms% "03237 1;03243 -\
    1;06732 -1;10577 -1;08121 -1;11586 -1;10575 -1;13949 -1;11585 -1;14381 -1;12851 -1;14764 -1;14\
    509 -1;15213 -1;14760 -1;15502 -1;15210 -1;15685 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03243 B09984.107;06732 B09984.85;08121 B09984.86;10575 B09984.87;11585 B09984.88;10577 B09984.\
    70;11586 B09984.72;13949 B09984.74;14381 B09984.76;12851 B09984.89;14509 B09984.122;14760 B099\
    84.91;15210 B09984.92;14764 B09984.78;15213 B09984.121;15502 B09984.82;15685 B09984.84"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-817887) 33554432, degreeTerms% "03237 1;03243 -\
    1;06732 -1;10577 -1;08121 -1;11586 -1;10575 -1;13949 -1;11585 -1;14381 -1;12851 -1;14764 -1;14\
    509 -1;15213 -1;14760 -1;15502 -1;15210 -1;15685 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03237 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1827959) 33554432, degreeTerms% "03237 1;0\
    3240 -1;08475 -1;11075 -1;10575 -2;13949 -2;11585 -1;14381 -1;11206 -1;11831 -1;14760 -2;1\
    5502 -2;15210 -1;15685 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03240 B09984.68;08475 B09984.97;10575 B09984.87;10575 B09984.94;11585 B09984.88;11075 B09984.7\
    3;13949 B09984.74;13949 B09984.75;14381 B09984.76;11206 B09984.98;14760 B09984.91;14760 B09984\
    .111;15210 B09984.92;11831 B09984.81;15502 B09984.82;15502 B09984.110;15685 B09984.84"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03237 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1108521) 67108864, degreeTerms% "03237 1;0\
    3238 -1;09097 -1;11208 -1;12851 -2;14764 -2;14509 -1;15213 -1;11206 -1;11831 -1;14760 -2;1\
    5502 -2;15210 -1;15685 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03238 B09984.68;09097 B09984.99;12851 B09984.89;12851 B09984.95;14509 B09984.122;11206 B09984.\
    98;14760 B09984.91;14760 B09984.111;15210 B09984.92;11208 B09984.77;14764 B09984.78;14764 B099\
    84.79;15213 B09984.121;11831 B09984.81;15502 B09984.82;15502 B09984.110;15685 B09984.84"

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
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-596673) 16777216, degreeTerms% "08472 1;08477 \
    -1;17719 -1;19191 -2;20881 -1;19258 -1;26271 -2;30394 -1;19285 -1;26364 -2;30624 -1;20913 -1;3\
    0705 -2;36963 -1;32541 -1;32741 -2;33862 -1;35042 -1;37201 -2;37544 -1;35079 -1;37386 -2;3760\
    0 -1;35822 -1;37694 -2;37815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08477 B09984.33;17719 B09984.62;19191 B09984.2;19191 B09984.63;20881 B09984.4;19258 B09984.35;\
    26271 B09984.6;26271 B09984.37;30394 B09984.8;19285 B09984.51;26364 B09984.10;26364 B09984.53;\
    30624 B09984.12;20913 B09984.39;30705 B09984.14;30705 B09984.41;36963 B09984.16;32541 B09984.5\
    9;32741 B09984.18;32741 B09984.61;33862 B09984.20;35042 B09984.43;37201 B09984.22;37201 B09984\
    .45;37544 B09984.24;35079 B09984.55;37386 B09984.26;37386 B09984.57;37600 B09984.28;35822 B099\
    84.47;37694 B09984.104;37694 B09984.123;37815 B09984.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (161037) 8388608, degreeTerms% "08472 1;0847\
    6 -1;18490 -1;19191 -1;20378 -1;20881 -1;25827 -1;26271 -1;28947 -1;30394 -1;25902 -1;2636\
    4 -1;30477 -1;30624 -1;30577 -1;30705 -1;36908 -1;36963 -1;28684 -1;32741 -1;29932 -1;3386\
    2 -1;37117 -1;37201 -1;37509 -1;37544 -1;37308 -1;37386 -1;37569 -1;37600 -1;37643 -1;3769\
    4 -1;37750 -1;37815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08476 B09984.0;18490 B09984.1;19191 B09984.2;20378 B09984.3;20881 B09984.4;25827 B09984.5\
      \x3b26271 B09984.6;28947 B09984.7;30394 B09984.8;25902 B09984.9;26364 B09984.10;30477 B0\
      9984.11;30624 B09984.12;30577 B09984.13;30705 B09984.14;36908 B09984.15;36963 B09984.16;\
      28684 B09984.17;32741 B09984.18;29932 B09984.19;33862 B09984.20;37117 B09984.64;37201 B0\
      9984.22;37509 B09984.65;37544 B09984.24;37308 B09984.25;37386 B09984.26;37569 B09984.27;\
      37600 B09984.28;37643 B09984.105;37694 B09984.104;37750 B09984.31;37815 B09984.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (161037) 8388608, degreeTerms% "08472 1;0847\
    6 -1;18490 -1;19191 -1;20378 -1;20881 -1;25827 -1;26271 -1;28947 -1;30394 -1;25902 -1;2636\
    4 -1;30477 -1;30624 -1;30577 -1;30705 -1;36908 -1;36963 -1;28684 -1;32741 -1;29932 -1;3386\
    2 -1;37117 -1;37201 -1;37509 -1;37544 -1;37308 -1;37386 -1;37569 -1;37600 -1;37643 -1;3769\
    4 -1;37750 -1;37815 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2447405) 33554432, degreeTerms% "08472 1;0\
    8475 -1;18858 -1;19258 -1;25827 -2;26271 -2;28947 -1;30394 -1;20854 -1;20913 -1;30577 -2;3\
    0705 -2;36908 -1;36963 -1;34924 -1;35042 -1;37117 -2;37201 -2;37509 -1;37544 -1;35723 -1;3\
    5822 -1;37643 -2;37694 -2;37750 -1;37815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08475 B09984.33;18858 B09984.34;19258 B09984.35;25827 B09984.5;26271 B09984.6;25827 B09984.36;\
    26271 B09984.37;28947 B09984.7;30394 B09984.8;20854 B09984.38;20913 B09984.39;30577 B09984.13;\
    30705 B09984.14;30577 B09984.40;30705 B09984.41;36908 B09984.15;36963 B09984.16;34924 B09984.4\
    2;35042 B09984.43;37117 B09984.64;37201 B09984.22;37117 B09984.102;37201 B09984.45;37509 B0998\
    4.65;37544 B09984.24;35723 B09984.46;35822 B09984.47;37643 B09984.105;37694 B09984.104;37643 B\
    09984.124;37694 B09984.123;37750 B09984.31;37815 B09984.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10064


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1848851) 67108864, degreeTerms% "08472 1;08474 -\
    1;18878 -1;19285 -1;25902 -2;26364 -2;30477 -1;30624 -1;20854 -1;20913 -1;30577 -2;30705 -2;36\
    908 -1;36963 -1;34953 -1;35079 -1;37308 -2;37386 -2;37569 -1;37600 -1;35723 -1;35822 -1;37643 \
    -2;37694 -2;37750 -1;37815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08474 B09984.33;18878 B09984.50;19285 B09984.51;25902 B09984.9;26364 B09984.10;25902 B099\
      84.52;26364 B09984.53;30477 B09984.11;30624 B09984.12;20854 B09984.38;20913 B09984.39;30\
      577 B09984.13;30705 B09984.14;30577 B09984.40;30705 B09984.41;36908 B09984.15;36963 B099\
      84.16;34953 B09984.54;35079 B09984.55;37308 B09984.25;37386 B09984.26;37308 B09984.56;37\
      386 B09984.57;37569 B09984.27;37600 B09984.28;35723 B09984.46;35822 B09984.47;37643 B099\
      84.105;37694 B09984.104;37643 B09984.124;37694 B09984.123;37750 B09984.31;37815 B09984.3\
      2"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (3251245) 67108864, degreeTerms% "08472 1;08473 -\
    1;28091 -1;32541 -1;28684 -2;32741 -2;29932 -1;33862 -1;34924 -1;35042 -1;37117 -2;37201 -2;37\
    509 -1;37544 -1;34953 -1;35079 -1;37308 -2;37386 -2;37569 -1;37600 -1;35723 -1;35822 -1;37643 \
    -2;37694 -2;37750 -1;37815 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08473 B09984.33;28091 B09984.58;32541 B09984.59;28684 B09984.17;32741 B09984.18;28684 B09984.6\
    0;32741 B09984.61;29932 B09984.19;33862 B09984.20;34924 B09984.42;35042 B09984.43;37117 B09984\
    .64;37201 B09984.22;37117 B09984.102;37201 B09984.45;37509 B09984.65;37544 B09984.24;34953 B09\
    984.54;35079 B09984.55;37308 B09984.25;37386 B09984.26;37308 B09984.56;37386 B09984.57;37569 B\
    09984.27;37600 B09984.28;35723 B09984.46;35822 B09984.47;37643 B09984.105;37694 B09984.104;376\
    43 B09984.124;37694 B09984.123;37750 B09984.31;37815 B09984.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03531 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-287359) 16777216, degreeTerms% "03531 1;03535 -\
    1;08483 -1;11261 -1;11306 -1;11836 -1;11346 -2;14886 -2;14961 -2;15514 -2;11863 -1;15570 -1;15\
    613 -1;15837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03535 B09984.125;08483 B09984.126;11261 B09984.127;11306 B09984.128;11836 B09984.129;11346 B09\
    984.130;14886 B09984.131;14961 B09984.132;15514 B09984.133;11346 B09984.134;14886 B09984.135;1\
    4961 B09984.136;15514 B09984.137;11863 B09984.138;15570 B09984.139;15613 B09984.140;15837 B099\
    84.141"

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03531 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-315659) 67108864, degreeTerms% "03531 1;03534 -\
    1;09182 -1;11261 -1;11484 -1;11836 -1;13665 -2;14886 -2;15130 -2;15514 -2;15242 -1;15570 -1;15\
    801 -1;15837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03534 B09984.125;09182 B09984.142;11261 B09984.127;11484 B09984.143;11836 B09984.129;13665 B09\
    984.144;14886 B09984.131;15130 B09984.145;15514 B09984.133;13665 B09984.146;14886 B09984.135;1\
    5130 B09984.147;15514 B09984.137;15242 B09984.148;15570 B09984.139;15801 B09984.149;15837 B099\
    84.141"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03531 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-686015) 67108864, degreeTerms% "03531 1;03533 -\
    1;09302 -1;11306 -1;11484 -1;11836 -1;13806 -2;14961 -2;15130 -2;15514 -2;15254 -1;15613 -1;15\
    801 -1;15837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03533 B09984.125;09302 B09984.150;11306 B09984.128;11484 B09984.143;11836 B09984.129;13806 B09\
    984.151;14961 B09984.132;15130 B09984.145;15514 B09984.133;13806 B09984.152;14961 B09984.136;1\
    5130 B09984.147;15514 B09984.137;15254 B09984.153;15613 B09984.140;15801 B09984.149;15837 B099\
    84.141"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03531 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-674213) 67108864, degreeTerms% "03531 1;03532 -\
    1;09323 -1;11346 -1;13665 -1;14886 -1;13806 -1;14961 -1;15130 -1;15514 -1;11599 -1;11863 -1;15\
    242 -1;15570 -1;15254 -1;15613 -1;15801 -1;15837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03532 B09984.154;09323 B09984.155;11346 B09984.130;13665 B09984.144;14886 B09984.131;13806 B09\
    984.151;14961 B09984.132;15130 B09984.145;15514 B09984.133;11599 B09984.156;11863 B09984.138;1\
    5242 B09984.148;15570 B09984.139;15254 B09984.153;15613 B09984.140;15801 B09984.149;15837 B099\
    84.141"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-674213) 67108864, degreeTerms% "03531 1;03532 -\
    1;09323 -1;11346 -1;13665 -1;14886 -1;13806 -1;14961 -1;15130 -1;15514 -1;11599 -1;11863 -1;15\
    242 -1;15570 -1;15254 -1;15613 -1;15801 -1;15837 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3515449) 67108864, degreeTerms% "08478 1;08483 \
    -1;17720 -1;19293 -1;19301 -1;20914 -1;19308 -2;26382 -2;26394 -2;30710 -2;20920 -1;30720 -1;3\
    0728 -1;36989 -1;34700 -1;35087 -1;35096 -1;35825 -1;35117 -2;37449 -2;37461 -2;37761 -2;3584\
    6 -1;37774 -1;37782 -1;37836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08483 B09984.126;17720 B09984.157;19293 B09984.158;19301 B09984.159;20914 B09984.160;19308 B09\
    984.161;26382 B09984.162;26394 B09984.163;30710 B09984.164;19308 B09984.165;26382 B09984.166;2\
    6394 B09984.167;30710 B09984.168;20920 B09984.169;30720 B09984.170;30728 B09984.171;36989 B099\
    84.172;34700 B09984.173;35087 B09984.174;35096 B09984.175;35825 B09984.176;35117 B09984.177;37\
    449 B09984.178;37461 B09984.179;37761 B09984.180;35117 B09984.181;37449 B09984.182;37461 B0998\
    4.183;37761 B09984.184;35846 B09984.185;37774 B09984.186;37782 B09984.187;37836 B09984.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-65433) 4194304, degreeTerms% "08478 1;0848\
    2 -1;18886 -1;19293 -1;20857 -1;20914 -1;25920 -2;26382 -2;30585 -2;30710 -2;30597 -1;3072\
    0 -1;36964 -1;36989 -1;34961 -1;35087 -1;35726 -1;35825 -1;37394 -2;37449 -2;37696 -2;3776\
    1 -2;37709 -1;37774 -1;37816 -1;37836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08482 B09984.126;18886 B09984.189;19293 B09984.158;20857 B09984.190;20914 B09984.160;25920 B09\
    984.191;26382 B09984.162;30585 B09984.192;30710 B09984.164;25920 B09984.193;26382 B09984.166;3\
    0585 B09984.194;30710 B09984.168;30597 B09984.195;30720 B09984.170;36964 B09984.196;36989 B099\
    84.172;34961 B09984.197;35087 B09984.174;35726 B09984.198;35825 B09984.176;37394 B09984.199;37\
    449 B09984.178;37696 B09984.200;37761 B09984.180;37394 B09984.201;37449 B09984.182;37696 B0998\
    4.202;37761 B09984.184;37709 B09984.203;37774 B09984.186;37816 B09984.204;37836 B09984.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-259877) 16777216, degreeTerms% "08478 1;08481 -\
    1;18893 -1;19301 -1;20857 -1;20914 -1;25931 -2;26394 -2;30585 -2;30710 -2;30604 -1;30728 -1;36\
    964 -1;36989 -1;34969 -1;35096 -1;35726 -1;35825 -1;37406 -2;37461 -2;37696 -2;37761 -2;37717 \
    -1;37782 -1;37816 -1;37836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08481 B09984.126;18893 B09984.205;19301 B09984.159;20857 B09984.190;20914 B09984.160;25931 B09\
    984.206;26394 B09984.163;30585 B09984.192;30710 B09984.164;25931 B09984.207;26394 B09984.167;3\
    0585 B09984.194;30710 B09984.168;30604 B09984.208;30728 B09984.171;36964 B09984.196;36989 B099\
    84.172;34969 B09984.209;35096 B09984.175;35726 B09984.198;35825 B09984.176;37406 B09984.210;37\
    461 B09984.179;37696 B09984.200;37761 B09984.180;37406 B09984.211;37461 B09984.183;37696 B0998\
    4.202;37761 B09984.184;37717 B09984.212;37782 B09984.187;37816 B09984.204;37836 B09984.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-218651) 67108864, degreeTerms% "08478 1;08\
    480 -1;18899 -1;19308 -1;25920 -1;26382 -1;25931 -1;26394 -1;30585 -1;30710 -1;20865 -1;20\
    920 -1;30597 -1;30720 -1;30604 -1;30728 -1;36964 -1;36989 -1;34982 -1;35117 -1;37394 -1;37\
    449 -1;37406 -1;37461 -1;37696 -1;37761 -1;35740 -1;35846 -1;37709 -1;37774 -1;37717 -1;37\
    782 -1;37816 -1;37836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08480 B09984.213;18899 B09984.214;19308 B09984.161;25920 B09984.191;26382 B09984.162;25931 B09\
    984.206;26394 B09984.163;30585 B09984.192;30710 B09984.164;20865 B09984.215;20920 B09984.169;3\
    0597 B09984.195;30720 B09984.170;30604 B09984.208;30728 B09984.171;36964 B09984.196;36989 B099\
    84.172;34982 B09984.216;35117 B09984.177;37394 B09984.199;37449 B09984.178;37406 B09984.210;37\
    461 B09984.179;37696 B09984.200;37761 B09984.180;35740 B09984.217;35846 B09984.185;37709 B0998\
    4.203;37774 B09984.186;37717 B09984.212;37782 B09984.187;37816 B09984.204;37836 B09984.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-218651) 67108864, degreeTerms% "08478 1;08\
    480 -1;18899 -1;19308 -1;25920 -1;26382 -1;25931 -1;26394 -1;30585 -1;30710 -1;20865 -1;20\
    920 -1;30597 -1;30720 -1;30604 -1;30728 -1;36964 -1;36989 -1;34982 -1;35117 -1;37394 -1;37\
    449 -1;37406 -1;37461 -1;37696 -1;37761 -1;35740 -1;35846 -1;37709 -1;37774 -1;37717 -1;37\
    782 -1;37816 -1;37836 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-242109) 8388608, degreeTerms% "08478 1;08479 -\
    1;34685 -1;34700 -1;34961 -1;35087 -1;34969 -1;35096 -1;35726 -1;35825 -1;34982 -2;35117 -2;37\
    394 -2;37449 -2;37406 -2;37461 -2;37696 -2;37761 -2;35740 -1;35846 -1;37709 -1;37774 -1;37717 \
    -1;37782 -1;37816 -1;37836 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08479 B09984.126;34685 B09984.218;34700 B09984.173;34961 B09984.197;35087 B09984.174;34969 B09\
    984.209;35096 B09984.175;35726 B09984.198;35825 B09984.176;34982 B09984.216;35117 B09984.177;3\
    7394 B09984.199;37449 B09984.178;37406 B09984.210;37461 B09984.179;37696 B09984.200;37761 B099\
    84.180;34982 B09984.219;35117 B09984.181;37394 B09984.201;37449 B09984.182;37406 B09984.211;37\
    461 B09984.183;37696 B09984.202;37761 B09984.184;35740 B09984.217;35846 B09984.185;37709 B0998\
    4.203;37774 B09984.186;37717 B09984.212;37782 B09984.187;37816 B09984.204;37836 B09984.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03544 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-556399) 33554432, degreeTerms% "03544 1;03547 \
    -1;08488 -1;11267 -2;11840 -1;11352 -2;14898 -4;15519 -2;11868 -1;15581 -2;15842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03547 B09984.125;08488 B09984.126;11267 B09984.127;11267 B09984.128;11840 B09984.129;11352 B09\
    984.130;14898 B09984.131;14898 B09984.132;15519 B09984.133;11352 B09984.134;14898 B09984.135;1\
    4898 B09984.136;15519 B09984.137;11868 B09984.138;15581 B09984.139;15581 B09984.140;15842 B099\
    84.141"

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03544 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-197987) 67108864, degreeTerms% "03544 1;03546 \
    -1;09201 -1;11267 -1;11503 -1;11840 -1;13705 -2;14898 -2;15156 -2;15519 -2;15248 -1;15581 -1;1\
    5806 -1;15842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03546 B09984.220;09201 B09984.142;11267 B09984.127;11503 B09984.143;11840 B09984.129;13705 B09\
    984.144;14898 B09984.131;15156 B09984.145;15519 B09984.133;13705 B09984.146;14898 B09984.135;1\
    5156 B09984.147;15519 B09984.137;15248 B09984.221;15581 B09984.139;15806 B09984.222;15842 B099\
    84.141"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-197987) 67108864, degreeTerms% "03544 1;03546 \
    -1;09201 -1;11267 -1;11503 -1;11840 -1;13705 -2;14898 -2;15156 -2;15519 -2;15248 -1;15581 -1;1\
    5806 -1;15842 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows10064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10080


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03544 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-210201) 67108864, degreeTerms% "03544 1;03545 -\
    1;09329 -1;11352 -1;13705 -2;14898 -2;15156 -1;15519 -1;11604 -1;11868 -1;15248 -2;15581 -2;15\
    806 -1;15842 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03545 B09984.154;09329 B09984.155;11352 B09984.130;13705 B09984.144;14898 B09984.131;13705 B09\
    984.151;14898 B09984.132;15156 B09984.145;15519 B09984.133;11604 B09984.156;11868 B09984.138;1\
    5248 B09984.221;15581 B09984.139;15248 B09984.153;15581 B09984.140;15806 B09984.222;15842 B099\
    84.141"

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
noncomputable def row1 : WeightedRow := ⟨mkRat (-210201) 67108864, degreeTerms% "03544 1;03545 -\
    1;09329 -1;11352 -1;13705 -2;14898 -2;15156 -1;15519 -1;11604 -1;11868 -1;15248 -2;15581 -2;15\
    806 -1;15842 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08484 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-96423) 8388608, degreeTerms% "08484 1;08488 -1;\
    17721 -1;19294 -2;20915 -1;19309 -2;26384 -4;30711 -2;20921 -1;30722 -2;36990 -1;34701 -1;3508\
    8 -2;35826 -1;35118 -2;37450 -4;37762 -2;35847 -1;37775 -2;37837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08488 B09984.126;17721 B09984.157;19294 B09984.158;19294 B09984.159;20915 B09984.160;19309 B09\
    984.161;26384 B09984.162;26384 B09984.163;30711 B09984.164;19309 B09984.165;26384 B09984.166;2\
    6384 B09984.167;30711 B09984.168;20921 B09984.169;30722 B09984.170;30722 B09984.171;36990 B099\
    84.172;34701 B09984.173;35088 B09984.174;35088 B09984.175;35826 B09984.176;35118 B09984.177;37\
    450 B09984.178;37450 B09984.179;37762 B09984.180;35118 B09984.181;37450 B09984.182;37450 B0998\
    4.183;37762 B09984.184;35847 B09984.185;37775 B09984.186;37775 B09984.187;37837 B09984.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08484 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-130821) 33554432, degreeTerms% "08484 1;08487 -\
    1;18887 -1;19294 -1;20858 -1;20915 -1;25922 -2;26384 -2;30586 -2;30711 -2;30598 -1;30722 -1;36\
    965 -1;36990 -1;34962 -1;35088 -1;35727 -1;35826 -1;37395 -2;37450 -2;37697 -2;37762 -2;37710 \
    -1;37775 -1;37817 -1;37837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08487 B09984.223;18887 B09984.189;19294 B09984.158;20858 B09984.190;20915 B09984.160;25922 B09\
    984.191;26384 B09984.162;30586 B09984.192;30711 B09984.164;25922 B09984.193;26384 B09984.166;3\
    0586 B09984.194;30711 B09984.168;30598 B09984.195;30722 B09984.170;36965 B09984.196;36990 B099\
    84.172;34962 B09984.197;35088 B09984.174;35727 B09984.198;35826 B09984.176;37395 B09984.199;37\
    450 B09984.178;37697 B09984.200;37762 B09984.180;37395 B09984.201;37450 B09984.182;37697 B0998\
    4.202;37762 B09984.184;37710 B09984.203;37775 B09984.186;37817 B09984.204;37837 B09984.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-130821) 33554432, degreeTerms% "08484 1;08487 -\
    1;18887 -1;19294 -1;20858 -1;20915 -1;25922 -2;26384 -2;30586 -2;30711 -2;30598 -1;30722 -1;36\
    965 -1;36990 -1;34962 -1;35088 -1;35727 -1;35826 -1;37395 -2;37450 -2;37697 -2;37762 -2;37710 \
    -1;37775 -1;37817 -1;37837 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08484 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-101005) 67108864, degreeTerms% "08484 1;08486 -\
    1;18900 -1;19309 -1;25922 -2;26384 -2;30586 -1;30711 -1;20866 -1;20921 -1;30598 -2;30722 -2;36\
    965 -1;36990 -1;34983 -1;35118 -1;37395 -2;37450 -2;37697 -1;37762 -1;35741 -1;35847 -1;37710 \
    -2;37775 -2;37817 -1;37837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08486 B09984.213;18900 B09984.214;19309 B09984.161;25922 B09984.191;26384 B09984.162;25922 B09\
    984.206;26384 B09984.163;30586 B09984.192;30711 B09984.164;20866 B09984.215;20921 B09984.169;3\
    0598 B09984.195;30722 B09984.170;30598 B09984.208;30722 B09984.171;36965 B09984.196;36990 B099\
    84.172;34983 B09984.216;35118 B09984.177;37395 B09984.199;37450 B09984.178;37395 B09984.210;37\
    450 B09984.179;37697 B09984.200;37762 B09984.180;35741 B09984.217;35847 B09984.185;37710 B0998\
    4.203;37775 B09984.186;37710 B09984.212;37775 B09984.187;37817 B09984.204;37837 B09984.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-101005) 67108864, degreeTerms% "08484 1;08486 -\
    1;18900 -1;19309 -1;25922 -2;26384 -2;30586 -1;30711 -1;20866 -1;20921 -1;30598 -2;30722 -2;36\
    965 -1;36990 -1;34983 -1;35118 -1;37395 -2;37450 -2;37697 -1;37762 -1;35741 -1;35847 -1;37710 \
    -2;37775 -2;37817 -1;37837 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08484 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1748727) 67108864, degreeTerms% "08484 1;08485 \
    -1;34686 -1;34701 -1;34962 -2;35088 -2;35727 -1;35826 -1;34983 -2;35118 -2;37395 -4;37450 -4;3\
    7697 -2;37762 -2;35741 -1;35847 -1;37710 -2;37775 -2;37817 -1;37837 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08485 B09984.126;34686 B09984.218;34701 B09984.173;34962 B09984.197;35088 B09984.174;34962 B09\
    984.209;35088 B09984.175;35727 B09984.198;35826 B09984.176;34983 B09984.216;35118 B09984.177;3\
    7395 B09984.199;37450 B09984.178;37395 B09984.210;37450 B09984.179;37697 B09984.200;37762 B099\
    84.180;34983 B09984.219;35118 B09984.181;37395 B09984.201;37450 B09984.182;37395 B09984.211;37\
    450 B09984.183;37697 B09984.202;37762 B09984.184;35741 B09984.217;35847 B09984.185;37710 B0998\
    4.203;37775 B09984.186;37710 B09984.212;37775 B09984.187;37817 B09984.204;37837 B09984.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2190553) 67108864, degreeTerms% "03557 1;03560 \
    -1;08493 -1;11274 -2;11313 -2;11846 -2;14891 -1;14905 -2;15526 -2;14966 -1;15532 -2;15847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03560 B09984.125;08493 B09984.126;11274 B09984.127;11313 B09984.128;11846 B09984.129;11274 B09\
    984.130;14891 B09984.131;14905 B09984.224;15526 B09984.133;11313 B09984.134;14905 B09984.135;1\
    4966 B09984.136;15532 B09984.137;11846 B09984.138;15526 B09984.139;15532 B09984.140;15847 B099\
    84.141"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-151797) 16777216, degreeTerms% "03557 1;03559 -\
    1;09208 -1;11274 -1;11522 -1;11846 -1;13685 -1;14891 -1;15180 -2;15526 -2;13712 -1;14905 -1;15\
    187 -1;15532 -1;15811 -1;15847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03559 B09984.225;09208 B09984.142;11274 B09984.127;11522 B09984.143;11846 B09984.129;13685 B09\
    984.144;14891 B09984.131;15180 B09984.145;15526 B09984.133;13712 B09984.146;14905 B09984.135;1\
    5187 B09984.147;15532 B09984.137;15180 B09984.221;15526 B09984.139;15811 B09984.222;15847 B099\
    84.141"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-99371) 8388608, degreeTerms% "03557 1;0355\
    8 -1;09309 -1;11313 -1;11522 -1;11846 -1;13712 -1;14905 -1;15180 -1;15526 -1;13812 -1;1496\
    6 -1;15187 -2;15532 -2;15811 -1;15847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03558 B09984.225;09309 B09984.150;11313 B09984.128;11522 B09984.143;11846 B09984.129;13712 B09\
    984.226;14905 B09984.224;15180 B09984.145;15526 B09984.133;13812 B09984.152;14966 B09984.136;1\
    5187 B09984.147;15532 B09984.137;15187 B09984.153;15532 B09984.140;15811 B09984.222;15847 B099\
    84.141"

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-151797) 16777216, degreeTerms% "03557 1;03559 \
    -1;09208 -1;11274 -1;13685 -1;14891 -1;13712 -1;14905 -1;15180 -2;15526 -2;11522 -1;11846 -1;1\
    5187 -1;15532 -1;15811 -1;15847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03559 B09984.225;09208 B09984.142;11274 B09984.127;11522 B09984.143;11846 B09984.129;13685 B09\
    984.144;14891 B09984.131;15180 B09984.145;15526 B09984.133;13712 B09984.146;14905 B09984.135;1\
    5187 B09984.147;15532 B09984.137;15180 B09984.221;15526 B09984.139;15811 B09984.222;15847 B099\
    84.141"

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-99371) 8388608, degreeTerms% "03557 1;0355\
    8 -1;09309 -1;11313 -1;13712 -1;14905 -1;13812 -1;14966 -1;15187 -2;15532 -2;11522 -1;1184\
    6 -1;15180 -1;15526 -1;15811 -1;15847 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03558 B09984.225;09309 B09984.150;11313 B09984.128;11522 B09984.143;11846 B09984.129;13712 B09\
    984.226;14905 B09984.224;15180 B09984.145;15526 B09984.133;13812 B09984.152;14966 B09984.136;1\
    5187 B09984.147;15532 B09984.137;15187 B09984.153;15532 B09984.140;15811 B09984.222;15847 B099\
    84.141"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (672041) 67108864, degreeTerms% "08489 1;08493 -\
    1;17722 -1;19295 -2;19302 -2;20916 -2;26383 -1;26385 -2;30712 -2;26395 -1;30713 -2;36991 -1;34\
    703 -1;35091 -2;35099 -2;35829 -2;37451 -1;37452 -2;37763 -2;37462 -1;37764 -2;37838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08493 B09984.126;17722 B09984.157;19295 B09984.158;19302 B09984.159;20916 B09984.160;19295 B09\
    984.161;26383 B09984.162;26385 B09984.227;30712 B09984.164;19302 B09984.165;26385 B09984.166;2\
    6395 B09984.167;30713 B09984.168;20916 B09984.169;30712 B09984.170;30713 B09984.171;36991 B099\
    84.172;34703 B09984.173;35091 B09984.174;35099 B09984.175;35829 B09984.176;35091 B09984.177;37\
    451 B09984.178;37452 B09984.228;37763 B09984.180;35099 B09984.181;37452 B09984.182;37462 B0998\
    4.183;37764 B09984.184;35829 B09984.185;37763 B09984.186;37764 B09984.187;37838 B09984.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (392279) 33554432, degreeTerms% "08489 1;08492 -\
    1;18888 -1;19295 -1;20859 -1;20916 -1;25921 -1;26383 -1;30587 -2;30712 -2;25923 -1;26385 -1;30\
    588 -1;30713 -1;36966 -1;36991 -1;34964 -1;35091 -1;35729 -1;35829 -1;37396 -1;37451 -1;37698 \
    -2;37763 -2;37397 -1;37452 -1;37699 -1;37764 -1;37818 -1;37838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08492 B09984.229;18888 B09984.189;19295 B09984.158;20859 B09984.190;20916 B09984.160;25921 B09\
    984.191;26383 B09984.162;30587 B09984.192;30712 B09984.164;25923 B09984.193;26385 B09984.166;3\
    0588 B09984.194;30713 B09984.168;30587 B09984.195;30712 B09984.170;36966 B09984.196;36991 B099\
    84.172;34964 B09984.197;35091 B09984.174;35729 B09984.198;35829 B09984.176;37396 B09984.199;37\
    451 B09984.178;37698 B09984.200;37763 B09984.180;37397 B09984.201;37452 B09984.182;37699 B0998\
    4.202;37764 B09984.184;37698 B09984.203;37763 B09984.186;37818 B09984.204;37838 B09984.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (210563) 33554432, degreeTerms% "08489 1;08491 -\
    1;18894 -1;19302 -1;20859 -1;20916 -1;25923 -1;26385 -1;30587 -1;30712 -1;25932 -1;26395 -1;30\
    588 -2;30713 -2;36966 -1;36991 -1;34971 -1;35099 -1;35729 -1;35829 -1;37397 -1;37452 -1;37698 \
    -1;37763 -1;37407 -1;37462 -1;37699 -2;37764 -2;37818 -1;37838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08491 B09984.229;18894 B09984.205;19302 B09984.159;20859 B09984.190;20916 B09984.160;25923 B09\
    984.230;26385 B09984.227;30587 B09984.192;30712 B09984.164;25932 B09984.207;26395 B09984.167;3\
    0588 B09984.194;30713 B09984.168;30588 B09984.208;30713 B09984.171;36966 B09984.196;36991 B099\
    84.172;34971 B09984.209;35099 B09984.175;35729 B09984.198;35829 B09984.176;37397 B09984.231;37\
    452 B09984.228;37698 B09984.200;37763 B09984.180;37407 B09984.211;37462 B09984.183;37699 B0998\
    4.202;37764 B09984.184;37699 B09984.212;37764 B09984.187;37818 B09984.204;37838 B09984.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10096


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (392279) 33554432, degreeTerms% "08489 1;0849\
    2 -1;18888 -1;19295 -1;25921 -1;26383 -1;25923 -1;26385 -1;30587 -2;30712 -2;20859 -1;2091\
    6 -1;30588 -1;30713 -1;36966 -1;36991 -1;34964 -1;35091 -1;37396 -1;37451 -1;37397 -1;3745\
    2 -1;37698 -2;37763 -2;35729 -1;35829 -1;37699 -1;37764 -1;37818 -1;37838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08492 B09984.229;18888 B09984.189;19295 B09984.158;20859 B09984.190;20916 B09984.160;25921 B09\
    984.191;26383 B09984.162;30587 B09984.192;30712 B09984.164;25923 B09984.193;26385 B09984.166;3\
    0588 B09984.194;30713 B09984.168;30587 B09984.195;30712 B09984.170;36966 B09984.196;36991 B099\
    84.172;34964 B09984.197;35091 B09984.174;35729 B09984.198;35829 B09984.176;37396 B09984.199;37\
    451 B09984.178;37698 B09984.200;37763 B09984.180;37397 B09984.201;37452 B09984.182;37699 B0998\
    4.202;37764 B09984.184;37698 B09984.203;37763 B09984.186;37818 B09984.204;37838 B09984.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (210563) 33554432, degreeTerms% "08489 1;0849\
    1 -1;18894 -1;19302 -1;25923 -1;26385 -1;25932 -1;26395 -1;30588 -2;30713 -2;20859 -1;2091\
    6 -1;30587 -1;30712 -1;36966 -1;36991 -1;34971 -1;35099 -1;37397 -1;37452 -1;37407 -1;3746\
    2 -1;37699 -2;37764 -2;35729 -1;35829 -1;37698 -1;37763 -1;37818 -1;37838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08491 B09984.229;18894 B09984.205;19302 B09984.159;20859 B09984.190;20916 B09984.160;25923 B09\
    984.230;26385 B09984.227;30587 B09984.192;30712 B09984.164;25932 B09984.207;26395 B09984.167;3\
    0588 B09984.194;30713 B09984.168;30588 B09984.208;30713 B09984.171;36966 B09984.196;36991 B099\
    84.172;34971 B09984.209;35099 B09984.175;35729 B09984.198;35829 B09984.176;37397 B09984.231;37\
    452 B09984.228;37698 B09984.200;37763 B09984.180;37407 B09984.211;37462 B09984.183;37699 B0998\
    4.202;37764 B09984.184;37699 B09984.212;37764 B09984.187;37818 B09984.204;37838 B09984.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-321269) 33554432, degreeTerms% "08489 1;08490 -\
    1;34688 -1;34703 -1;34964 -2;35091 -2;34971 -2;35099 -2;35729 -2;35829 -2;37396 -1;37451 -1;37\
    397 -2;37452 -2;37698 -2;37763 -2;37407 -1;37462 -1;37699 -2;37764 -2;37818 -1;37838 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08490 B09984.126;34688 B09984.218;34703 B09984.173;34964 B09984.197;35091 B09984.174;34971 B09\
    984.209;35099 B09984.175;35729 B09984.198;35829 B09984.176;34964 B09984.216;35091 B09984.177;3\
    7396 B09984.199;37451 B09984.178;37397 B09984.231;37452 B09984.228;37698 B09984.200;37763 B099\
    84.180;34971 B09984.219;35099 B09984.181;37397 B09984.201;37452 B09984.182;37407 B09984.211;37\
    462 B09984.183;37699 B09984.202;37764 B09984.184;35729 B09984.217;35829 B09984.185;37698 B0998\
    4.203;37763 B09984.186;37699 B09984.212;37764 B09984.187;37818 B09984.204;37838 B09984.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-83945) 16777216, degreeTerms% "08494 1;0849\
    9 -1;17723 -1;19297 -1;19304 -1;20917 -1;19311 -2;26387 -2;26397 -2;30714 -2;20922 -1;3072\
    3 -1;30729 -1;36992 -1;34702 -1;35090 -1;35098 -1;35828 -1;35112 -2;37453 -2;37463 -2;3776\
    5 -2;35842 -1;37776 -1;37783 -1;37839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08499 B09984.126;17723 B09984.157;19297 B09984.158;19304 B09984.159;20917 B09984.160;19311 B09\
    984.161;26387 B09984.162;26397 B09984.163;30714 B09984.164;19311 B09984.165;26387 B09984.166;2\
    6397 B09984.167;30714 B09984.168;20922 B09984.169;30723 B09984.170;30729 B09984.171;36992 B099\
    84.172;34702 B09984.173;35090 B09984.174;35098 B09984.175;35828 B09984.176;35112 B09984.177;37\
    453 B09984.178;37463 B09984.179;37765 B09984.180;35112 B09984.181;37453 B09984.182;37463 B0998\
    4.183;37765 B09984.184;35842 B09984.185;37776 B09984.186;37783 B09984.187;37839 B09984.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-121815) 33554432, degreeTerms% "08494 1;08498 -\
    1;18889 -1;19297 -1;20860 -1;20917 -1;25924 -2;26387 -2;30589 -2;30714 -2;30599 -1;30723 -1;36\
    967 -1;36992 -1;34963 -1;35090 -1;35728 -1;35828 -1;37398 -2;37453 -2;37700 -2;37765 -2;37711 \
    -1;37776 -1;37819 -1;37839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08498 B09984.126;18889 B09984.189;19297 B09984.158;20860 B09984.190;20917 B09984.160;25924 B09\
    984.191;26387 B09984.162;30589 B09984.192;30714 B09984.164;25924 B09984.193;26387 B09984.166;3\
    0589 B09984.194;30714 B09984.168;30599 B09984.195;30723 B09984.170;36967 B09984.196;36992 B099\
    84.172;34963 B09984.197;35090 B09984.174;35728 B09984.198;35828 B09984.176;37398 B09984.199;37\
    453 B09984.178;37700 B09984.200;37765 B09984.180;37398 B09984.201;37453 B09984.182;37700 B0998\
    4.202;37765 B09984.184;37711 B09984.203;37776 B09984.186;37819 B09984.204;37839 B09984.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-13415) 8388608, degreeTerms% "08494 1;0849\
    7 -1;18895 -1;19304 -1;20860 -1;20917 -1;25933 -2;26397 -2;30589 -2;30714 -2;30605 -1;3072\
    9 -1;36967 -1;36992 -1;34970 -1;35098 -1;35728 -1;35828 -1;37408 -2;37463 -2;37700 -2;3776\
    5 -2;37718 -1;37783 -1;37819 -1;37839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08497 B09984.126;18895 B09984.205;19304 B09984.159;20860 B09984.190;20917 B09984.160;25933 B09\
    984.206;26397 B09984.163;30589 B09984.192;30714 B09984.164;25933 B09984.207;26397 B09984.167;3\
    0589 B09984.194;30714 B09984.168;30605 B09984.208;30729 B09984.171;36967 B09984.196;36992 B099\
    84.172;34970 B09984.209;35098 B09984.175;35728 B09984.198;35828 B09984.176;37408 B09984.210;37\
    463 B09984.179;37700 B09984.200;37765 B09984.180;37408 B09984.211;37463 B09984.183;37700 B0998\
    4.202;37765 B09984.184;37718 B09984.212;37783 B09984.187;37819 B09984.204;37839 B09984.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (124379) 33554432, degreeTerms% "08494 1;0849\
    6 -1;18901 -1;19311 -1;25924 -1;26387 -1;25933 -1;26397 -1;30589 -1;30714 -1;20867 -1;2092\
    2 -1;30599 -1;30723 -1;30605 -1;30729 -1;36967 -1;36992 -1;34977 -1;35112 -1;37398 -1;3745\
    3 -1;37408 -1;37463 -1;37700 -1;37765 -1;35736 -1;35842 -1;37711 -1;37776 -1;37718 -1;3778\
    3 -1;37819 -1;37839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08496 B09984.213;18901 B09984.214;19311 B09984.161;25924 B09984.191;26387 B09984.162;25933 B09\
    984.206;26397 B09984.163;30589 B09984.192;30714 B09984.164;20867 B09984.215;20922 B09984.169;3\
    0599 B09984.195;30723 B09984.170;30605 B09984.208;30729 B09984.171;36967 B09984.196;36992 B099\
    84.172;34977 B09984.216;35112 B09984.177;37398 B09984.199;37453 B09984.178;37408 B09984.210;37\
    463 B09984.179;37700 B09984.200;37765 B09984.180;35736 B09984.217;35842 B09984.185;37711 B0998\
    4.203;37776 B09984.186;37718 B09984.212;37783 B09984.187;37819 B09984.204;37839 B09984.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (124379) 33554432, degreeTerms% "08494 1;0849\
    6 -1;18901 -1;19311 -1;25924 -1;26387 -1;25933 -1;26397 -1;30589 -1;30714 -1;20867 -1;2092\
    2 -1;30599 -1;30723 -1;30605 -1;30729 -1;36967 -1;36992 -1;34977 -1;35112 -1;37398 -1;3745\
    3 -1;37408 -1;37463 -1;37700 -1;37765 -1;35736 -1;35842 -1;37711 -1;37776 -1;37718 -1;3778\
    3 -1;37819 -1;37839 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-682293) 33554432, degreeTerms% "08494 1;08495 -\
    1;34687 -1;34702 -1;34963 -1;35090 -1;34970 -1;35098 -1;35728 -1;35828 -1;34977 -2;35112 -2;37\
    398 -2;37453 -2;37408 -2;37463 -2;37700 -2;37765 -2;35736 -1;35842 -1;37711 -1;37776 -1;37718 \
    -1;37783 -1;37819 -1;37839 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08495 B09984.126;34687 B09984.218;34702 B09984.173;34963 B09984.197;35090 B09984.174;34970 B09\
    984.209;35098 B09984.175;35728 B09984.198;35828 B09984.176;34977 B09984.216;35112 B09984.177;3\
    7398 B09984.199;37453 B09984.178;37408 B09984.210;37463 B09984.179;37700 B09984.200;37765 B099\
    84.180;34977 B09984.219;35112 B09984.181;37398 B09984.201;37453 B09984.182;37408 B09984.211;37\
    463 B09984.183;37700 B09984.202;37765 B09984.184;35736 B09984.217;35842 B09984.185;37711 B0998\
    4.203;37776 B09984.186;37718 B09984.212;37783 B09984.187;37819 B09984.204;37839 B09984.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1594621) 67108864, degreeTerms% "03576 1;03581 \
    -1;08506 -1;11287 -1;11339 -1;11852 -1;11366 -1;14919 -1;15001 -1;15539 -1;11387 -1;14926 -1;1\
    5015 -1;15545 -1;11874 -1;15588 -1;15626 -1;15867 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03581 B09984.125;08506 B09984.126;11287 B09984.127;11339 B09984.128;11852 B09984.129;11366 B09\
    984.130;14919 B09984.131;15001 B09984.132;15539 B09984.133;11387 B09984.134;14926 B09984.135;1\
    5015 B09984.136;15545 B09984.137;11874 B09984.138;15588 B09984.139;15626 B09984.140;15867 B099\
    84.141"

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-762205) 67108864, degreeTerms% "03576 1;03580 \
    -1;09189 -1;11287 -1;11491 -1;11852 -1;13632 -1;14919 -1;15135 -1;15539 -1;13672 -1;14926 -1;1\
    5149 -1;15545 -1;15179 -1;15588 -1;15809 -1;15867 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03580 B09984.125;09189 B09984.142;11287 B09984.127;11491 B09984.143;11852 B09984.129;13632 B09\
    984.144;14919 B09984.131;15135 B09984.232;15539 B09984.133;13672 B09984.146;14926 B09984.135;1\
    5149 B09984.147;15545 B09984.137;15179 B09984.148;15588 B09984.139;15809 B09984.233;15867 B099\
    84.141"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1201289) 67108864, degreeTerms% "03576 1;0\
    3579 -1;09316 -1;11339 -1;11491 -1;11852 -1;13759 -1;15001 -1;15135 -1;15539 -1;13818 -1;1\
    5015 -1;15149 -1;15545 -1;15236 -1;15626 -1;15809 -1;15867 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03579 B09984.125;09316 B09984.150;11339 B09984.128;11491 B09984.143;11852 B09984.129;13759 B09\
    984.226;15001 B09984.132;15135 B09984.232;15539 B09984.133;13818 B09984.152;15015 B09984.136;1\
    5149 B09984.147;15545 B09984.137;15236 B09984.234;15626 B09984.140;15809 B09984.233;15867 B099\
    84.141"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-433717) 33554432, degreeTerms% "03576 1;03578 \
    -1;09249 -1;11366 -1;13632 -1;14919 -1;13759 -1;15001 -1;15135 -1;15539 -1;11567 -1;11874 -1;1\
    5179 -1;15588 -1;15236 -1;15626 -1;15809 -1;15867 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03578 B09984.125;09249 B09984.155;11366 B09984.130;13632 B09984.144;14919 B09984.131;13759 B09\
    984.226;15001 B09984.132;15135 B09984.232;15539 B09984.133;11567 B09984.156;11874 B09984.138;1\
    5179 B09984.148;15588 B09984.139;15236 B09984.234;15626 B09984.140;15809 B09984.233;15867 B099\
    84.141"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1513185) 67108864, degreeTerms% "03576 1;0\
    3577 -1;09336 -1;11387 -1;13672 -1;14926 -1;13818 -1;15015 -1;15149 -1;15545 -1;11567 -1;1\
    1874 -1;15179 -1;15588 -1;15236 -1;15626 -1;15809 -1;15867 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03577 B09984.125;09336 B09984.235;11387 B09984.134;13672 B09984.146;14926 B09984.135;13818 B09\
    984.152;15015 B09984.136;15149 B09984.147;15545 B09984.137;11567 B09984.156;11874 B09984.138;1\
    5179 B09984.148;15588 B09984.139;15236 B09984.234;15626 B09984.140;15809 B09984.233;15867 B099\
    84.141"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-286111) 33554432, degreeTerms% "08500 1;08\
    506 -1;17724 -1;19298 -1;19307 -1;20918 -1;19312 -1;26388 -1;26401 -1;30715 -1;19315 -1;26\
    389 -1;26403 -1;30716 -1;20923 -1;30724 -1;30731 -1;36996 -1;34704 -1;35093 -1;35102 -1;35\
    831 -1;35120 -1;37457 -1;37469 -1;37770 -1;35122 -1;37458 -1;37470 -1;37771 -1;35849 -1;37\
    780 -1;37788 -1;37844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08506 B09984.126;17724 B09984.157;19298 B09984.158;19307 B09984.159;20918 B09984.160;19312 B09\
    984.161;26388 B09984.162;26401 B09984.163;30715 B09984.164;19315 B09984.165;26389 B09984.166;2\
    6403 B09984.167;30716 B09984.168;20923 B09984.169;30724 B09984.170;30731 B09984.171;36996 B099\
    84.172;34704 B09984.173;35093 B09984.174;35102 B09984.175;35831 B09984.176;35120 B09984.177;37\
    457 B09984.178;37469 B09984.179;37770 B09984.180;35122 B09984.181;37458 B09984.182;37470 B0998\
    4.183;37771 B09984.184;35849 B09984.185;37780 B09984.186;37788 B09984.187;37844 B09984.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1005173) 67108864, degreeTerms% "08500 1;08\
    505 -1;18890 -1;19298 -1;20861 -1;20918 -1;25925 -1;26388 -1;30590 -1;30715 -1;25926 -1;26\
    389 -1;30592 -1;30716 -1;30600 -1;30724 -1;36971 -1;36996 -1;34966 -1;35093 -1;35731 -1;35\
    831 -1;37402 -1;37457 -1;37705 -1;37770 -1;37403 -1;37458 -1;37706 -1;37771 -1;37715 -1;37\
    780 -1;37824 -1;37844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08505 B09984.126;18890 B09984.189;19298 B09984.158;20861 B09984.190;20918 B09984.160;25925 B09\
    984.191;26388 B09984.162;30590 B09984.192;30715 B09984.164;25926 B09984.193;26389 B09984.166;3\
    0592 B09984.194;30716 B09984.168;30600 B09984.195;30724 B09984.170;36971 B09984.196;36996 B099\
    84.172;34966 B09984.197;35093 B09984.174;35731 B09984.198;35831 B09984.176;37402 B09984.199;37\
    457 B09984.178;37705 B09984.200;37770 B09984.180;37403 B09984.201;37458 B09984.182;37706 B0998\
    4.202;37771 B09984.184;37715 B09984.203;37780 B09984.186;37824 B09984.204;37844 B09984.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10096
end
end

/- ENReplay.Batches.Degree.B0158 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10112


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (210631) 67108864, degreeTerms% "08500 1;0850\
    4 -1;18898 -1;19307 -1;20861 -1;20918 -1;25937 -1;26401 -1;30590 -1;30715 -1;25939 -1;2640\
    3 -1;30592 -1;30716 -1;30608 -1;30731 -1;36971 -1;36996 -1;34974 -1;35102 -1;35731 -1;3583\
    1 -1;37414 -1;37469 -1;37705 -1;37770 -1;37415 -1;37470 -1;37706 -1;37771 -1;37723 -1;3778\
    8 -1;37824 -1;37844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08504 B09984.126;18898 B09984.205;19307 B09984.159;20861 B09984.190;20918 B09984.160;25937 B09\
    984.206;26401 B09984.163;30590 B09984.192;30715 B09984.164;25939 B09984.207;26403 B09984.167;3\
    0592 B09984.194;30716 B09984.168;30608 B09984.208;30731 B09984.171;36971 B09984.196;36996 B099\
    84.172;34974 B09984.209;35102 B09984.175;35731 B09984.198;35831 B09984.176;37414 B09984.210;37\
    469 B09984.179;37705 B09984.200;37770 B09984.180;37415 B09984.211;37470 B09984.183;37706 B0998\
    4.202;37771 B09984.184;37723 B09984.212;37788 B09984.187;37824 B09984.204;37844 B09984.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-43273) 16777216, degreeTerms% "08500 1;0850\
    3 -1;18902 -1;19312 -1;25925 -1;26388 -1;25937 -1;26401 -1;30590 -1;30715 -1;20868 -1;2092\
    3 -1;30600 -1;30724 -1;30608 -1;30731 -1;36971 -1;36996 -1;34985 -1;35120 -1;37402 -1;3745\
    7 -1;37414 -1;37469 -1;37705 -1;37770 -1;35743 -1;35849 -1;37715 -1;37780 -1;37723 -1;3778\
    8 -1;37824 -1;37844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08503 B09984.126;18902 B09984.214;19312 B09984.161;25925 B09984.191;26388 B09984.162;25937 B09\
    984.206;26401 B09984.163;30590 B09984.192;30715 B09984.164;20868 B09984.215;20923 B09984.169;3\
    0600 B09984.195;30724 B09984.170;30608 B09984.208;30731 B09984.171;36971 B09984.196;36996 B099\
    84.172;34985 B09984.216;35120 B09984.177;37402 B09984.199;37457 B09984.178;37414 B09984.210;37\
    469 B09984.179;37705 B09984.200;37770 B09984.180;35743 B09984.217;35849 B09984.185;37715 B0998\
    4.203;37780 B09984.186;37723 B09984.212;37788 B09984.187;37824 B09984.204;37844 B09984.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-327465) 67108864, degreeTerms% "08500 1;08502 -\
    1;18905 -1;19315 -1;25926 -1;26389 -1;25939 -1;26403 -1;30592 -1;30716 -1;20868 -1;20923 -1;30\
    600 -1;30724 -1;30608 -1;30731 -1;36971 -1;36996 -1;34987 -1;35122 -1;37403 -1;37458 -1;37415 \
    -1;37470 -1;37706 -1;37771 -1;35743 -1;35849 -1;37715 -1;37780 -1;37723 -1;37788 -1;37824 -1;3\
    7844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08502 B09984.126;18905 B09984.236;19315 B09984.165;25926 B09984.193;26389 B09984.166;25939 B09\
    984.207;26403 B09984.167;30592 B09984.194;30716 B09984.168;20868 B09984.215;20923 B09984.169;3\
    0600 B09984.195;30724 B09984.170;30608 B09984.208;30731 B09984.171;36971 B09984.196;36996 B099\
    84.172;34987 B09984.219;35122 B09984.181;37403 B09984.201;37458 B09984.182;37415 B09984.211;37\
    470 B09984.183;37706 B09984.202;37771 B09984.184;35743 B09984.217;35849 B09984.185;37715 B0998\
    4.203;37780 B09984.186;37723 B09984.212;37788 B09984.187;37824 B09984.204;37844 B09984.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-505295) 67108864, degreeTerms% "08500 1;08501 -\
    1;34689 -1;34704 -1;34966 -1;35093 -1;34974 -1;35102 -1;35731 -1;35831 -1;34985 -1;35120 -1;37\
    402 -1;37457 -1;37414 -1;37469 -1;37705 -1;37770 -1;34987 -1;35122 -1;37403 -1;37458 -1;37415 \
    -1;37470 -1;37706 -1;37771 -1;35743 -1;35849 -1;37715 -1;37780 -1;37723 -1;37788 -1;37824 -1;3\
    7844 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08501 B09984.126;34689 B09984.218;34704 B09984.173;34966 B09984.197;35093 B09984.174;34974 B09\
    984.209;35102 B09984.175;35731 B09984.198;35831 B09984.176;34985 B09984.216;35120 B09984.177;3\
    7402 B09984.199;37457 B09984.178;37414 B09984.210;37469 B09984.179;37705 B09984.200;37770 B099\
    84.180;34987 B09984.219;35122 B09984.181;37403 B09984.201;37458 B09984.182;37415 B09984.211;37\
    470 B09984.183;37706 B09984.202;37771 B09984.184;35743 B09984.217;35849 B09984.185;37715 B0998\
    4.203;37780 B09984.186;37723 B09984.212;37788 B09984.187;37824 B09984.204;37844 B09984.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4271309) 67108864, degreeTerms% "03597 1;03602 \
    -1;08513 -1;11300 -1;11326 -1;11858 -1;11373 -1;14940 -1;14980 -1;15552 -1;11394 -1;14954 -1;1\
    4987 -1;15558 -1;11881 -1;15602 -1;15620 -1;15874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03602 B09984.125;08513 B09984.126;11300 B09984.127;11326 B09984.128;11858 B09984.129;11373 B09\
    984.130;14940 B09984.131;14980 B09984.132;15552 B09984.133;11394 B09984.134;14954 B09984.135;1\
    4987 B09984.136;15558 B09984.137;11881 B09984.138;15602 B09984.139;15620 B09984.140;15874 B099\
    84.141"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-784711) 8388608, degreeTerms% "03597 1;0360\
    1 -1;09215 -1;11300 -1;11509 -1;11858 -1;13691 -1;14940 -1;15160 -1;15552 -1;13719 -1;1495\
    4 -1;15173 -1;15558 -1;15222 -1;15602 -1;15817 -1;15874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03601 B09984.125;09215 B09984.142;11300 B09984.127;11509 B09984.143;11858 B09984.129;13691 B09\
    984.144;14940 B09984.131;15160 B09984.237;15552 B09984.133;13719 B09984.146;14954 B09984.135;1\
    5173 B09984.147;15558 B09984.137;15222 B09984.148;15602 B09984.139;15817 B09984.238;15874 B099\
    84.141"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-167065) 8388608, degreeTerms% "03597 1;0360\
    0 -1;09242 -1;11326 -1;11509 -1;11858 -1;13653 -1;14980 -1;15160 -1;15552 -1;13752 -1;1498\
    7 -1;15173 -1;15558 -1;15193 -1;15620 -1;15817 -1;15874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03600 B09984.125;09242 B09984.150;11326 B09984.128;11509 B09984.143;11858 B09984.129;13653 B09\
    984.151;14980 B09984.132;15160 B09984.237;15552 B09984.133;13752 B09984.152;14987 B09984.136;1\
    5173 B09984.147;15558 B09984.137;15193 B09984.234;15620 B09984.140;15817 B09984.238;15874 B099\
    84.141"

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-428695) 33554432, degreeTerms% "03597 1;03599 -\
    1;09256 -1;11373 -1;13691 -1;14940 -1;13653 -1;14980 -1;15160 -1;15552 -1;11574 -1;11881 -1;15\
    222 -1;15602 -1;15193 -1;15620 -1;15817 -1;15874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03599 B09984.125;09256 B09984.239;11373 B09984.130;13691 B09984.144;14940 B09984.131;13653 B09\
    984.151;14980 B09984.132;15160 B09984.237;15552 B09984.133;11574 B09984.240;11881 B09984.138;1\
    5222 B09984.148;15602 B09984.139;15193 B09984.234;15620 B09984.140;15817 B09984.238;15874 B099\
    84.141"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03597 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2895387) 67108864, degreeTerms% "03597 1;03598 \
    -1;09343 -1;11394 -1;13719 -1;14954 -1;13752 -1;14987 -1;15173 -1;15558 -1;11574 -1;11881 -1;1\
    5222 -1;15602 -1;15193 -1;15620 -1;15817 -1;15874 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03598 B09984.125;09343 B09984.235;11394 B09984.134;13719 B09984.146;14954 B09984.135;13752 B09\
    984.152;14987 B09984.136;15173 B09984.147;15558 B09984.137;11574 B09984.240;11881 B09984.138;1\
    5222 B09984.148;15602 B09984.139;15193 B09984.234;15620 B09984.140;15817 B09984.238;15874 B099\
    84.141"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-505815) 67108864, degreeTerms% "08507 1;08513 -\
    1;17725 -1;19300 -1;19305 -1;20919 -1;19313 -1;26391 -1;26398 -1;30717 -1;19316 -1;26393 -1;26\
    399 -1;30718 -1;20924 -1;30726 -1;30730 -1;36997 -1;34705 -1;35094 -1;35101 -1;35833 -1;35121 \
    -1;37459 -1;37467 -1;37772 -1;35123 -1;37460 -1;37468 -1;37773 -1;35850 -1;37781 -1;37787 -1;3\
    7845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08513 B09984.126;17725 B09984.157;19300 B09984.158;19305 B09984.159;20919 B09984.160;19313 B09\
    984.161;26391 B09984.162;26398 B09984.163;30717 B09984.164;19316 B09984.165;26393 B09984.166;2\
    6399 B09984.167;30718 B09984.168;20924 B09984.169;30726 B09984.170;30730 B09984.171;36997 B099\
    84.172;34705 B09984.173;35094 B09984.174;35101 B09984.175;35833 B09984.176;35121 B09984.177;37\
    459 B09984.178;37467 B09984.179;37772 B09984.180;35123 B09984.181;37460 B09984.182;37468 B0998\
    4.183;37773 B09984.184;35850 B09984.185;37781 B09984.186;37787 B09984.187;37845 B09984.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (122487) 33554432, degreeTerms% "08507 1;08512 -\
    1;18892 -1;19300 -1;20863 -1;20919 -1;25928 -1;26391 -1;30593 -1;30717 -1;25930 -1;26393 -1;30\
    595 -1;30718 -1;30602 -1;30726 -1;36972 -1;36997 -1;34967 -1;35094 -1;35733 -1;35833 -1;37404 \
    -1;37459 -1;37707 -1;37772 -1;37405 -1;37460 -1;37708 -1;37773 -1;37716 -1;37781 -1;37825 -1;3\
    7845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08512 B09984.126;18892 B09984.189;19300 B09984.158;20863 B09984.190;20919 B09984.160;25928 B09\
    984.191;26391 B09984.162;30593 B09984.192;30717 B09984.164;25930 B09984.193;26393 B09984.166;3\
    0595 B09984.194;30718 B09984.168;30602 B09984.195;30726 B09984.170;36972 B09984.196;36997 B099\
    84.172;34967 B09984.197;35094 B09984.174;35733 B09984.198;35833 B09984.176;37404 B09984.199;37\
    459 B09984.178;37707 B09984.200;37772 B09984.180;37405 B09984.201;37460 B09984.182;37708 B0998\
    4.202;37773 B09984.184;37716 B09984.203;37781 B09984.186;37825 B09984.204;37845 B09984.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-502113) 67108864, degreeTerms% "08507 1;08\
    511 -1;18896 -1;19305 -1;20863 -1;20919 -1;25934 -1;26398 -1;30593 -1;30717 -1;25935 -1;26\
    399 -1;30595 -1;30718 -1;30606 -1;30730 -1;36972 -1;36997 -1;34973 -1;35101 -1;35733 -1;35\
    833 -1;37412 -1;37467 -1;37707 -1;37772 -1;37413 -1;37468 -1;37708 -1;37773 -1;37722 -1;37\
    787 -1;37825 -1;37845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08511 B09984.126;18896 B09984.205;19305 B09984.159;20863 B09984.190;20919 B09984.160;25934 B09\
    984.206;26398 B09984.163;30593 B09984.192;30717 B09984.164;25935 B09984.207;26399 B09984.167;3\
    0595 B09984.194;30718 B09984.168;30606 B09984.208;30730 B09984.171;36972 B09984.196;36997 B099\
    84.172;34973 B09984.209;35101 B09984.175;35733 B09984.198;35833 B09984.176;37412 B09984.210;37\
    467 B09984.179;37707 B09984.200;37772 B09984.180;37413 B09984.211;37468 B09984.183;37708 B0998\
    4.202;37773 B09984.184;37722 B09984.212;37787 B09984.187;37825 B09984.204;37845 B09984.188"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1317) 524288, degreeTerms% "08507 1;08510 \
    -1;18903 -1;19313 -1;25928 -1;26391 -1;25934 -1;26398 -1;30593 -1;30717 -1;20869 -1;20924 \
    -1;30602 -1;30726 -1;30606 -1;30730 -1;36972 -1;36997 -1;34986 -1;35121 -1;37404 -1;37459 \
    -1;37412 -1;37467 -1;37707 -1;37772 -1;35744 -1;35850 -1;37716 -1;37781 -1;37722 -1;37787 \
    -1;37825 -1;37845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08510 B09984.126;18903 B09984.214;19313 B09984.161;25928 B09984.191;26391 B09984.162;25934 B09\
    984.206;26398 B09984.163;30593 B09984.192;30717 B09984.164;20869 B09984.215;20924 B09984.169;3\
    0602 B09984.195;30726 B09984.170;30606 B09984.208;30730 B09984.171;36972 B09984.196;36997 B099\
    84.172;34986 B09984.216;35121 B09984.177;37404 B09984.199;37459 B09984.178;37412 B09984.210;37\
    467 B09984.179;37707 B09984.200;37772 B09984.180;35744 B09984.217;35850 B09984.185;37716 B0998\
    4.203;37781 B09984.186;37722 B09984.212;37787 B09984.187;37825 B09984.204;37845 B09984.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (534229) 67108864, degreeTerms% "08507 1;08509 -\
    1;18906 -1;19316 -1;25930 -1;26393 -1;25935 -1;26399 -1;30595 -1;30718 -1;20869 -1;20924 -1;30\
    602 -1;30726 -1;30606 -1;30730 -1;36972 -1;36997 -1;34988 -1;35123 -1;37405 -1;37460 -1;37413 \
    -1;37468 -1;37708 -1;37773 -1;35744 -1;35850 -1;37716 -1;37781 -1;37722 -1;37787 -1;37825 -1;3\
    7845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08509 B09984.126;18906 B09984.236;19316 B09984.165;25930 B09984.193;26393 B09984.166;25935 B09\
    984.207;26399 B09984.167;30595 B09984.194;30718 B09984.168;20869 B09984.215;20924 B09984.169;3\
    0602 B09984.195;30726 B09984.170;30606 B09984.208;30730 B09984.171;36972 B09984.196;36997 B099\
    84.172;34988 B09984.219;35123 B09984.181;37405 B09984.201;37460 B09984.182;37413 B09984.211;37\
    468 B09984.183;37708 B09984.202;37773 B09984.184;35744 B09984.217;35850 B09984.185;37716 B0998\
    4.203;37781 B09984.186;37722 B09984.212;37787 B09984.187;37825 B09984.204;37845 B09984.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08507 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (183643) 33554432, degreeTerms% "08507 1;08508 -\
    1;34690 -1;34705 -1;34967 -1;35094 -1;34973 -1;35101 -1;35733 -1;35833 -1;34986 -1;35121 -1;37\
    404 -1;37459 -1;37412 -1;37467 -1;37707 -1;37772 -1;34988 -1;35123 -1;37405 -1;37460 -1;37413 \
    -1;37468 -1;37708 -1;37773 -1;35744 -1;35850 -1;37716 -1;37781 -1;37722 -1;37787 -1;37825 -1;3\
    7845 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08508 B09984.126;34690 B09984.218;34705 B09984.173;34967 B09984.197;35094 B09984.174;34973 B09\
    984.209;35101 B09984.175;35733 B09984.198;35833 B09984.176;34986 B09984.216;35121 B09984.177;3\
    7404 B09984.199;37459 B09984.178;37412 B09984.210;37467 B09984.179;37707 B09984.200;37772 B099\
    84.180;34988 B09984.219;35123 B09984.181;37405 B09984.201;37460 B09984.182;37413 B09984.211;37\
    468 B09984.183;37708 B09984.202;37773 B09984.184;35744 B09984.217;35850 B09984.185;37716 B0998\
    4.203;37781 B09984.186;37722 B09984.212;37787 B09984.187;37825 B09984.204;37845 B09984.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08514 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1530845) 67108864, degreeTerms% "08514 1;0\
    8517 -1;17726 -1;19322 -4;20925 -2;26410 -4;30733 -4;36998 -1;34707 -1;35111 -4;35841 -2;3\
    7471 -4;37789 -4;37846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08517 B09984.126;17726 B09984.157;19322 B09984.158;19322 B09984.159;20925 B09984.160;19322 B09\
    984.161;26410 B09984.162;26410 B09984.163;30733 B09984.164;19322 B09984.165;26410 B09984.166;2\
    6410 B09984.167;30733 B09984.168;20925 B09984.169;30733 B09984.170;30733 B09984.171;36998 B099\
    84.172;34707 B09984.173;35111 B09984.174;35111 B09984.175;35841 B09984.176;35111 B09984.177;37\
    471 B09984.178;37471 B09984.179;37789 B09984.180;35111 B09984.181;37471 B09984.182;37471 B0998\
    4.183;37789 B09984.184;35841 B09984.185;37789 B09984.186;37789 B09984.187;37846 B09984.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10128


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08514 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-120093) 33554432, degreeTerms% "08514 1;08516 -\
    1;18907 -1;19322 -1;20871 -1;20925 -1;25940 -2;26410 -2;30610 -3;30733 -3;36973 -1;36998 -1;34\
    976 -1;35111 -1;35735 -1;35841 -1;37416 -2;37471 -2;37724 -3;37789 -3;37826 -1;37846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08516 B09984.241;18907 B09984.189;19322 B09984.158;20871 B09984.190;20925 B09984.160;25940 B09\
    984.191;26410 B09984.162;30610 B09984.192;30733 B09984.164;25940 B09984.193;26410 B09984.166;3\
    0610 B09984.194;30733 B09984.168;30610 B09984.195;30733 B09984.170;36973 B09984.196;36998 B099\
    84.172;34976 B09984.197;35111 B09984.174;35735 B09984.198;35841 B09984.176;37416 B09984.199;37\
    471 B09984.178;37724 B09984.200;37789 B09984.180;37416 B09984.201;37471 B09984.182;37724 B0998\
    4.202;37789 B09984.184;37724 B09984.203;37789 B09984.186;37826 B09984.204;37846 B09984.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-120093) 33554432, degreeTerms% "08514 1;08516 -\
    1;18907 -1;19322 -1;20871 -1;20925 -1;25940 -2;26410 -2;30610 -3;30733 -3;36973 -1;36998 -1;34\
    976 -1;35111 -1;35735 -1;35841 -1;37416 -2;37471 -2;37724 -3;37789 -3;37826 -1;37846 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08514 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-120093) 33554432, degreeTerms% "08514 1;08516 -\
    1;18907 -1;19322 -1;25940 -2;26410 -2;30610 -3;30733 -3;20871 -1;20925 -1;36973 -1;36998 -1;34\
    976 -1;35111 -1;37416 -2;37471 -2;37724 -3;37789 -3;35735 -1;35841 -1;37826 -1;37846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08516 B09984.241;18907 B09984.189;19322 B09984.158;20871 B09984.190;20925 B09984.160;25940 B09\
    984.191;26410 B09984.162;30610 B09984.192;30733 B09984.164;25940 B09984.193;26410 B09984.166;3\
    0610 B09984.194;30733 B09984.168;30610 B09984.195;30733 B09984.170;36973 B09984.196;36998 B099\
    84.172;34976 B09984.197;35111 B09984.174;35735 B09984.198;35841 B09984.176;37416 B09984.199;37\
    471 B09984.178;37724 B09984.200;37789 B09984.180;37416 B09984.201;37471 B09984.182;37724 B0998\
    4.202;37789 B09984.184;37724 B09984.203;37789 B09984.186;37826 B09984.204;37846 B09984.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-120093) 33554432, degreeTerms% "08514 1;08516 -\
    1;18907 -1;19322 -1;25940 -2;26410 -2;30610 -3;30733 -3;20871 -1;20925 -1;36973 -1;36998 -1;34\
    976 -1;35111 -1;37416 -2;37471 -2;37724 -3;37789 -3;35735 -1;35841 -1;37826 -1;37846 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08514 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1742687) 67108864, degreeTerms% "08514 1;08515 \
    -1;34692 -1;34707 -1;34976 -4;35111 -4;35735 -2;35841 -2;37416 -4;37471 -4;37724 -4;37789 -4;3\
    7826 -1;37846 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08515 B09984.126;34692 B09984.218;34707 B09984.173;34976 B09984.197;35111 B09984.174;34976 B09\
    984.209;35111 B09984.175;35735 B09984.198;35841 B09984.176;34976 B09984.216;35111 B09984.177;3\
    7416 B09984.199;37471 B09984.178;37416 B09984.210;37471 B09984.179;37724 B09984.200;37789 B099\
    84.180;34976 B09984.219;35111 B09984.181;37416 B09984.201;37471 B09984.182;37416 B09984.211;37\
    471 B09984.183;37724 B09984.202;37789 B09984.184;35735 B09984.217;35841 B09984.185;37724 B0998\
    4.203;37789 B09984.186;37724 B09984.212;37789 B09984.187;37826 B09984.204;37846 B09984.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (16749) 33554432, degreeTerms% "08518 1;08522 -1;\
    17728 -1;19323 -2;19325 -2;20926 -2;26411 -1;26412 -2;30734 -2;26414 -1;30735 -2;37000 -1;3470\
    9 -1;35114 -2;35115 -2;35844 -2;37474 -1;37475 -2;37793 -2;37476 -1;37794 -2;37848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08522 B09984.126;17728 B09984.157;19323 B09984.158;19325 B09984.159;20926 B09984.160;19323 B09\
    984.161;26411 B09984.162;26412 B09984.227;30734 B09984.164;19325 B09984.165;26412 B09984.166;2\
    6414 B09984.167;30735 B09984.168;20926 B09984.169;30734 B09984.170;30735 B09984.171;37000 B099\
    84.172;34709 B09984.173;35114 B09984.174;35115 B09984.175;35844 B09984.176;35114 B09984.177;37\
    474 B09984.178;37475 B09984.228;37793 B09984.180;35115 B09984.181;37475 B09984.182;37476 B0998\
    4.183;37794 B09984.184;35844 B09984.185;37793 B09984.186;37794 B09984.187;37848 B09984.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-211277) 67108864, degreeTerms% "08518 1;08521 -\
    1;18908 -1;19323 -1;20872 -1;20926 -1;25941 -1;26411 -1;30611 -2;30734 -2;25942 -1;26412 -1;30\
    613 -1;30735 -1;36975 -1;37000 -1;34979 -1;35114 -1;35738 -1;35844 -1;37419 -1;37474 -1;37728 \
    -2;37793 -2;37420 -1;37475 -1;37729 -1;37794 -1;37828 -1;37848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08521 B09984.229;18908 B09984.189;19323 B09984.158;20872 B09984.190;20926 B09984.160;25941 B09\
    984.191;26411 B09984.162;30611 B09984.192;30734 B09984.164;25942 B09984.193;26412 B09984.166;3\
    0613 B09984.194;30735 B09984.168;30611 B09984.195;30734 B09984.170;36975 B09984.196;37000 B099\
    84.172;34979 B09984.197;35114 B09984.174;35738 B09984.198;35844 B09984.176;37419 B09984.199;37\
    474 B09984.178;37728 B09984.200;37793 B09984.180;37420 B09984.201;37475 B09984.182;37729 B0998\
    4.202;37794 B09984.184;37728 B09984.203;37793 B09984.186;37828 B09984.204;37848 B09984.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-552955) 67108864, degreeTerms% "08518 1;08520 -\
    1;18910 -1;19325 -1;20872 -1;20926 -1;25942 -1;26412 -1;30611 -1;30734 -1;25944 -1;26414 -1;30\
    613 -2;30735 -2;36975 -1;37000 -1;34980 -1;35115 -1;35738 -1;35844 -1;37420 -1;37475 -1;37728 \
    -1;37793 -1;37421 -1;37476 -1;37729 -2;37794 -2;37828 -1;37848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08520 B09984.229;18910 B09984.205;19325 B09984.159;20872 B09984.190;20926 B09984.160;25942 B09\
    984.230;26412 B09984.227;30611 B09984.192;30734 B09984.164;25944 B09984.207;26414 B09984.167;3\
    0613 B09984.194;30735 B09984.168;30613 B09984.208;30735 B09984.171;36975 B09984.196;37000 B099\
    84.172;34980 B09984.209;35115 B09984.175;35738 B09984.198;35844 B09984.176;37420 B09984.231;37\
    475 B09984.228;37728 B09984.200;37793 B09984.180;37421 B09984.211;37476 B09984.183;37729 B0998\
    4.202;37794 B09984.184;37729 B09984.212;37794 B09984.187;37828 B09984.204;37848 B09984.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-211277) 67108864, degreeTerms% "08518 1;08521 -\
    1;18908 -1;19323 -1;25941 -1;26411 -1;25942 -1;26412 -1;30611 -2;30734 -2;20872 -1;20926 -1;30\
    613 -1;30735 -1;36975 -1;37000 -1;34979 -1;35114 -1;37419 -1;37474 -1;37420 -1;37475 -1;37728 \
    -2;37793 -2;35738 -1;35844 -1;37729 -1;37794 -1;37828 -1;37848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08521 B09984.229;18908 B09984.189;19323 B09984.158;20872 B09984.190;20926 B09984.160;25941 B09\
    984.191;26411 B09984.162;30611 B09984.192;30734 B09984.164;25942 B09984.193;26412 B09984.166;3\
    0613 B09984.194;30735 B09984.168;30611 B09984.195;30734 B09984.170;36975 B09984.196;37000 B099\
    84.172;34979 B09984.197;35114 B09984.174;35738 B09984.198;35844 B09984.176;37419 B09984.199;37\
    474 B09984.178;37728 B09984.200;37793 B09984.180;37420 B09984.201;37475 B09984.182;37729 B0998\
    4.202;37794 B09984.184;37728 B09984.203;37793 B09984.186;37828 B09984.204;37848 B09984.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-552955) 67108864, degreeTerms% "08518 1;08520 -\
    1;18910 -1;19325 -1;25942 -1;26412 -1;25944 -1;26414 -1;30613 -2;30735 -2;20872 -1;20926 -1;30\
    611 -1;30734 -1;36975 -1;37000 -1;34980 -1;35115 -1;37420 -1;37475 -1;37421 -1;37476 -1;37729 \
    -2;37794 -2;35738 -1;35844 -1;37728 -1;37793 -1;37828 -1;37848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08520 B09984.229;18910 B09984.205;19325 B09984.159;20872 B09984.190;20926 B09984.160;25942 B09\
    984.230;26412 B09984.227;30611 B09984.192;30734 B09984.164;25944 B09984.207;26414 B09984.167;3\
    0613 B09984.194;30735 B09984.168;30613 B09984.208;30735 B09984.171;36975 B09984.196;37000 B099\
    84.172;34980 B09984.209;35115 B09984.175;35738 B09984.198;35844 B09984.176;37420 B09984.231;37\
    475 B09984.228;37728 B09984.200;37793 B09984.180;37421 B09984.211;37476 B09984.183;37729 B0998\
    4.202;37794 B09984.184;37729 B09984.212;37794 B09984.187;37828 B09984.204;37848 B09984.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08518 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2197807) 67108864, degreeTerms% "08518 1;0\
    8519 -1;34693 -1;34709 -1;34979 -2;35114 -2;34980 -2;35115 -2;35738 -2;35844 -2;37419 -1;3\
    7474 -1;37420 -2;37475 -2;37728 -2;37793 -2;37421 -1;37476 -1;37729 -2;37794 -2;37828 -1;3\
    7848 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08519 B09984.126;34693 B09984.218;34709 B09984.173;34979 B09984.197;35114 B09984.174;34980 B09\
    984.209;35115 B09984.175;35738 B09984.198;35844 B09984.176;34979 B09984.216;35114 B09984.177;3\
    7419 B09984.199;37474 B09984.178;37420 B09984.231;37475 B09984.228;37728 B09984.200;37793 B099\
    84.180;34980 B09984.219;35115 B09984.181;37420 B09984.201;37475 B09984.182;37421 B09984.211;37\
    476 B09984.183;37729 B09984.202;37794 B09984.184;35738 B09984.217;35844 B09984.185;37728 B0998\
    4.203;37793 B09984.186;37729 B09984.212;37794 B09984.187;37828 B09984.204;37848 B09984.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-160337) 67108864, degreeTerms% "03612 1;03615 \
    -1;08527 -1;11427 -2;11474 -2;11887 -2;15049 -1;15075 -2;15638 -2;15125 -1;15682 -2;15878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03615 B09984.125;08527 B09984.126;11427 B09984.127;11474 B09984.128;11887 B09984.129;11427 B09\
    984.130;15049 B09984.131;15075 B09984.224;15638 B09984.133;11474 B09984.134;15075 B09984.135;1\
    5125 B09984.136;15682 B09984.137;11887 B09984.138;15638 B09984.139;15682 B09984.140;15878 B099\
    84.242"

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
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-94167) 67108864, degreeTerms% "03612 1;03614 -\
    1;09222 -1;11427 -1;11529 -1;11887 -1;13626 -1;15049 -1;15129 -2;15638 -2;13726 -1;15075 -1;15\
    200 -1;15682 -1;15799 -1;15878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03614 B09984.225;09222 B09984.142;11427 B09984.127;11529 B09984.143;11887 B09984.129;13626 B09\
    984.144;15049 B09984.131;15129 B09984.232;15638 B09984.133;13726 B09984.146;15075 B09984.135;1\
    5200 B09984.243;15682 B09984.137;15129 B09984.148;15638 B09984.139;15799 B09984.244;15878 B099\
    84.242"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5) 67108864, degreeTerms% "03612 1;03613 -1;09\
    350 -1;11474 -1;11529 -1;11887 -1;13726 -1;15075 -1;15129 -1;15638 -1;13824 -1;15125 -1;15200 \
    -2;15682 -2;15799 -1;15878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03613 B09984.225;09350 B09984.150;11474 B09984.128;11529 B09984.143;11887 B09984.129;13726 B09\
    984.226;15075 B09984.224;15129 B09984.232;15638 B09984.133;13824 B09984.152;15125 B09984.136;1\
    5200 B09984.243;15682 B09984.137;15200 B09984.234;15682 B09984.140;15799 B09984.244;15878 B099\
    84.242"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-94167) 67108864, degreeTerms% "03612 1;03614 -\
    1;09222 -1;11427 -1;13626 -1;15049 -1;13726 -1;15075 -1;15129 -2;15638 -2;11529 -1;11887 -1;15\
    200 -1;15682 -1;15799 -1;15878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03614 B09984.225;09222 B09984.142;11427 B09984.127;11529 B09984.143;11887 B09984.129;13626 B09\
    984.144;15049 B09984.131;15129 B09984.232;15638 B09984.133;13726 B09984.146;15075 B09984.135;1\
    5200 B09984.243;15682 B09984.137;15129 B09984.148;15638 B09984.139;15799 B09984.244;15878 B099\
    84.242"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03612 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-5) 67108864, degreeTerms% "03612 1;03613 -1;09\
    350 -1;11474 -1;13726 -1;15075 -1;13824 -1;15125 -1;15200 -2;15682 -2;11529 -1;11887 -1;15129 \
    -1;15638 -1;15799 -1;15878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03613 B09984.225;09350 B09984.150;11474 B09984.128;11529 B09984.143;11887 B09984.129;13726 B09\
    984.226;15075 B09984.224;15129 B09984.232;15638 B09984.133;13824 B09984.152;15125 B09984.136;1\
    5200 B09984.243;15682 B09984.137;15200 B09984.234;15682 B09984.140;15799 B09984.244;15878 B099\
    84.242"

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

end EN.Certificate.ReplayDegreeRows.Rows10128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10144


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-496673) 67108864, degreeTerms% "08523 1;08527 -\
    1;17729 -1;19326 -2;19333 -2;20927 -2;26415 -1;26419 -2;30737 -2;26427 -1;30744 -2;37006 -1;34\
    711 -1;35129 -2;35134 -2;35857 -2;37488 -1;37491 -2;37810 -2;37494 -1;37814 -2;37849 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08527 B09984.126;17729 B09984.157;19326 B09984.158;19333 B09984.159;20927 B09984.160;19326 B09\
    984.161;26415 B09984.162;26419 B09984.227;30737 B09984.164;19333 B09984.165;26419 B09984.166;2\
    6427 B09984.167;30744 B09984.168;20927 B09984.169;30737 B09984.170;30744 B09984.171;37006 B099\
    84.172;34711 B09984.173;35129 B09984.174;35134 B09984.175;35857 B09984.176;35129 B09984.177;37\
    488 B09984.178;37491 B09984.228;37810 B09984.180;35134 B09984.181;37491 B09984.182;37494 B0998\
    4.183;37814 B09984.184;35857 B09984.185;37810 B09984.186;37814 B09984.187;37849 B09984.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (416625) 67108864, degreeTerms% "08523 1;0852\
    6 -1;18911 -1;19326 -1;20874 -1;20927 -1;25945 -1;26415 -1;30615 -2;30737 -2;25949 -1;2641\
    9 -1;30627 -1;30744 -1;36981 -1;37006 -1;34994 -1;35129 -1;35751 -1;35857 -1;37433 -1;3748\
    8 -1;37745 -2;37810 -2;37436 -1;37491 -1;37749 -1;37814 -1;37829 -1;37849 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08526 B09984.229;18911 B09984.189;19326 B09984.158;20874 B09984.190;20927 B09984.160;25945 B09\
    984.191;26415 B09984.162;30615 B09984.192;30737 B09984.164;25949 B09984.193;26419 B09984.166;3\
    0627 B09984.194;30744 B09984.168;30615 B09984.195;30737 B09984.170;36981 B09984.196;37006 B099\
    84.172;34994 B09984.197;35129 B09984.174;35751 B09984.198;35857 B09984.176;37433 B09984.199;37\
    488 B09984.178;37745 B09984.200;37810 B09984.180;37436 B09984.201;37491 B09984.182;37749 B0998\
    4.202;37814 B09984.184;37745 B09984.203;37810 B09984.186;37829 B09984.204;37849 B09984.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (8583) 8388608, degreeTerms% "08523 1;08525 -1;18\
    918 -1;19333 -1;20874 -1;20927 -1;25949 -1;26419 -1;30615 -1;30737 -1;25957 -1;26427 -1;30627 \
    -2;30744 -2;36981 -1;37006 -1;34999 -1;35134 -1;35751 -1;35857 -1;37436 -1;37491 -1;37745 -1;3\
    7810 -1;37439 -1;37494 -1;37749 -2;37814 -2;37829 -1;37849 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08525 B09984.229;18918 B09984.205;19333 B09984.159;20874 B09984.190;20927 B09984.160;25949 B09\
    984.230;26419 B09984.227;30615 B09984.192;30737 B09984.164;25957 B09984.207;26427 B09984.167;3\
    0627 B09984.194;30744 B09984.168;30627 B09984.208;30744 B09984.171;36981 B09984.196;37006 B099\
    84.172;34999 B09984.209;35134 B09984.175;35751 B09984.198;35857 B09984.176;37436 B09984.231;37\
    491 B09984.228;37745 B09984.200;37810 B09984.180;37439 B09984.211;37494 B09984.183;37749 B0998\
    4.202;37814 B09984.184;37749 B09984.212;37814 B09984.187;37829 B09984.204;37849 B09984.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (416625) 67108864, degreeTerms% "08523 1;0852\
    6 -1;18911 -1;19326 -1;25945 -1;26415 -1;25949 -1;26419 -1;30615 -2;30737 -2;20874 -1;2092\
    7 -1;30627 -1;30744 -1;36981 -1;37006 -1;34994 -1;35129 -1;37433 -1;37488 -1;37436 -1;3749\
    1 -1;37745 -2;37810 -2;35751 -1;35857 -1;37749 -1;37814 -1;37829 -1;37849 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08526 B09984.229;18911 B09984.189;19326 B09984.158;20874 B09984.190;20927 B09984.160;25945 B09\
    984.191;26415 B09984.162;30615 B09984.192;30737 B09984.164;25949 B09984.193;26419 B09984.166;3\
    0627 B09984.194;30744 B09984.168;30615 B09984.195;30737 B09984.170;36981 B09984.196;37006 B099\
    84.172;34994 B09984.197;35129 B09984.174;35751 B09984.198;35857 B09984.176;37433 B09984.199;37\
    488 B09984.178;37745 B09984.200;37810 B09984.180;37436 B09984.201;37491 B09984.182;37749 B0998\
    4.202;37814 B09984.184;37745 B09984.203;37810 B09984.186;37829 B09984.204;37849 B09984.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (8583) 8388608, degreeTerms% "08523 1;08525 -1;18\
    918 -1;19333 -1;25949 -1;26419 -1;25957 -1;26427 -1;30627 -2;30744 -2;20874 -1;20927 -1;30615 \
    -1;30737 -1;36981 -1;37006 -1;34999 -1;35134 -1;37436 -1;37491 -1;37439 -1;37494 -1;37749 -2;3\
    7814 -2;35751 -1;35857 -1;37745 -1;37810 -1;37829 -1;37849 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08525 B09984.229;18918 B09984.205;19333 B09984.159;20874 B09984.190;20927 B09984.160;25949 B09\
    984.230;26419 B09984.227;30615 B09984.192;30737 B09984.164;25957 B09984.207;26427 B09984.167;3\
    0627 B09984.194;30744 B09984.168;30627 B09984.208;30744 B09984.171;36981 B09984.196;37006 B099\
    84.172;34999 B09984.209;35134 B09984.175;35751 B09984.198;35857 B09984.176;37436 B09984.231;37\
    491 B09984.228;37745 B09984.200;37810 B09984.180;37439 B09984.211;37494 B09984.183;37749 B0998\
    4.202;37814 B09984.184;37749 B09984.212;37814 B09984.187;37829 B09984.204;37849 B09984.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08523 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-388661) 33554432, degreeTerms% "08523 1;08524 -\
    1;34695 -1;34711 -1;34994 -2;35129 -2;34999 -2;35134 -2;35751 -2;35857 -2;37433 -1;37488 -1;37\
    436 -2;37491 -2;37745 -2;37810 -2;37439 -1;37494 -1;37749 -2;37814 -2;37829 -1;37849 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08524 B09984.126;34695 B09984.218;34711 B09984.173;34994 B09984.197;35129 B09984.174;34999 B09\
    984.209;35134 B09984.175;35751 B09984.198;35857 B09984.176;34994 B09984.216;35129 B09984.177;3\
    7433 B09984.199;37488 B09984.178;37436 B09984.231;37491 B09984.228;37745 B09984.200;37810 B099\
    84.180;34999 B09984.219;35134 B09984.181;37436 B09984.201;37491 B09984.182;37439 B09984.211;37\
    494 B09984.183;37749 B09984.202;37814 B09984.184;35751 B09984.217;35857 B09984.185;37745 B0998\
    4.203;37810 B09984.186;37749 B09984.212;37814 B09984.187;37829 B09984.204;37849 B09984.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03627 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-618437) 67108864, degreeTerms% "03627 1;03631 -\
    1;08533 -1;11433 -1;11480 -1;11893 -1;11447 -2;15056 -2;15101 -2;15651 -2;11898 -1;15657 -1;15\
    687 -1;15883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03631 B09984.125;08533 B09984.126;11433 B09984.127;11480 B09984.128;11893 B09984.129;11447 B09\
    984.130;15056 B09984.131;15101 B09984.224;15651 B09984.133;11447 B09984.134;15056 B09984.135;1\
    5101 B09984.245;15651 B09984.137;11898 B09984.138;15657 B09984.139;15687 B09984.140;15883 B099\
    84.242"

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
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03627 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-136933) 16777216, degreeTerms% "03627 1;03630 -\
    1;09228 -1;11433 -1;11535 -1;11893 -1;13639 -2;15056 -2;15141 -2;15651 -2;15155 -1;15657 -1;15\
    803 -1;15883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03630 B09984.125;09228 B09984.142;11433 B09984.127;11535 B09984.143;11893 B09984.129;13639 B09\
    984.144;15056 B09984.131;15141 B09984.232;15651 B09984.133;13639 B09984.146;15056 B09984.135;1\
    5141 B09984.243;15651 B09984.137;15155 B09984.148;15657 B09984.139;15803 B09984.244;15883 B099\
    84.242"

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
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03627 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1513797) 67108864, degreeTerms% "03627 1;03629 \
    -1;09356 -1;11480 -1;11535 -1;11893 -1;13766 -2;15101 -2;15141 -2;15651 -2;15212 -1;15687 -1;1\
    5803 -1;15883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03629 B09984.125;09356 B09984.150;11480 B09984.128;11535 B09984.143;11893 B09984.129;13766 B09\
    984.226;15101 B09984.224;15141 B09984.232;15651 B09984.133;13766 B09984.246;15101 B09984.245;1\
    5141 B09984.243;15651 B09984.137;15212 B09984.234;15687 B09984.140;15803 B09984.244;15883 B099\
    84.242"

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
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03627 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-67241) 67108864, degreeTerms% "03627 1;0362\
    8 -1;09263 -1;11447 -1;13639 -1;15056 -1;13766 -1;15101 -1;15141 -1;15651 -1;11549 -1;1189\
    8 -1;15155 -1;15657 -1;15212 -1;15687 -1;15803 -1;15883 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03628 B09984.154;09263 B09984.155;11447 B09984.130;13639 B09984.144;15056 B09984.131;13766 B09\
    984.226;15101 B09984.224;15141 B09984.232;15651 B09984.133;11549 B09984.156;11898 B09984.138;1\
    5155 B09984.148;15657 B09984.139;15212 B09984.234;15687 B09984.140;15803 B09984.244;15883 B099\
    84.242"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-67241) 67108864, degreeTerms% "03627 1;03628 -\
    1;09263 -1;11447 -1;13639 -1;15056 -1;13766 -1;15101 -1;15141 -1;15651 -1;11549 -1;11898 -1;15\
    155 -1;15657 -1;15212 -1;15687 -1;15803 -1;15883 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2770141) 67108864, degreeTerms% "08528 1;0\
    8533 -1;17730 -1;19327 -1;19334 -1;20928 -1;19329 -2;26416 -2;26423 -2;30739 -2;20929 -1;3\
    0740 -1;30745 -1;37007 -1;34712 -1;35130 -1;35135 -1;35858 -1;35131 -2;37489 -2;37493 -2;3\
    7811 -2;35859 -1;37812 -1;37815 -1;37850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08533 B09984.126;17730 B09984.157;19327 B09984.158;19334 B09984.159;20928 B09984.160;19329 B09\
    984.161;26416 B09984.162;26423 B09984.227;30739 B09984.164;19329 B09984.165;26416 B09984.166;2\
    6423 B09984.247;30739 B09984.168;20929 B09984.169;30740 B09984.170;30745 B09984.171;37007 B099\
    84.172;34712 B09984.173;35130 B09984.174;35135 B09984.175;35858 B09984.176;35131 B09984.177;37\
    489 B09984.178;37493 B09984.228;37811 B09984.180;35131 B09984.181;37489 B09984.182;37493 B0998\
    4.248;37811 B09984.184;35859 B09984.185;37812 B09984.186;37815 B09984.187;37850 B09984.188"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (431021) 67108864, degreeTerms% "08528 1;08532 -\
    1;18912 -1;19327 -1;20875 -1;20928 -1;25946 -2;26416 -2;30617 -2;30739 -2;30618 -1;30740 -1;36\
    982 -1;37007 -1;34995 -1;35130 -1;35752 -1;35858 -1;37434 -2;37489 -2;37746 -2;37811 -2;37747 \
    -1;37812 -1;37830 -1;37850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08532 B09984.126;18912 B09984.189;19327 B09984.158;20875 B09984.190;20928 B09984.160;25946 B09\
    984.191;26416 B09984.162;30617 B09984.192;30739 B09984.164;25946 B09984.193;26416 B09984.166;3\
    0617 B09984.194;30739 B09984.168;30618 B09984.195;30740 B09984.170;36982 B09984.196;37007 B099\
    84.172;34995 B09984.197;35130 B09984.174;35752 B09984.198;35858 B09984.176;37434 B09984.199;37\
    489 B09984.178;37746 B09984.200;37811 B09984.180;37434 B09984.201;37489 B09984.182;37746 B0998\
    4.202;37811 B09984.184;37747 B09984.203;37812 B09984.186;37830 B09984.204;37850 B09984.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (254233) 67108864, degreeTerms% "08528 1;08531 -\
    1;18919 -1;19334 -1;20875 -1;20928 -1;25953 -2;26423 -2;30617 -2;30739 -2;30628 -1;30745 -1;36\
    982 -1;37007 -1;35000 -1;35135 -1;35752 -1;35858 -1;37438 -2;37493 -2;37746 -2;37811 -2;37750 \
    -1;37815 -1;37830 -1;37850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08531 B09984.126;18919 B09984.205;19334 B09984.159;20875 B09984.190;20928 B09984.160;25953 B09\
    984.230;26423 B09984.227;30617 B09984.192;30739 B09984.164;25953 B09984.249;26423 B09984.247;3\
    0617 B09984.194;30739 B09984.168;30628 B09984.208;30745 B09984.171;36982 B09984.196;37007 B099\
    84.172;35000 B09984.209;35135 B09984.175;35752 B09984.198;35858 B09984.176;37438 B09984.231;37\
    493 B09984.228;37746 B09984.200;37811 B09984.180;37438 B09984.250;37493 B09984.248;37746 B0998\
    4.202;37811 B09984.184;37750 B09984.212;37815 B09984.187;37830 B09984.204;37850 B09984.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (9035) 33554432, degreeTerms% "08528 1;0853\
    0 -1;18914 -1;19329 -1;25946 -1;26416 -1;25953 -1;26423 -1;30617 -1;30739 -1;20877 -1;2092\
    9 -1;30618 -1;30740 -1;30628 -1;30745 -1;36982 -1;37007 -1;34996 -1;35131 -1;37434 -1;3748\
    9 -1;37438 -1;37493 -1;37746 -1;37811 -1;35753 -1;35859 -1;37747 -1;37812 -1;37750 -1;3781\
    5 -1;37830 -1;37850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08530 B09984.213;18914 B09984.214;19329 B09984.161;25946 B09984.191;26416 B09984.162;25953 B09\
    984.230;26423 B09984.227;30617 B09984.192;30739 B09984.164;20877 B09984.215;20929 B09984.169;3\
    0618 B09984.195;30740 B09984.170;30628 B09984.208;30745 B09984.171;36982 B09984.196;37007 B099\
    84.172;34996 B09984.216;35131 B09984.177;37434 B09984.199;37489 B09984.178;37438 B09984.231;37\
    493 B09984.228;37746 B09984.200;37811 B09984.180;35753 B09984.217;35859 B09984.185;37747 B0998\
    4.203;37812 B09984.186;37750 B09984.212;37815 B09984.187;37830 B09984.204;37850 B09984.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (9035) 33554432, degreeTerms% "08528 1;0853\
    0 -1;18914 -1;19329 -1;25946 -1;26416 -1;25953 -1;26423 -1;30617 -1;30739 -1;20877 -1;2092\
    9 -1;30618 -1;30740 -1;30628 -1;30745 -1;36982 -1;37007 -1;34996 -1;35131 -1;37434 -1;3748\
    9 -1;37438 -1;37493 -1;37746 -1;37811 -1;35753 -1;35859 -1;37747 -1;37812 -1;37750 -1;3781\
    5 -1;37830 -1;37850 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows10144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10160


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08528 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-326163) 16777216, degreeTerms% "08528 1;08529 -\
    1;34696 -1;34712 -1;34995 -1;35130 -1;35000 -1;35135 -1;35752 -1;35858 -1;34996 -2;35131 -2;37\
    434 -2;37489 -2;37438 -2;37493 -2;37746 -2;37811 -2;35753 -1;35859 -1;37747 -1;37812 -1;37750 \
    -1;37815 -1;37830 -1;37850 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08529 B09984.126;34696 B09984.218;34712 B09984.173;34995 B09984.197;35130 B09984.174;35000 B09\
    984.209;35135 B09984.175;35752 B09984.198;35858 B09984.176;34996 B09984.216;35131 B09984.177;3\
    7434 B09984.199;37489 B09984.178;37438 B09984.231;37493 B09984.228;37746 B09984.200;37811 B099\
    84.180;34996 B09984.219;35131 B09984.181;37434 B09984.201;37489 B09984.182;37438 B09984.250;37\
    493 B09984.248;37746 B09984.202;37811 B09984.184;35753 B09984.217;35859 B09984.185;37747 B0998\
    4.203;37812 B09984.186;37750 B09984.212;37815 B09984.187;37830 B09984.204;37850 B09984.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (13501) 33554432, degreeTerms% "03638 1;03640 -1;\
    08537 -1;11454 -4;11903 -2;15068 -2;15087 -2;15669 -4;15886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03640 B09984.125;08537 B09984.126;11454 B09984.127;11454 B09984.251;11903 B09984.129;11454 B09\
    984.130;15068 B09984.131;15087 B09984.132;15669 B09984.133;11454 B09984.252;15087 B09984.135;1\
    5068 B09984.136;15669 B09984.253;11903 B09984.138;15669 B09984.139;15669 B09984.254;15886 B099\
    84.242"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-383553) 33554432, degreeTerms% "03638 1;03639 -\
    1;09270 -1;11454 -1;11554 -1;11903 -1;13659 -1;15068 -1;15165 -3;15669 -3;13739 -1;15087 -1;15\
    813 -1;15886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03639 B09984.255;09270 B09984.142;11454 B09984.127;11554 B09984.143;11903 B09984.129;13659 B09\
    984.144;15068 B09984.131;15165 B09984.232;15669 B09984.133;13739 B09984.146;15087 B09984.135;1\
    5165 B09984.256;15669 B09984.253;15165 B09984.148;15669 B09984.139;15813 B09984.244;15886 B099\
    84.242"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-383553) 33554432, degreeTerms% "03638 1;03639 -\
    1;09270 -1;11454 -1;11554 -1;11903 -1;13739 -1;15087 -1;15165 -3;15669 -3;13659 -1;15068 -1;15\
    813 -1;15886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03639 B09984.255;09270 B09984.142;11454 B09984.127;11554 B09984.143;11903 B09984.129;13659 B09\
    984.144;15068 B09984.131;15165 B09984.232;15669 B09984.133;13739 B09984.146;15087 B09984.135;1\
    5165 B09984.256;15669 B09984.253;15165 B09984.148;15669 B09984.139;15813 B09984.244;15886 B099\
    84.242"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-383553) 33554432, degreeTerms% "03638 1;03639 -\
    1;09270 -1;11454 -1;13659 -1;15068 -1;13739 -1;15087 -1;15165 -3;15669 -3;11554 -1;11903 -1;15\
    813 -1;15886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03639 B09984.255;09270 B09984.142;11454 B09984.127;11554 B09984.143;11903 B09984.129;13659 B09\
    984.144;15068 B09984.131;15165 B09984.232;15669 B09984.133;13739 B09984.146;15087 B09984.135;1\
    5165 B09984.256;15669 B09984.253;15165 B09984.148;15669 B09984.139;15813 B09984.244;15886 B099\
    84.242"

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
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (2, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03638 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-383553) 33554432, degreeTerms% "03638 1;03639 -\
    1;09270 -1;11454 -1;13739 -1;15087 -1;13659 -1;15068 -1;15165 -3;15669 -3;11554 -1;11903 -1;15\
    813 -1;15886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03639 B09984.255;09270 B09984.142;11454 B09984.127;11554 B09984.143;11903 B09984.129;13659 B09\
    984.144;15068 B09984.131;15165 B09984.232;15669 B09984.133;13739 B09984.146;15087 B09984.135;1\
    5165 B09984.256;15669 B09984.253;15165 B09984.148;15669 B09984.139;15813 B09984.244;15886 B099\
    84.242"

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
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-525759) 67108864, degreeTerms% "08534 1;08537 -\
    1;17731 -1;19330 -4;20930 -2;26418 -2;26421 -2;30742 -4;37008 -1;34713 -1;35132 -4;35860 -2;37\
    490 -2;37492 -2;37813 -4;37851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08537 B09984.126;17731 B09984.157;19330 B09984.158;19330 B09984.257;20930 B09984.160;19330 B09\
    984.161;26418 B09984.162;26421 B09984.163;30742 B09984.164;19330 B09984.258;26421 B09984.166;2\
    6418 B09984.167;30742 B09984.259;20930 B09984.169;30742 B09984.170;30742 B09984.260;37008 B099\
    84.172;34713 B09984.173;35132 B09984.174;35132 B09984.261;35860 B09984.176;35132 B09984.177;37\
    490 B09984.178;37492 B09984.179;37813 B09984.180;35132 B09984.262;37492 B09984.182;37490 B0998\
    4.183;37813 B09984.263;35860 B09984.185;37813 B09984.186;37813 B09984.264;37851 B09984.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (183103) 67108864, degreeTerms% "08534 1;0853\
    6 -1;18915 -1;19330 -1;20878 -1;20930 -1;25948 -1;26418 -1;30620 -3;30742 -3;25951 -1;2642\
    1 -1;36983 -1;37008 -1;34997 -1;35132 -1;35754 -1;35860 -1;37435 -1;37490 -1;37748 -3;3781\
    3 -3;37437 -1;37492 -1;37831 -1;37851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08536 B09984.241;18915 B09984.189;19330 B09984.158;20878 B09984.190;20930 B09984.160;25948 B09\
    984.191;26418 B09984.162;30620 B09984.192;30742 B09984.164;25951 B09984.193;26421 B09984.166;3\
    0620 B09984.265;30742 B09984.259;30620 B09984.195;30742 B09984.170;36983 B09984.196;37008 B099\
    84.172;34997 B09984.197;35132 B09984.174;35754 B09984.198;35860 B09984.176;37435 B09984.199;37\
    490 B09984.178;37748 B09984.200;37813 B09984.180;37437 B09984.201;37492 B09984.182;37748 B0998\
    4.266;37813 B09984.263;37748 B09984.203;37813 B09984.186;37831 B09984.204;37851 B09984.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (183103) 67108864, degreeTerms% "08534 1;0853\
    6 -1;18915 -1;19330 -1;20878 -1;20930 -1;25951 -1;26421 -1;30620 -3;30742 -3;25948 -1;2641\
    8 -1;36983 -1;37008 -1;34997 -1;35132 -1;35754 -1;35860 -1;37437 -1;37492 -1;37748 -3;3781\
    3 -3;37435 -1;37490 -1;37831 -1;37851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08536 B09984.241;18915 B09984.189;19330 B09984.158;20878 B09984.190;20930 B09984.160;25948 B09\
    984.191;26418 B09984.162;30620 B09984.192;30742 B09984.164;25951 B09984.193;26421 B09984.166;3\
    0620 B09984.265;30742 B09984.259;30620 B09984.195;30742 B09984.170;36983 B09984.196;37008 B099\
    84.172;34997 B09984.197;35132 B09984.174;35754 B09984.198;35860 B09984.176;37435 B09984.199;37\
    490 B09984.178;37748 B09984.200;37813 B09984.180;37437 B09984.201;37492 B09984.182;37748 B0998\
    4.266;37813 B09984.263;37748 B09984.203;37813 B09984.186;37831 B09984.204;37851 B09984.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (183103) 67108864, degreeTerms% "08534 1;0853\
    6 -1;18915 -1;19330 -1;25948 -1;26418 -1;25951 -1;26421 -1;30620 -3;30742 -3;20878 -1;2093\
    0 -1;36983 -1;37008 -1;34997 -1;35132 -1;37435 -1;37490 -1;37437 -1;37492 -1;37748 -3;3781\
    3 -3;35754 -1;35860 -1;37831 -1;37851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08536 B09984.241;18915 B09984.189;19330 B09984.158;20878 B09984.190;20930 B09984.160;25948 B09\
    984.191;26418 B09984.162;30620 B09984.192;30742 B09984.164;25951 B09984.193;26421 B09984.166;3\
    0620 B09984.265;30742 B09984.259;30620 B09984.195;30742 B09984.170;36983 B09984.196;37008 B099\
    84.172;34997 B09984.197;35132 B09984.174;35754 B09984.198;35860 B09984.176;37435 B09984.199;37\
    490 B09984.178;37748 B09984.200;37813 B09984.180;37437 B09984.201;37492 B09984.182;37748 B0998\
    4.266;37813 B09984.263;37748 B09984.203;37813 B09984.186;37831 B09984.204;37851 B09984.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (183103) 67108864, degreeTerms% "08534 1;08536 -\
    1;18915 -1;19330 -1;25951 -1;26421 -1;25948 -1;26418 -1;30620 -3;30742 -3;20878 -1;20930 -1;36\
    983 -1;37008 -1;34997 -1;35132 -1;37437 -1;37492 -1;37435 -1;37490 -1;37748 -3;37813 -3;35754 \
    -1;35860 -1;37831 -1;37851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08536 B09984.241;18915 B09984.189;19330 B09984.158;20878 B09984.190;20930 B09984.160;25948 B09\
    984.191;26418 B09984.162;30620 B09984.192;30742 B09984.164;25951 B09984.193;26421 B09984.166;3\
    0620 B09984.265;30742 B09984.259;30620 B09984.195;30742 B09984.170;36983 B09984.196;37008 B099\
    84.172;34997 B09984.197;35132 B09984.174;35754 B09984.198;35860 B09984.176;37435 B09984.199;37\
    490 B09984.178;37748 B09984.200;37813 B09984.180;37437 B09984.201;37492 B09984.182;37748 B0998\
    4.266;37813 B09984.263;37748 B09984.203;37813 B09984.186;37831 B09984.204;37851 B09984.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08534 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-590311) 33554432, degreeTerms% "08534 1;08535 \
    -1;34697 -1;34713 -1;34997 -4;35132 -4;35754 -2;35860 -2;37435 -2;37490 -2;37437 -2;37492 -2;3\
    7748 -4;37813 -4;37831 -1;37851 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08535 B09984.126;34697 B09984.218;34713 B09984.173;34997 B09984.197;35132 B09984.174;34997 B09\
    984.267;35132 B09984.261;35754 B09984.198;35860 B09984.176;34997 B09984.216;35132 B09984.177;3\
    7435 B09984.199;37490 B09984.178;37437 B09984.210;37492 B09984.179;37748 B09984.200;37813 B099\
    84.180;34997 B09984.268;35132 B09984.262;37437 B09984.201;37492 B09984.182;37435 B09984.211;37\
    490 B09984.183;37748 B09984.266;37813 B09984.263;35754 B09984.217;35860 B09984.185;37748 B0998\
    4.203;37813 B09984.186;37748 B09984.269;37813 B09984.264;37831 B09984.204;37851 B09984.188"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02150 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1251613) 33554432, degreeTerms% "02150 1;02151 \
    -1;08543 -1;10034 -2;11069 -1;12339 -1;12711 -2;13444 -1;12797 -1;13567 -2;14007 -1;12930 -1;1\
    3770 -2;14283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02151 B09984.270;08543 B09984.271;12339 B09984.272;10034 B09984.273;12711 B09984.274;10034 B09\
    984.275;12711 B09984.276;11069 B09984.277;13444 B09984.278;12797 B09984.279;12930 B09984.280;1\
    3567 B09984.281;13770 B09984.282;13567 B09984.283;13770 B09984.284;14007 B09984.285;14283 B099\
    84.286"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02150 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-137899) 67108864, degreeTerms% "02150 1;02156 \
    -1;05390 -1;10034 -1;07561 -1;11069 -1;06551 -1;12711 -1;09003 -1;13444 -1;08762 -1;13567 -1;1\
    2063 -1;14007 -1;09273 -1;13770 -1;12182 -1;14283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02156 B09984.287;05390 B09984.288;06551 B09984.289;07561 B09984.290;09003 B09984.291;08762 B09\
    984.292;09273 B09984.293;12063 B09984.294;12182 B09984.295;10034 B09984.273;12711 B09984.274;1\
    1069 B09984.277;13444 B09984.278;13567 B09984.281;13770 B09984.282;14007 B09984.285;14283 B099\
    84.286"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-137899) 67108864, degreeTerms% "02150 1;02156 \
    -1;05390 -1;10034 -1;07561 -1;11069 -1;06551 -1;12711 -1;09003 -1;13444 -1;08762 -1;13567 -1;1\
    2063 -1;14007 -1;09273 -1;13770 -1;12182 -1;14283 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02150 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-58669) 8388608, degreeTerms% "02150 1;0216\
    1 -1;04598 -1;12339 -1;06551 -2;12711 -2;09003 -1;13444 -1;06742 -1;12930 -1;09273 -2;1377\
    0 -2;12182 -1;14283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02161 B09984.270;04598 B09984.296;06551 B09984.289;06551 B09984.297;09003 B09984.291;06742 B09\
    984.298;09273 B09984.293;09273 B09984.299;12182 B09984.295;12339 B09984.272;12711 B09984.274;1\
    2711 B09984.276;13444 B09984.278;12930 B09984.280;13770 B09984.282;13770 B09984.284;14283 B099\
    84.286"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10160
end
end

/- ENReplay.Batches.Degree.B0159 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10176


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02150 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-52867) 2097152, degreeTerms% "02150 1;02153 -1;\
    05865 -1;12797 -1;08762 -2;13567 -2;12063 -1;14007 -1;06742 -1;12930 -1;09273 -2;13770 -2;1218\
    2 -1;14283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02153 B10176.0;05865 B10176.1;06742 B10176.2;08762 B10176.3;09273 B10176.4;08762 B10176.5;0927\
    3 B10176.6;12063 B10176.7;12182 B10176.8;12797 B10176.9;12930 B10176.10;13567 B10176.11;13770 \
    B10176.12;13567 B10176.13;13770 B10176.14;14007 B10176.15;14283 B10176.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08538 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1214939) 33554432, degreeTerms% "08538 1;08543 \
    -1;17767 -1;19505 -2;20931 -1;22678 -1;26718 -2;30748 -1;22885 -1;26983 -2;30983 -1;30417 -1;3\
    6779 -2;37882 -1;32054 -1;32207 -2;33158 -1;38137 -1;38176 -2;38215 -1;38238 -1;38325 -2;3842\
    8 -1;38476 -1;38582 -2;38704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08543 B10176.17;17767 B10176.18;19505 B10176.19;19505 B10176.20;20931 B10176.21;22678 B10176.2\
    2;26718 B10176.23;26718 B10176.24;30748 B10176.25;22885 B10176.26;26983 B10176.27;26983 B10176\
    .28;30983 B10176.29;30417 B10176.30;36779 B10176.31;36779 B10176.32;37882 B10176.33;32054 B101\
    76.34;32207 B10176.35;32207 B10176.36;33158 B10176.37;38137 B10176.38;38176 B10176.39;38176 B1\
    0176.40;38215 B10176.41;38238 B10176.42;38325 B10176.43;38325 B10176.44;38428 B10176.45;38476 \
    B10176.46;38582 B10176.47;38582 B10176.48;38704 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08538 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (230737) 33554432, degreeTerms% "08538 1;0854\
    2 -1;18145 -1;19505 -1;20030 -1;20931 -1;24741 -1;26718 -1;28129 -1;30748 -1;26497 -1;2698\
    3 -1;30865 -1;30983 -1;34723 -1;36779 -1;37852 -1;37882 -1;27554 -1;32207 -1;29697 -1;3315\
    8 -1;32237 -1;38176 -1;37033 -1;38215 -1;38274 -1;38325 -1;38377 -1;38428 -1;38519 -1;3858\
    2 -1;38643 -1;38704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08542 B10176.50;18145 B10176.51;19505 B10176.19;20030 B10176.52;20931 B10176.21;24741 B10176.5\
    3;26718 B10176.23;28129 B10176.54;30748 B10176.25;26497 B10176.55;26983 B10176.27;30865 B10176\
    .56;30983 B10176.29;34723 B10176.57;36779 B10176.31;37852 B10176.58;37882 B10176.33;27554 B101\
    76.59;32207 B10176.35;29697 B10176.60;33158 B10176.37;32237 B10176.61;38176 B10176.39;37033 B1\
    0176.62;38215 B10176.41;38274 B10176.63;38325 B10176.43;38377 B10176.64;38428 B10176.45;38519 \
    B10176.65;38582 B10176.47;38643 B10176.66;38704 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (230737) 33554432, degreeTerms% "08538 1;0854\
    2 -1;18145 -1;19505 -1;20030 -1;20931 -1;24741 -1;26718 -1;28129 -1;30748 -1;26497 -1;2698\
    3 -1;30865 -1;30983 -1;34723 -1;36779 -1;37852 -1;37882 -1;27554 -1;32207 -1;29697 -1;3315\
    8 -1;32237 -1;38176 -1;37033 -1;38215 -1;38274 -1;38325 -1;38377 -1;38428 -1;38519 -1;3858\
    2 -1;38643 -1;38704 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08538 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-202951) 8388608, degreeTerms% "08538 1;0854\
    1 -1;21643 -1;22678 -1;24741 -2;26718 -2;28129 -1;30748 -1;25055 -1;30417 -1;34723 -2;3677\
    9 -2;37852 -1;37882 -1;23533 -1;38137 -1;32237 -2;38176 -2;37033 -1;38215 -1;32348 -1;3847\
    6 -1;38519 -2;38582 -2;38643 -1;38704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08541 B10176.17;21643 B10176.67;22678 B10176.22;24741 B10176.53;26718 B10176.23;24741 B10176.6\
    8;26718 B10176.24;28129 B10176.54;30748 B10176.25;25055 B10176.69;30417 B10176.30;34723 B10176\
    .57;36779 B10176.31;34723 B10176.70;36779 B10176.32;37852 B10176.58;37882 B10176.33;23533 B101\
    76.71;38137 B10176.38;32237 B10176.61;38176 B10176.39;32237 B10176.72;38176 B10176.40;37033 B1\
    0176.62;38215 B10176.41;32348 B10176.73;38476 B10176.46;38519 B10176.65;38582 B10176.47;38519 \
    B10176.74;38582 B10176.48;38643 B10176.66;38704 B10176.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08538 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-4725729) 67108864, degreeTerms% "08538 1;08540 \
    -1;21916 -1;22885 -1;26497 -2;26983 -2;30865 -1;30983 -1;25055 -1;30417 -1;34723 -2;36779 -2;3\
    7852 -1;37882 -1;31306 -1;38238 -1;38274 -2;38325 -2;38377 -1;38428 -1;32348 -1;38476 -1;3851\
    9 -2;38582 -2;38643 -1;38704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08540 B10176.17;21916 B10176.75;22885 B10176.26;26497 B10176.55;26983 B10176.27;26497 B10176.7\
    6;26983 B10176.28;30865 B10176.56;30983 B10176.29;25055 B10176.69;30417 B10176.30;34723 B10176\
    .57;36779 B10176.31;34723 B10176.70;36779 B10176.32;37852 B10176.58;37882 B10176.33;31306 B101\
    76.77;38238 B10176.42;38274 B10176.63;38325 B10176.43;38274 B10176.78;38325 B10176.44;38377 B1\
    0176.64;38428 B10176.45;32348 B10176.73;38476 B10176.46;38519 B10176.65;38582 B10176.47;38519 \
    B10176.74;38582 B10176.48;38643 B10176.66;38704 B10176.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08538 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (284147) 33554432, degreeTerms% "08538 1;0853\
    9 -1;22671 -1;32054 -1;27554 -2;32207 -2;29697 -1;33158 -1;23533 -1;38137 -1;32237 -2;3817\
    6 -2;37033 -1;38215 -1;31306 -1;38238 -1;38274 -2;38325 -2;38377 -1;38428 -1;32348 -1;3847\
    6 -1;38519 -2;38582 -2;38643 -1;38704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08539 B10176.17;22671 B10176.79;32054 B10176.34;27554 B10176.59;32207 B10176.35;27554 B10176.8\
    0;32207 B10176.36;29697 B10176.60;33158 B10176.37;23533 B10176.71;38137 B10176.38;32237 B10176\
    .61;38176 B10176.39;32237 B10176.72;38176 B10176.40;37033 B10176.62;38215 B10176.41;31306 B101\
    76.77;38238 B10176.42;38274 B10176.63;38325 B10176.43;38274 B10176.78;38325 B10176.44;38377 B1\
    0176.64;38428 B10176.45;32348 B10176.73;38476 B10176.46;38519 B10176.65;38582 B10176.47;38519 \
    B10176.74;38582 B10176.48;38643 B10176.66;38704 B10176.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08544 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-776999) 16777216, degreeTerms% "08544 1;08549 -\
    1;17768 -1;19507 -2;20933 -1;22680 -1;26720 -2;30750 -1;22887 -1;26985 -2;30984 -1;30419 -1;36\
    781 -2;37883 -1;32052 -1;32205 -2;33156 -1;38138 -1;38177 -2;38216 -1;38239 -1;38326 -2;38429 \
    -1;38477 -1;38583 -2;38705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08549 B10176.17;17768 B10176.18;19507 B10176.19;19507 B10176.20;20933 B10176.21;22680 B10176.2\
    2;26720 B10176.23;26720 B10176.24;30750 B10176.25;22887 B10176.26;26985 B10176.27;26985 B10176\
    .28;30984 B10176.29;30419 B10176.30;36781 B10176.31;36781 B10176.32;37883 B10176.33;32052 B101\
    76.34;32205 B10176.35;32205 B10176.36;33156 B10176.37;38138 B10176.38;38177 B10176.39;38177 B1\
    0176.40;38216 B10176.41;38239 B10176.42;38326 B10176.43;38326 B10176.44;38429 B10176.45;38477 \
    B10176.46;38583 B10176.47;38583 B10176.48;38705 B10176.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08544 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (103265) 16777216, degreeTerms% "08544 1;0854\
    8 -1;18146 -1;19507 -1;20031 -1;20933 -1;24744 -1;26720 -1;28130 -1;30750 -1;26498 -1;2698\
    5 -1;30866 -1;30984 -1;34728 -1;36781 -1;37853 -1;37883 -1;27544 -1;32205 -1;29696 -1;3315\
    6 -1;32239 -1;38177 -1;37035 -1;38216 -1;38276 -1;38326 -1;38378 -1;38429 -1;38521 -1;3858\
    3 -1;38644 -1;38705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08548 B10176.50;18146 B10176.51;19507 B10176.19;20031 B10176.52;20933 B10176.21;24744 B10176.5\
    3;26720 B10176.23;28130 B10176.54;30750 B10176.25;26498 B10176.55;26985 B10176.27;30866 B10176\
    .56;30984 B10176.29;34728 B10176.57;36781 B10176.31;37853 B10176.58;37883 B10176.33;27544 B101\
    76.59;32205 B10176.35;29696 B10176.60;33156 B10176.37;32239 B10176.61;38177 B10176.39;37035 B1\
    0176.62;38216 B10176.41;38276 B10176.63;38326 B10176.43;38378 B10176.64;38429 B10176.45;38521 \
    B10176.65;38583 B10176.47;38644 B10176.66;38705 B10176.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (103265) 16777216, degreeTerms% "08544 1;0854\
    8 -1;18146 -1;19507 -1;20031 -1;20933 -1;24744 -1;26720 -1;28130 -1;30750 -1;26498 -1;2698\
    5 -1;30866 -1;30984 -1;34728 -1;36781 -1;37853 -1;37883 -1;27544 -1;32205 -1;29696 -1;3315\
    6 -1;32239 -1;38177 -1;37035 -1;38216 -1;38276 -1;38326 -1;38378 -1;38429 -1;38521 -1;3858\
    3 -1;38644 -1;38705 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08544 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-151259) 8388608, degreeTerms% "08544 1;08547 -\
    1;21646 -1;22680 -1;24744 -2;26720 -2;28130 -1;30750 -1;25060 -1;30419 -1;34728 -2;36781 -2;37\
    853 -1;37883 -1;23535 -1;38138 -1;32239 -2;38177 -2;37035 -1;38216 -1;32350 -1;38477 -1;38521 \
    -2;38583 -2;38644 -1;38705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08547 B10176.17;21646 B10176.67;22680 B10176.22;24744 B10176.53;26720 B10176.23;24744 B10176.6\
    8;26720 B10176.24;28130 B10176.54;30750 B10176.25;25060 B10176.69;30419 B10176.30;34728 B10176\
    .57;36781 B10176.31;34728 B10176.70;36781 B10176.32;37853 B10176.58;37883 B10176.33;23535 B101\
    76.71;38138 B10176.38;32239 B10176.61;38177 B10176.39;32239 B10176.72;38177 B10176.40;37035 B1\
    0176.62;38216 B10176.41;32350 B10176.73;38477 B10176.46;38521 B10176.65;38583 B10176.47;38521 \
    B10176.74;38583 B10176.48;38644 B10176.66;38705 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08544 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-76485) 8388608, degreeTerms% "08544 1;0854\
    6 -1;21917 -1;22887 -1;26498 -2;26985 -2;30866 -1;30984 -1;25060 -1;30419 -1;34728 -2;3678\
    1 -2;37853 -1;37883 -1;31297 -1;38239 -1;38276 -2;38326 -2;38378 -1;38429 -1;32350 -1;3847\
    7 -1;38521 -2;38583 -2;38644 -1;38705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08546 B10176.17;21917 B10176.75;22887 B10176.26;26498 B10176.55;26985 B10176.27;26498 B10176.7\
    6;26985 B10176.28;30866 B10176.56;30984 B10176.29;25060 B10176.69;30419 B10176.30;34728 B10176\
    .57;36781 B10176.31;34728 B10176.70;36781 B10176.32;37853 B10176.58;37883 B10176.33;31297 B101\
    76.81;38239 B10176.42;38276 B10176.63;38326 B10176.43;38276 B10176.78;38326 B10176.44;38378 B1\
    0176.64;38429 B10176.45;32350 B10176.73;38477 B10176.46;38521 B10176.65;38583 B10176.47;38521 \
    B10176.74;38583 B10176.48;38644 B10176.66;38705 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08544 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-316901) 16777216, degreeTerms% "08544 1;08545 \
    -1;22657 -1;32052 -1;27544 -2;32205 -2;29696 -1;33156 -1;23535 -1;38138 -1;32239 -2;38177 -2;3\
    7035 -1;38216 -1;31297 -1;38239 -1;38276 -2;38326 -2;38378 -1;38429 -1;32350 -1;38477 -1;3852\
    1 -2;38583 -2;38644 -1;38705 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08545 B10176.17;22657 B10176.79;32052 B10176.34;27544 B10176.59;32205 B10176.35;27544 B10176.8\
    0;32205 B10176.36;29696 B10176.60;33156 B10176.37;23535 B10176.71;38138 B10176.38;32239 B10176\
    .61;38177 B10176.39;32239 B10176.72;38177 B10176.40;37035 B10176.62;38216 B10176.41;31297 B101\
    76.81;38239 B10176.42;38276 B10176.63;38326 B10176.43;38276 B10176.78;38326 B10176.44;38378 B1\
    0176.64;38429 B10176.45;32350 B10176.73;38477 B10176.46;38521 B10176.65;38583 B10176.47;38521 \
    B10176.74;38583 B10176.48;38644 B10176.66;38705 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02166 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3298319) 67108864, degreeTerms% "02166 1;0\
    2167 -1;08555 -1;09845 -2;10993 -1;12363 -1;12634 -2;13412 -1;12813 -1;13586 -2;14013 -1;1\
    2955 -1;13789 -2;14289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02167 B10176.0;08555 B10176.82;12363 B10176.83;09845 B10176.84;12634 B10176.85;09845 B101\
      76.86;12634 B10176.87;10993 B10176.88;13412 B10176.89;12813 B10176.9;12955 B10176.10;135\
      86 B10176.11;13789 B10176.12;13586 B10176.13;13789 B10176.14;14013 B10176.15;14289 B1017\
      6.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02166 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-408063) 33554432, degreeTerms% "02166 1;02172 \
    -1;05292 -1;09845 -1;07494 -1;10993 -1;06558 -1;12634 -1;09009 -1;13412 -1;08776 -1;13586 -1;1\
    2068 -1;14013 -1;09285 -1;13789 -1;12187 -1;14289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02172 B10176.90;05292 B10176.91;06558 B10176.92;07494 B10176.93;09009 B10176.94;08776 B10\
      176.3;09285 B10176.4;12068 B10176.7;12187 B10176.8;09845 B10176.84;12634 B10176.85;1099\
      3 B10176.88;13412 B10176.89;13586 B10176.11;13789 B10176.12;14013 B10176.15;14289 B10176\
      .16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-408063) 33554432, degreeTerms% "02166 1;02172 \
    -1;05292 -1;09845 -1;07494 -1;10993 -1;06558 -1;12634 -1;09009 -1;13412 -1;08776 -1;13586 -1;1\
    2068 -1;14013 -1;09285 -1;13789 -1;12187 -1;14289 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows10176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10192


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02166 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (17537) 2097152, degreeTerms% "02166 1;02177 -1;0\
    4609 -1;12363 -1;06558 -2;12634 -2;09009 -1;13412 -1;06761 -1;12955 -1;09285 -2;13789 -2;1218\
    7 -1;14289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02177 B10176.0;04609 B10176.95;06558 B10176.92;06558 B10176.96;09009 B10176.94;06761 B10176.2;\
    09285 B10176.4;09285 B10176.6;12187 B10176.8;12363 B10176.83;12634 B10176.85;12634 B10176.87;1\
    3412 B10176.89;12955 B10176.10;13789 B10176.12;13789 B10176.14;14289 B10176.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02166 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1038307) 67108864, degreeTerms% "02166 1;02169 -\
    1;05875 -1;12813 -1;08776 -2;13586 -2;12068 -1;14013 -1;06761 -1;12955 -1;09285 -2;13789 -2;12\
    187 -1;14289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02169 B10176.0;05875 B10176.1;06761 B10176.2;08776 B10176.3;09285 B10176.4;08776 B10176.5;0928\
    5 B10176.6;12068 B10176.7;12187 B10176.8;12813 B10176.9;12955 B10176.10;13586 B10176.11;13789 \
    B10176.12;13586 B10176.13;13789 B10176.14;14013 B10176.15;14289 B10176.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08550 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-193977) 33554432, degreeTerms% "08550 1;08555 -\
    1;17769 -1;19508 -2;20934 -1;22683 -1;26721 -2;30751 -1;22890 -1;26987 -2;30985 -1;30424 -1;36\
    785 -2;37887 -1;32036 -1;32163 -2;33125 -1;38135 -1;38155 -2;38217 -1;38242 -1;38327 -2;38430 \
    -1;38478 -1;38584 -2;38706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08555 B10176.17;17769 B10176.18;19508 B10176.19;19508 B10176.20;20934 B10176.21;22683 B10176.2\
    2;26721 B10176.23;26721 B10176.24;30751 B10176.25;22890 B10176.26;26987 B10176.27;26987 B10176\
    .28;30985 B10176.29;30424 B10176.30;36785 B10176.31;36785 B10176.32;37887 B10176.33;32036 B101\
    76.34;32163 B10176.35;32163 B10176.36;33125 B10176.37;38135 B10176.97;38155 B10176.98;38155 B1\
    0176.99;38217 B10176.41;38242 B10176.42;38327 B10176.43;38327 B10176.44;38430 B10176.45;38478 \
    B10176.46;38584 B10176.47;38584 B10176.48;38706 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08550 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5787) 67108864, degreeTerms% "08550 1;0855\
    4 -1;18123 -1;19508 -1;20016 -1;20934 -1;24723 -1;26721 -1;28105 -1;30751 -1;26500 -1;2698\
    7 -1;30867 -1;30985 -1;34726 -1;36785 -1;37854 -1;37887 -1;27518 -1;32163 -1;29681 -1;3312\
    5 -1;32240 -1;38155 -1;37013 -1;38217 -1;38278 -1;38327 -1;38379 -1;38430 -1;38523 -1;3858\
    4 -1;38645 -1;38706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08554 B10176.50;18123 B10176.51;19508 B10176.19;20016 B10176.52;20934 B10176.21;24723 B10176.5\
    3;26721 B10176.23;28105 B10176.54;30751 B10176.25;26500 B10176.55;26987 B10176.27;30867 B10176\
    .56;30985 B10176.29;34726 B10176.57;36785 B10176.31;37854 B10176.58;37887 B10176.33;27518 B101\
    76.59;32163 B10176.35;29681 B10176.60;33125 B10176.37;32240 B10176.61;38155 B10176.98;37013 B1\
    0176.62;38217 B10176.41;38278 B10176.63;38327 B10176.43;38379 B10176.64;38430 B10176.45;38523 \
    B10176.65;38584 B10176.47;38645 B10176.66;38706 B10176.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5787) 67108864, degreeTerms% "08550 1;0855\
    4 -1;18123 -1;19508 -1;20016 -1;20934 -1;24723 -1;26721 -1;28105 -1;30751 -1;26500 -1;2698\
    7 -1;30867 -1;30985 -1;34726 -1;36785 -1;37854 -1;37887 -1;27518 -1;32163 -1;29681 -1;3312\
    5 -1;32240 -1;38155 -1;37013 -1;38217 -1;38278 -1;38327 -1;38379 -1;38430 -1;38523 -1;3858\
    4 -1;38645 -1;38706 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08550 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-672103) 67108864, degreeTerms% "08550 1;08553 -\
    1;21647 -1;22683 -1;24723 -2;26721 -2;28105 -1;30751 -1;25061 -1;30424 -1;34726 -2;36785 -2;37\
    854 -1;37887 -1;23537 -1;38135 -1;32240 -2;38155 -2;37013 -1;38217 -1;32353 -1;38478 -1;38523 \
    -2;38584 -2;38645 -1;38706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08553 B10176.17;21647 B10176.67;22683 B10176.22;24723 B10176.53;26721 B10176.23;24723 B10176.6\
    8;26721 B10176.24;28105 B10176.54;30751 B10176.25;25061 B10176.69;30424 B10176.30;34726 B10176\
    .57;36785 B10176.31;34726 B10176.70;36785 B10176.32;37854 B10176.58;37887 B10176.33;23537 B101\
    76.71;38135 B10176.97;32240 B10176.61;38155 B10176.98;32240 B10176.72;38155 B10176.99;37013 B1\
    0176.62;38217 B10176.41;32353 B10176.73;38478 B10176.46;38523 B10176.65;38584 B10176.47;38523 \
    B10176.74;38584 B10176.48;38645 B10176.66;38706 B10176.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08550 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-239735) 16777216, degreeTerms% "08550 1;08552 -\
    1;21919 -1;22890 -1;26500 -2;26987 -2;30867 -1;30985 -1;25061 -1;30424 -1;34726 -2;36785 -2;37\
    854 -1;37887 -1;31308 -1;38242 -1;38278 -2;38327 -2;38379 -1;38430 -1;32353 -1;38478 -1;38523 \
    -2;38584 -2;38645 -1;38706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08552 B10176.17;21919 B10176.75;22890 B10176.26;26500 B10176.55;26987 B10176.27;26500 B10176.7\
    6;26987 B10176.28;30867 B10176.56;30985 B10176.29;25061 B10176.69;30424 B10176.30;34726 B10176\
    .57;36785 B10176.31;34726 B10176.70;36785 B10176.32;37854 B10176.58;37887 B10176.33;31308 B101\
    76.77;38242 B10176.42;38278 B10176.63;38327 B10176.43;38278 B10176.78;38327 B10176.44;38379 B1\
    0176.64;38430 B10176.45;32353 B10176.73;38478 B10176.46;38523 B10176.65;38584 B10176.47;38523 \
    B10176.74;38584 B10176.48;38645 B10176.66;38706 B10176.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08550 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (433993) 67108864, degreeTerms% "08550 1;0855\
    1 -1;22672 -1;32036 -1;27518 -2;32163 -2;29681 -1;33125 -1;23537 -1;38135 -1;32240 -2;3815\
    5 -2;37013 -1;38217 -1;31308 -1;38242 -1;38278 -2;38327 -2;38379 -1;38430 -1;32353 -1;3847\
    8 -1;38523 -2;38584 -2;38645 -1;38706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08551 B10176.17;22672 B10176.79;32036 B10176.34;27518 B10176.59;32163 B10176.35;27518 B10176.8\
    0;32163 B10176.36;29681 B10176.60;33125 B10176.37;23537 B10176.71;38135 B10176.97;32240 B10176\
    .61;38155 B10176.98;32240 B10176.72;38155 B10176.99;37013 B10176.62;38217 B10176.41;31308 B101\
    76.77;38242 B10176.42;38278 B10176.63;38327 B10176.43;38278 B10176.78;38327 B10176.44;38379 B1\
    0176.64;38430 B10176.45;32353 B10176.73;38478 B10176.46;38523 B10176.65;38584 B10176.47;38523 \
    B10176.74;38584 B10176.48;38645 B10176.66;38706 B10176.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02066 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (2708263) 67108864, degreeTerms% "02066 1;02067 -\
    1;08562 -1;09894 -1;09999 -1;11037 -1;12346 -1;12658 -1;12679 -1;13427 -1;12760 -1;13473 -1;13\
    527 -1;13979 -1;12888 -1;13676 -1;13730 -1;14255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02067 B10176.0;08562 B10176.82;12346 B10176.83;09894 B10176.84;12658 B10176.100;09999 B10176.8\
    6;12679 B10176.101;11037 B10176.88;13427 B10176.102;12760 B10176.9;12888 B10176.10;13473 B1017\
    6.11;13676 B10176.12;13527 B10176.13;13730 B10176.14;13979 B10176.15;14255 B10176.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02066 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1761153) 67108864, degreeTerms% "02066 1;02076 \
    -1;05250 -1;09894 -1;07524 -1;11037 -1;06425 -1;12658 -1;08929 -1;13427 -1;08671 -1;13473 -1;1\
    2031 -1;13979 -1;09192 -1;13676 -1;12150 -1;14255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02076 B10176.0;05250 B10176.91;06425 B10176.92;07524 B10176.93;08929 B10176.94;08671 B10176.3;\
    09192 B10176.4;12031 B10176.7;12150 B10176.8;09894 B10176.84;12658 B10176.100;11037 B10176.88;\
    13427 B10176.102;13473 B10176.11;13676 B10176.12;13979 B10176.15;14255 B10176.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02066 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1031255) 67108864, degreeTerms% "02066 1;0\
    2072 -1;05376 -1;09999 -1;07524 -1;11037 -1;06474 -1;12679 -1;08929 -1;13427 -1;08720 -1;1\
    3527 -1;12031 -1;13979 -1;09231 -1;13730 -1;12150 -1;14255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02072 B10176.0;05376 B10176.103;06474 B10176.96;07524 B10176.93;08929 B10176.94;08720 B10\
      176.5;09231 B10176.6;12031 B10176.7;12150 B10176.8;09999 B10176.86;12679 B10176.101;1103\
      7 B10176.88;13427 B10176.102;13527 B10176.13;13730 B10176.14;13979 B10176.15;14255 B1017\
      6.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02066 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (239951) 33554432, degreeTerms% "02066 1;02081 -\
    1;04573 -1;12346 -1;06425 -1;12658 -1;06474 -1;12679 -1;08929 -1;13427 -1;06676 -1;12888 -1;09\
    192 -1;13676 -1;09231 -1;13730 -1;12150 -1;14255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02081 B10176.0;04573 B10176.95;06425 B10176.92;06474 B10176.96;08929 B10176.94;06676 B101\
      76.2;09192 B10176.4;09231 B10176.6;12150 B10176.8;12346 B10176.83;12658 B10176.100;1267\
      9 B10176.101;13427 B10176.102;12888 B10176.10;13676 B10176.12;13730 B10176.14;14255 B101\
      76.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02066 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-543075) 16777216, degreeTerms% "02066 1;02069 \
    -1;05835 -1;12760 -1;08671 -1;13473 -1;08720 -1;13527 -1;12031 -1;13979 -1;06676 -1;12888 -1;0\
    9192 -1;13676 -1;09231 -1;13730 -1;12150 -1;14255 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02069 B10176.0;05835 B10176.1;06676 B10176.2;08671 B10176.3;09192 B10176.4;08720 B10176.5;0923\
    1 B10176.6;12031 B10176.7;12150 B10176.8;12760 B10176.9;12888 B10176.10;13473 B10176.11;13676 \
    B10176.12;13527 B10176.13;13730 B10176.14;13979 B10176.15;14255 B10176.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08556 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3290333) 67108864, degreeTerms% "08556 1;0\
    8562 -1;17770 -1;19509 -1;19512 -1;20935 -1;22681 -1;26722 -1;26725 -1;30752 -1;22891 -1;2\
    6988 -1;26992 -1;30988 -1;30420 -1;36782 -1;36787 -1;37888 -1;32043 -1;32180 -1;32193 -1;3\
    3143 -1;38141 -1;38168 -1;38178 -1;38218 -1;38244 -1;38328 -1;38330 -1;38431 -1;38479 -1;3\
    8585 -1;38587 -1;38707 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08562 B10176.17;17770 B10176.18;19509 B10176.19;19512 B10176.20;20935 B10176.21;22681 B10176.2\
    2;26722 B10176.23;26725 B10176.24;30752 B10176.25;22891 B10176.26;26988 B10176.27;26992 B10176\
    .28;30988 B10176.29;30420 B10176.30;36782 B10176.31;36787 B10176.32;37888 B10176.33;32043 B101\
    76.34;32180 B10176.35;32193 B10176.36;33143 B10176.37;38141 B10176.97;38168 B10176.98;38178 B1\
    0176.40;38218 B10176.41;38244 B10176.42;38328 B10176.43;38330 B10176.44;38431 B10176.45;38479 \
    B10176.46;38585 B10176.47;38587 B10176.48;38707 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08556 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (11931) 4194304, degreeTerms% "08556 1;0856\
    1 -1;18130 -1;19509 -1;20022 -1;20935 -1;24715 -1;26722 -1;28114 -1;30752 -1;26501 -1;2698\
    8 -1;30869 -1;30988 -1;34717 -1;36782 -1;37855 -1;37888 -1;27526 -1;32180 -1;29690 -1;3314\
    3 -1;32213 -1;38168 -1;37022 -1;38218 -1;38258 -1;38328 -1;38380 -1;38431 -1;38497 -1;3858\
    5 -1;38646 -1;38707 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08561 B10176.17;18130 B10176.51;19509 B10176.19;20022 B10176.52;20935 B10176.21;24715 B10176.5\
    3;26722 B10176.23;28114 B10176.54;30752 B10176.25;26501 B10176.55;26988 B10176.27;30869 B10176\
    .56;30988 B10176.29;34717 B10176.57;36782 B10176.31;37855 B10176.58;37888 B10176.33;27526 B101\
    76.59;32180 B10176.35;29690 B10176.104;33143 B10176.37;32213 B10176.61;38168 B10176.98;37022 B\
    10176.62;38218 B10176.41;38258 B10176.63;38328 B10176.43;38380 B10176.64;38431 B10176.45;3849\
    7 B10176.65;38585 B10176.47;38646 B10176.66;38707 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08556 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1199831) 67108864, degreeTerms% "08556 1;0\
    8560 -1;18147 -1;19512 -1;20022 -1;20935 -1;24742 -1;26725 -1;28114 -1;30752 -1;26505 -1;2\
    6992 -1;30869 -1;30988 -1;34724 -1;36787 -1;37855 -1;37888 -1;27551 -1;32193 -1;29690 -1;3\
    3143 -1;32222 -1;38178 -1;37022 -1;38218 -1;38267 -1;38330 -1;38380 -1;38431 -1;38512 -1;3\
    8587 -1;38646 -1;38707 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08560 B10176.17;18147 B10176.105;19512 B10176.20;20022 B10176.52;20935 B10176.21;24742 B10176.\
    68;26725 B10176.24;28114 B10176.54;30752 B10176.25;26505 B10176.76;26992 B10176.28;30869 B1017\
    6.56;30988 B10176.29;34724 B10176.70;36787 B10176.32;37855 B10176.58;37888 B10176.33;27551 B10\
    176.80;32193 B10176.36;29690 B10176.104;33143 B10176.37;32222 B10176.72;38178 B10176.40;37022 \
    B10176.62;38218 B10176.41;38267 B10176.78;38330 B10176.44;38380 B10176.64;38431 B10176.45;3851\
    2 B10176.74;38587 B10176.48;38646 B10176.66;38707 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10208


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08556 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-438021) 67108864, degreeTerms% "08556 1;08559 -\
    1;21644 -1;22681 -1;24715 -1;26722 -1;24742 -1;26725 -1;28114 -1;30752 -1;25056 -1;30420 -1;34\
    717 -1;36782 -1;34724 -1;36787 -1;37855 -1;37888 -1;23528 -1;38141 -1;32213 -1;38168 -1;32222 \
    -1;38178 -1;37022 -1;38218 -1;32334 -1;38479 -1;38497 -1;38585 -1;38512 -1;38587 -1;38646 -1;3\
    8707 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08559 B10176.17;21644 B10176.67;22681 B10176.22;24715 B10176.53;26722 B10176.23;24742 B10176.6\
    8;26725 B10176.24;28114 B10176.54;30752 B10176.25;25056 B10176.69;30420 B10176.30;34717 B10176\
    .57;36782 B10176.31;34724 B10176.70;36787 B10176.32;37855 B10176.58;37888 B10176.33;23528 B101\
    76.71;38141 B10176.97;32213 B10176.61;38168 B10176.98;32222 B10176.72;38178 B10176.40;37022 B1\
    0176.62;38218 B10176.41;32334 B10176.73;38479 B10176.46;38497 B10176.65;38585 B10176.47;38512 \
    B10176.74;38587 B10176.48;38646 B10176.66;38707 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08556 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (665867) 33554432, degreeTerms% "08556 1;0855\
    8 -1;21918 -1;22891 -1;26501 -1;26988 -1;26505 -1;26992 -1;30869 -1;30988 -1;25056 -1;3042\
    0 -1;34717 -1;36782 -1;34724 -1;36787 -1;37855 -1;37888 -1;31301 -1;38244 -1;38258 -1;3832\
    8 -1;38267 -1;38330 -1;38380 -1;38431 -1;32334 -1;38479 -1;38497 -1;38585 -1;38512 -1;3858\
    7 -1;38646 -1;38707 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08558 B10176.17;21918 B10176.75;22891 B10176.26;26501 B10176.55;26988 B10176.27;26505 B10176.7\
    6;26992 B10176.28;30869 B10176.56;30988 B10176.29;25056 B10176.69;30420 B10176.30;34717 B10176\
    .57;36782 B10176.31;34724 B10176.70;36787 B10176.32;37855 B10176.58;37888 B10176.33;31301 B101\
    76.77;38244 B10176.42;38258 B10176.63;38328 B10176.43;38267 B10176.78;38330 B10176.44;38380 B1\
    0176.64;38431 B10176.45;32334 B10176.73;38479 B10176.46;38497 B10176.65;38585 B10176.47;38512 \
    B10176.74;38587 B10176.48;38646 B10176.66;38707 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08556 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-134371) 67108864, degreeTerms% "08556 1;08557 -\
    1;22667 -1;32043 -1;27526 -1;32180 -1;27551 -1;32193 -1;29690 -1;33143 -1;23528 -1;38141 -1;32\
    213 -1;38168 -1;32222 -1;38178 -1;37022 -1;38218 -1;31301 -1;38244 -1;38258 -1;38328 -1;38267 \
    -1;38330 -1;38380 -1;38431 -1;32334 -1;38479 -1;38497 -1;38585 -1;38512 -1;38587 -1;38646 -1;3\
    8707 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08557 B10176.17;22667 B10176.79;32043 B10176.34;27526 B10176.59;32180 B10176.35;27551 B10176.8\
    0;32193 B10176.36;29690 B10176.104;33143 B10176.37;23528 B10176.71;38141 B10176.97;32213 B1017\
    6.61;38168 B10176.98;32222 B10176.72;38178 B10176.40;37022 B10176.62;38218 B10176.41;31301 B10\
    176.77;38244 B10176.42;38258 B10176.63;38328 B10176.43;38267 B10176.78;38330 B10176.44;38380 B\
    10176.64;38431 B10176.45;32334 B10176.73;38479 B10176.46;38497 B10176.65;38585 B10176.47;3851\
    2 B10176.74;38587 B10176.48;38646 B10176.66;38707 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02182 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3633379) 33554432, degreeTerms% "02182 1;02183 \
    -1;08569 -1;09971 -1;10020 -1;11062 -1;12370 -1;12725 -1;12729 -1;13455 -1;12771 -1;13579 -1;1\
    3593 -1;14019 -1;12948 -1;13782 -1;13796 -1;14295 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02183 B10176.0;08569 B10176.82;12370 B10176.83;09971 B10176.84;12725 B10176.100;10020 B10176.8\
    6;12729 B10176.101;11062 B10176.88;13455 B10176.102;12771 B10176.106;12948 B10176.10;13579 B10\
    176.11;13782 B10176.12;13593 B10176.13;13796 B10176.14;14019 B10176.15;14295 B10176.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02182 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-693803) 8388608, degreeTerms% "02182 1;0219\
    2 -1;05327 -1;09971 -1;07555 -1;11062 -1;06565 -1;12725 -1;09022 -1;13455 -1;08769 -1;1357\
    9 -1;12073 -1;14019 -1;09279 -1;13782 -1;12193 -1;14295 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02192 B10176.0;05327 B10176.91;06565 B10176.92;07555 B10176.93;09022 B10176.94;08769 B10176.3;\
    09279 B10176.4;12073 B10176.7;12193 B10176.8;09971 B10176.84;12725 B10176.100;11062 B10176.88;\
    13455 B10176.102;13579 B10176.11;13782 B10176.12;14019 B10176.15;14295 B10176.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02182 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3931945) 33554432, degreeTerms% "02182 1;02188 \
    -1;05397 -1;10020 -1;07555 -1;11062 -1;06579 -1;12729 -1;09022 -1;13455 -1;08790 -1;13593 -1;1\
    2073 -1;14019 -1;09292 -1;13796 -1;12193 -1;14295 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02188 B10176.0;05397 B10176.103;06579 B10176.96;07555 B10176.93;09022 B10176.94;08790 B10\
      176.5;09292 B10176.6;12073 B10176.7;12193 B10176.8;10020 B10176.86;12729 B10176.101;1106\
      2 B10176.88;13455 B10176.102;13593 B10176.13;13796 B10176.14;14019 B10176.15;14295 B1017\
      6.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02182 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2303449) 33554432, degreeTerms% "02182 1;02197 \
    -1;04615 -1;12370 -1;06565 -1;12725 -1;06579 -1;12729 -1;09022 -1;13455 -1;06748 -1;12948 -1;0\
    9279 -1;13782 -1;09292 -1;13796 -1;12193 -1;14295 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02197 B10176.0;04615 B10176.95;06565 B10176.92;06579 B10176.96;09022 B10176.94;06748 B101\
      76.2;09279 B10176.4;09292 B10176.6;12193 B10176.8;12370 B10176.83;12725 B10176.100;1272\
      9 B10176.101;13455 B10176.102;12948 B10176.10;13782 B10176.12;13796 B10176.14;14295 B101\
      76.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02182 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1797011) 67108864, degreeTerms% "02182 1;02185 \
    -1;05852 -1;12771 -1;08769 -1;13579 -1;08790 -1;13593 -1;12073 -1;14019 -1;06748 -1;12948 -1;0\
    9279 -1;13782 -1;09292 -1;13796 -1;12193 -1;14295 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02185 B10176.0;05852 B10176.107;06748 B10176.2;08769 B10176.3;09279 B10176.4;08790 B10176.5;09\
    292 B10176.6;12073 B10176.7;12193 B10176.8;12771 B10176.106;12948 B10176.10;13579 B10176.11;13\
    782 B10176.12;13593 B10176.13;13796 B10176.14;14019 B10176.15;14295 B10176.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08563 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2223601) 67108864, degreeTerms% "08563 1;08\
    569 -1;17771 -1;19510 -1;19513 -1;20937 -1;22684 -1;26724 -1;26726 -1;30754 -1;22888 -1;26\
    986 -1;26990 -1;30987 -1;30422 -1;36783 -1;36789 -1;37889 -1;32048 -1;32187 -1;32198 -1;33\
    149 -1;38142 -1;38174 -1;38179 -1;38219 -1;38243 -1;38329 -1;38331 -1;38432 -1;38480 -1;38\
    586 -1;38588 -1;38708 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08569 B10176.17;17771 B10176.18;19510 B10176.19;19513 B10176.20;20937 B10176.21;22684 B10176.2\
    2;26724 B10176.23;26726 B10176.24;30754 B10176.25;22888 B10176.26;26986 B10176.27;26990 B10176\
    .28;30987 B10176.29;30422 B10176.30;36783 B10176.31;36789 B10176.32;37889 B10176.33;32048 B101\
    76.34;32187 B10176.35;32198 B10176.36;33149 B10176.37;38142 B10176.38;38174 B10176.98;38179 B1\
    0176.40;38219 B10176.41;38243 B10176.42;38329 B10176.43;38331 B10176.44;38432 B10176.45;38480 \
    B10176.46;38586 B10176.47;38588 B10176.48;38708 B10176.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08563 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-351193) 67108864, degreeTerms% "08563 1;08568 -\
    1;18136 -1;19510 -1;20028 -1;20937 -1;24730 -1;26724 -1;28126 -1;30754 -1;26499 -1;26986 -1;30\
    868 -1;30987 -1;34725 -1;36783 -1;37856 -1;37889 -1;27533 -1;32187 -1;29694 -1;33149 -1;32241 \
    -1;38174 -1;37028 -1;38219 -1;38277 -1;38329 -1;38381 -1;38432 -1;38522 -1;38586 -1;38647 -1;3\
    8708 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08568 B10176.17;18136 B10176.51;19510 B10176.19;20028 B10176.52;20937 B10176.21;24730 B10176.5\
    3;26724 B10176.23;28126 B10176.54;30754 B10176.25;26499 B10176.55;26986 B10176.27;30868 B10176\
    .56;30987 B10176.29;34725 B10176.57;36783 B10176.31;37856 B10176.58;37889 B10176.33;27533 B101\
    76.59;32187 B10176.35;29694 B10176.60;33149 B10176.37;32241 B10176.61;38174 B10176.98;37028 B1\
    0176.62;38219 B10176.41;38277 B10176.63;38329 B10176.43;38381 B10176.64;38432 B10176.45;38522 \
    B10176.65;38586 B10176.47;38647 B10176.66;38708 B10176.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08563 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-226957) 16777216, degreeTerms% "08563 1;08\
    567 -1;18148 -1;19513 -1;20028 -1;20937 -1;24745 -1;26726 -1;28126 -1;30754 -1;26503 -1;26\
    990 -1;30868 -1;30987 -1;34727 -1;36789 -1;37856 -1;37889 -1;27553 -1;32198 -1;29694 -1;33\
    149 -1;32243 -1;38179 -1;37028 -1;38219 -1;38279 -1;38331 -1;38381 -1;38432 -1;38524 -1;38\
    588 -1;38647 -1;38708 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08567 B10176.17;18148 B10176.105;19513 B10176.20;20028 B10176.52;20937 B10176.21;24745 B10176.\
    68;26726 B10176.24;28126 B10176.54;30754 B10176.25;26503 B10176.76;26990 B10176.28;30868 B1017\
    6.56;30987 B10176.29;34727 B10176.70;36789 B10176.32;37856 B10176.58;37889 B10176.33;27553 B10\
    176.80;32198 B10176.36;29694 B10176.60;33149 B10176.37;32243 B10176.72;38179 B10176.40;37028 B\
    10176.62;38219 B10176.41;38279 B10176.78;38331 B10176.44;38381 B10176.64;38432 B10176.45;3852\
    4 B10176.74;38588 B10176.48;38647 B10176.66;38708 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08563 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-16291) 67108864, degreeTerms% "08563 1;08566 -\
    1;21648 -1;22684 -1;24730 -1;26724 -1;24745 -1;26726 -1;28126 -1;30754 -1;25058 -1;30422 -1;34\
    725 -1;36783 -1;34727 -1;36789 -1;37856 -1;37889 -1;23538 -1;38142 -1;32241 -1;38174 -1;32243 \
    -1;38179 -1;37028 -1;38219 -1;32351 -1;38480 -1;38522 -1;38586 -1;38524 -1;38588 -1;38647 -1;3\
    8708 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08566 B10176.17;21648 B10176.67;22684 B10176.22;24730 B10176.53;26724 B10176.23;24745 B10176.6\
    8;26726 B10176.24;28126 B10176.54;30754 B10176.25;25058 B10176.69;30422 B10176.30;34725 B10176\
    .57;36783 B10176.31;34727 B10176.70;36789 B10176.32;37856 B10176.58;37889 B10176.33;23538 B101\
    76.71;38142 B10176.38;32241 B10176.61;38174 B10176.98;32243 B10176.72;38179 B10176.40;37028 B1\
    0176.62;38219 B10176.41;32351 B10176.73;38480 B10176.46;38522 B10176.65;38586 B10176.47;38524 \
    B10176.74;38588 B10176.48;38647 B10176.66;38708 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08563 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3305595) 67108864, degreeTerms% "08563 1;0\
    8565 -1;21906 -1;22888 -1;26499 -1;26986 -1;26503 -1;26990 -1;30868 -1;30987 -1;25058 -1;3\
    0422 -1;34725 -1;36783 -1;34727 -1;36789 -1;37856 -1;37889 -1;31304 -1;38243 -1;38277 -1;3\
    8329 -1;38279 -1;38331 -1;38381 -1;38432 -1;32351 -1;38480 -1;38522 -1;38586 -1;38524 -1;3\
    8588 -1;38647 -1;38708 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08565 B10176.17;21906 B10176.75;22888 B10176.26;26499 B10176.55;26986 B10176.27;26503 B10176.7\
    6;26990 B10176.28;30868 B10176.56;30987 B10176.29;25058 B10176.69;30422 B10176.30;34725 B10176\
    .57;36783 B10176.31;34727 B10176.70;36789 B10176.32;37856 B10176.58;37889 B10176.33;31304 B101\
    76.81;38243 B10176.42;38277 B10176.63;38329 B10176.43;38279 B10176.78;38331 B10176.44;38381 B1\
    0176.64;38432 B10176.45;32351 B10176.73;38480 B10176.46;38522 B10176.65;38586 B10176.47;38524 \
    B10176.74;38588 B10176.48;38647 B10176.66;38708 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08563 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (3684885) 67108864, degreeTerms% "08563 1;08\
    564 -1;22673 -1;32048 -1;27533 -1;32187 -1;27553 -1;32198 -1;29694 -1;33149 -1;23538 -1;38\
    142 -1;32241 -1;38174 -1;32243 -1;38179 -1;37028 -1;38219 -1;31304 -1;38243 -1;38277 -1;38\
    329 -1;38279 -1;38331 -1;38381 -1;38432 -1;32351 -1;38480 -1;38522 -1;38586 -1;38524 -1;38\
    588 -1;38647 -1;38708 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08564 B10176.17;22673 B10176.79;32048 B10176.34;27533 B10176.59;32187 B10176.35;27553 B10176.8\
    0;32198 B10176.36;29694 B10176.60;33149 B10176.37;23538 B10176.71;38142 B10176.38;32241 B10176\
    .61;38174 B10176.98;32243 B10176.72;38179 B10176.40;37028 B10176.62;38219 B10176.41;31304 B101\
    76.81;38243 B10176.42;38277 B10176.63;38329 B10176.43;38279 B10176.78;38331 B10176.44;38381 B1\
    0176.64;38432 B10176.45;32351 B10176.73;38480 B10176.46;38522 B10176.65;38586 B10176.47;38524 \
    B10176.74;38588 B10176.48;38647 B10176.66;38708 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08570 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (142555) 4194304, degreeTerms% "08570 1;0857\
    5 -1;17772 -1;19522 -2;20938 -1;22691 -1;26737 -2;30756 -1;22898 -1;26993 -2;30990 -1;3043\
    2 -1;36790 -2;37890 -1;32050 -1;32204 -2;33155 -1;38143 -1;38180 -2;38220 -1;38245 -1;3833\
    2 -2;38433 -1;38481 -1;38589 -2;38709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08575 B10176.17;17772 B10176.18;19522 B10176.19;19522 B10176.20;20938 B10176.21;22691 B10176.2\
    2;26737 B10176.23;26737 B10176.24;30756 B10176.25;22898 B10176.26;26993 B10176.108;26993 B1017\
    6.109;30990 B10176.29;30432 B10176.30;36790 B10176.31;36790 B10176.32;37890 B10176.33;32050 B1\
    0176.34;32204 B10176.35;32204 B10176.36;33155 B10176.37;38143 B10176.38;38180 B10176.39;38180 \
    B10176.40;38220 B10176.41;38245 B10176.42;38332 B10176.43;38332 B10176.44;38433 B10176.45;3848\
    1 B10176.46;38589 B10176.47;38589 B10176.48;38709 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08570 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3123383) 67108864, degreeTerms% "08570 1;0\
    8574 -1;18149 -1;19522 -1;20032 -1;20938 -1;24753 -1;26737 -1;28132 -1;30756 -1;26506 -1;2\
    6993 -1;30871 -1;30990 -1;34749 -1;36790 -1;37857 -1;37890 -1;27540 -1;32204 -1;29695 -1;3\
    3155 -1;32250 -1;38180 -1;37036 -1;38220 -1;38280 -1;38332 -1;38382 -1;38433 -1;38525 -1;3\
    8589 -1;38648 -1;38709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08574 B10176.50;18149 B10176.51;19522 B10176.19;20032 B10176.52;20938 B10176.21;24753 B10176.5\
    3;26737 B10176.23;28132 B10176.54;30756 B10176.25;26506 B10176.55;26993 B10176.108;30871 B1017\
    6.56;30990 B10176.29;34749 B10176.57;36790 B10176.31;37857 B10176.58;37890 B10176.33;27540 B10\
    176.59;32204 B10176.35;29695 B10176.60;33155 B10176.37;32250 B10176.61;38180 B10176.39;37036 B\
    10176.62;38220 B10176.41;38280 B10176.110;38332 B10176.43;38382 B10176.64;38433 B10176.45;3852\
    5 B10176.111;38589 B10176.47;38648 B10176.66;38709 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10224


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08570 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3123383) 67108864, degreeTerms% "08570 1;08\
    574 -1;18149 -1;19522 -1;20032 -1;20938 -1;24753 -1;26737 -1;28132 -1;30756 -1;26506 -1;26\
    993 -1;30871 -1;30990 -1;34749 -1;36790 -1;37857 -1;37890 -1;27540 -1;32204 -1;29695 -1;33\
    155 -1;32250 -1;38180 -1;37036 -1;38220 -1;38280 -1;38332 -1;38382 -1;38433 -1;38525 -1;38\
    589 -1;38648 -1;38709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08574 B10176.50;18149 B10176.51;19522 B10176.19;20032 B10176.52;20938 B10176.21;24753 B10176.5\
    3;26737 B10176.23;28132 B10176.54;30756 B10176.25;26506 B10176.55;26993 B10176.108;30871 B1017\
    6.56;30990 B10176.29;34749 B10176.57;36790 B10176.31;37857 B10176.58;37890 B10176.33;27540 B10\
    176.59;32204 B10176.35;29695 B10176.60;33155 B10176.37;32250 B10176.61;38180 B10176.39;37036 B\
    10176.62;38220 B10176.41;38280 B10176.110;38332 B10176.43;38382 B10176.64;38433 B10176.45;3852\
    5 B10176.111;38589 B10176.47;38648 B10176.66;38709 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08570 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (135115) 33554432, degreeTerms% "08570 1;0857\
    3 -1;21660 -1;22691 -1;24753 -2;26737 -2;28132 -1;30756 -1;25083 -1;30432 -1;34749 -2;3679\
    0 -2;37857 -1;37890 -1;23539 -1;38143 -1;32250 -2;38180 -2;37036 -1;38220 -1;32359 -1;3848\
    1 -1;38525 -2;38589 -2;38648 -1;38709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08573 B10176.17;21660 B10176.67;22691 B10176.22;24753 B10176.53;26737 B10176.23;24753 B10176.6\
    8;26737 B10176.24;28132 B10176.54;30756 B10176.25;25083 B10176.69;30432 B10176.30;34749 B10176\
    .57;36790 B10176.31;34749 B10176.70;36790 B10176.32;37857 B10176.58;37890 B10176.33;23539 B101\
    76.71;38143 B10176.38;32250 B10176.61;38180 B10176.39;32250 B10176.72;38180 B10176.40;37036 B1\
    0176.62;38220 B10176.41;32359 B10176.73;38481 B10176.46;38525 B10176.111;38589 B10176.47;3852\
    5 B10176.112;38589 B10176.48;38648 B10176.66;38709 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08570 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2746767) 67108864, degreeTerms% "08570 1;08572 \
    -1;21920 -1;22898 -1;26506 -2;26993 -2;30871 -1;30990 -1;25083 -1;30432 -1;34749 -2;36790 -2;3\
    7857 -1;37890 -1;31292 -1;38245 -1;38280 -2;38332 -2;38382 -1;38433 -1;32359 -1;38481 -1;3852\
    5 -2;38589 -2;38648 -1;38709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08572 B10176.17;21920 B10176.75;22898 B10176.26;26506 B10176.55;26993 B10176.108;26506 B10176.\
    76;26993 B10176.109;30871 B10176.56;30990 B10176.29;25083 B10176.69;30432 B10176.30;34749 B101\
    76.57;36790 B10176.31;34749 B10176.70;36790 B10176.32;37857 B10176.58;37890 B10176.33;31292 B1\
    0176.81;38245 B10176.42;38280 B10176.110;38332 B10176.43;38280 B10176.113;38332 B10176.44;3838\
    2 B10176.64;38433 B10176.45;32359 B10176.73;38481 B10176.46;38525 B10176.111;38589 B10176.47;3\
    8525 B10176.112;38589 B10176.48;38648 B10176.66;38709 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08570 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (439601) 33554432, degreeTerms% "08570 1;0857\
    1 -1;22654 -1;32050 -1;27540 -2;32204 -2;29695 -1;33155 -1;23539 -1;38143 -1;32250 -2;3818\
    0 -2;37036 -1;38220 -1;31292 -1;38245 -1;38280 -2;38332 -2;38382 -1;38433 -1;32359 -1;3848\
    1 -1;38525 -2;38589 -2;38648 -1;38709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08571 B10176.17;22654 B10176.79;32050 B10176.34;27540 B10176.59;32204 B10176.35;27540 B10176.8\
    0;32204 B10176.36;29695 B10176.60;33155 B10176.37;23539 B10176.71;38143 B10176.38;32250 B10176\
    .61;38180 B10176.39;32250 B10176.72;38180 B10176.40;37036 B10176.62;38220 B10176.41;31292 B101\
    76.81;38245 B10176.42;38280 B10176.110;38332 B10176.43;38280 B10176.113;38332 B10176.44;38382 \
    B10176.64;38433 B10176.45;32359 B10176.73;38481 B10176.46;38525 B10176.111;38589 B10176.47;385\
    25 B10176.112;38589 B10176.48;38648 B10176.66;38709 B10176.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08576 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (509925) 67108864, degreeTerms% "08576 1;0858\
    1 -1;17774 -1;19523 -2;20939 -1;22694 -1;26738 -2;30757 -1;22901 -1;26994 -2;30991 -1;3043\
    7 -1;36792 -2;37894 -1;32035 -1;32162 -2;33124 -1;38136 -1;38156 -2;38221 -1;38247 -1;3833\
    3 -2;38434 -1;38482 -1;38590 -2;38710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08581 B10176.17;17774 B10176.18;19523 B10176.19;19523 B10176.20;20939 B10176.21;22694 B10176.2\
    2;26738 B10176.23;26738 B10176.24;30757 B10176.25;22901 B10176.26;26994 B10176.108;26994 B1017\
    6.109;30991 B10176.29;30437 B10176.30;36792 B10176.114;36792 B10176.115;37894 B10176.33;32035 \
    B10176.34;32162 B10176.35;32162 B10176.36;33124 B10176.37;38136 B10176.97;38156 B10176.98;3815\
    6 B10176.99;38221 B10176.41;38247 B10176.42;38333 B10176.43;38333 B10176.44;38434 B10176.45;38\
    482 B10176.46;38590 B10176.47;38590 B10176.48;38710 B10176.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08576 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-270537) 67108864, degreeTerms% "08576 1;08580 -\
    1;18124 -1;19523 -1;20017 -1;20939 -1;24726 -1;26738 -1;28106 -1;30757 -1;26508 -1;26994 -1;30\
    872 -1;30991 -1;34745 -1;36792 -1;37858 -1;37894 -1;27514 -1;32162 -1;29680 -1;33124 -1;32251 \
    -1;38156 -1;37014 -1;38221 -1;38281 -1;38333 -1;38383 -1;38434 -1;38526 -1;38590 -1;38649 -1;3\
    8710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08580 B10176.50;18124 B10176.51;19523 B10176.19;20017 B10176.52;20939 B10176.21;24726 B10176.5\
    3;26738 B10176.23;28106 B10176.54;30757 B10176.25;26508 B10176.55;26994 B10176.108;30872 B1017\
    6.56;30991 B10176.29;34745 B10176.57;36792 B10176.114;37858 B10176.58;37894 B10176.33;27514 B1\
    0176.59;32162 B10176.35;29680 B10176.60;33124 B10176.37;32251 B10176.61;38156 B10176.98;37014 \
    B10176.62;38221 B10176.41;38281 B10176.110;38333 B10176.43;38383 B10176.64;38434 B10176.45;385\
    26 B10176.111;38590 B10176.47;38649 B10176.66;38710 B10176.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-270537) 67108864, degreeTerms% "08576 1;08580 -\
    1;18124 -1;19523 -1;20017 -1;20939 -1;24726 -1;26738 -1;28106 -1;30757 -1;26508 -1;26994 -1;30\
    872 -1;30991 -1;34745 -1;36792 -1;37858 -1;37894 -1;27514 -1;32162 -1;29680 -1;33124 -1;32251 \
    -1;38156 -1;37014 -1;38221 -1;38281 -1;38333 -1;38383 -1;38434 -1;38526 -1;38590 -1;38649 -1;3\
    8710 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08576 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (40213) 16777216, degreeTerms% "08576 1;0857\
    9 -1;21661 -1;22694 -1;24726 -2;26738 -2;28106 -1;30757 -1;25084 -1;30437 -1;34745 -2;3679\
    2 -2;37858 -1;37894 -1;23541 -1;38136 -1;32251 -2;38156 -2;37014 -1;38221 -1;32362 -1;3848\
    2 -1;38526 -2;38590 -2;38649 -1;38710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08579 B10176.17;21661 B10176.67;22694 B10176.22;24726 B10176.53;26738 B10176.23;24726 B10176.6\
    8;26738 B10176.24;28106 B10176.54;30757 B10176.25;25084 B10176.69;30437 B10176.30;34745 B10176\
    .57;36792 B10176.114;34745 B10176.70;36792 B10176.115;37858 B10176.58;37894 B10176.33;23541 B1\
    0176.71;38136 B10176.97;32251 B10176.61;38156 B10176.98;32251 B10176.72;38156 B10176.99;37014 \
    B10176.62;38221 B10176.41;32362 B10176.73;38482 B10176.46;38526 B10176.111;38590 B10176.47;385\
    26 B10176.112;38590 B10176.48;38649 B10176.66;38710 B10176.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08576 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (532375) 33554432, degreeTerms% "08576 1;0857\
    8 -1;21922 -1;22901 -1;26508 -2;26994 -2;30872 -1;30991 -1;25084 -1;30437 -1;34745 -2;3679\
    2 -2;37858 -1;37894 -1;31298 -1;38247 -1;38281 -2;38333 -2;38383 -1;38434 -1;32362 -1;3848\
    2 -1;38526 -2;38590 -2;38649 -1;38710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08578 B10176.17;21922 B10176.75;22901 B10176.26;26508 B10176.55;26994 B10176.108;26508 B1\
      0176.76;26994 B10176.109;30872 B10176.56;30991 B10176.29;25084 B10176.69;30437 B10176.30\
      \x3b34745 B10176.57;36792 B10176.114;34745 B10176.70;36792 B10176.115;37858 B10176.58;37\
      894 B10176.33;31298 B10176.81;38247 B10176.42;38281 B10176.110;38333 B10176.43;38281 B10\
      176.113;38333 B10176.44;38383 B10176.64;38434 B10176.45;32362 B10176.73;38482 B10176.46;\
      38526 B10176.111;38590 B10176.47;38526 B10176.112;38590 B10176.48;38649 B10176.66;38710 \
      B10176.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08576 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (2090731) 67108864, degreeTerms% "08576 1;08577 -\
    1;22658 -1;32035 -1;27514 -2;32162 -2;29680 -1;33124 -1;23541 -1;38136 -1;32251 -2;38156 -2;37\
    014 -1;38221 -1;31298 -1;38247 -1;38281 -2;38333 -2;38383 -1;38434 -1;32362 -1;38482 -1;38526 \
    -2;38590 -2;38649 -1;38710 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08577 B10176.17;22658 B10176.79;32035 B10176.34;27514 B10176.59;32162 B10176.35;27514 B10176.8\
    0;32162 B10176.36;29680 B10176.60;33124 B10176.37;23541 B10176.71;38136 B10176.97;32251 B10176\
    .61;38156 B10176.98;32251 B10176.72;38156 B10176.99;37014 B10176.62;38221 B10176.41;31298 B101\
    76.81;38247 B10176.42;38281 B10176.110;38333 B10176.43;38281 B10176.113;38333 B10176.44;38383 \
    B10176.64;38434 B10176.45;32362 B10176.73;38482 B10176.46;38526 B10176.111;38590 B10176.47;385\
    26 B10176.112;38590 B10176.48;38649 B10176.66;38710 B10176.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08582 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1702405) 33554432, degreeTerms% "08582 1;08\
    588 -1;17775 -1;19524 -1;19527 -1;20940 -1;22692 -1;26739 -1;26742 -1;30758 -1;22902 -1;26\
    995 -1;26997 -1;30994 -1;30433 -1;36791 -1;36794 -1;37895 -1;32042 -1;32179 -1;32192 -1;33\
    142 -1;38142 -1;38169 -1;38179 -1;38222 -1;38249 -1;38334 -1;38336 -1;38435 -1;38483 -1;38\
    591 -1;38593 -1;38711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08588 B10176.17;17775 B10176.18;19524 B10176.19;19527 B10176.20;20940 B10176.21;22692 B10176.2\
    2;26739 B10176.23;26742 B10176.24;30758 B10176.25;22902 B10176.26;26995 B10176.27;26997 B10176\
    .109;30994 B10176.29;30433 B10176.30;36791 B10176.31;36794 B10176.32;37895 B10176.33;32042 B10\
    176.34;32179 B10176.35;32192 B10176.36;33142 B10176.37;38142 B10176.97;38169 B10176.98;38179 B\
    10176.99;38222 B10176.41;38249 B10176.42;38334 B10176.43;38336 B10176.44;38435 B10176.45;3848\
    3 B10176.46;38591 B10176.47;38593 B10176.48;38711 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08582 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-210585) 67108864, degreeTerms% "08582 1;08\
    587 -1;18131 -1;19524 -1;20023 -1;20940 -1;24718 -1;26739 -1;28115 -1;30758 -1;26509 -1;26\
    995 -1;30874 -1;30994 -1;34722 -1;36791 -1;37859 -1;37895 -1;27522 -1;32179 -1;29688 -1;33\
    142 -1;32215 -1;38169 -1;37024 -1;38222 -1;38260 -1;38334 -1;38384 -1;38435 -1;38499 -1;38\
    591 -1;38650 -1;38711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08587 B10176.17;18131 B10176.51;19524 B10176.19;20023 B10176.52;20940 B10176.21;24718 B10176.5\
    3;26739 B10176.23;28115 B10176.54;30758 B10176.25;26509 B10176.55;26995 B10176.27;30874 B10176\
    .56;30994 B10176.29;34722 B10176.57;36791 B10176.31;37859 B10176.58;37895 B10176.33;27522 B101\
    76.59;32179 B10176.35;29688 B10176.104;33142 B10176.37;32215 B10176.61;38169 B10176.98;37024 B\
    10176.62;38222 B10176.41;38260 B10176.63;38334 B10176.43;38384 B10176.64;38435 B10176.45;3849\
    9 B10176.65;38591 B10176.47;38650 B10176.66;38711 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08582 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (700943) 33554432, degreeTerms% "08582 1;08586 -\
    1;18150 -1;19527 -1;20023 -1;20940 -1;24748 -1;26742 -1;28115 -1;30758 -1;26513 -1;26997 -1;30\
    874 -1;30994 -1;34736 -1;36794 -1;37859 -1;37895 -1;27542 -1;32192 -1;29688 -1;33142 -1;32224 \
    -1;38179 -1;37024 -1;38222 -1;38269 -1;38336 -1;38384 -1;38435 -1;38514 -1;38593 -1;38650 -1;3\
    8711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08586 B10176.17;18150 B10176.105;19527 B10176.20;20023 B10176.52;20940 B10176.21;24748 B10176.\
    68;26742 B10176.24;28115 B10176.54;30758 B10176.25;26513 B10176.76;26997 B10176.109;30874 B101\
    76.56;30994 B10176.29;34736 B10176.70;36794 B10176.32;37859 B10176.58;37895 B10176.33;27542 B1\
    0176.80;32192 B10176.36;29688 B10176.104;33142 B10176.37;32224 B10176.72;38179 B10176.99;3702\
    4 B10176.62;38222 B10176.41;38269 B10176.78;38336 B10176.44;38384 B10176.64;38435 B10176.45;38\
    514 B10176.74;38593 B10176.48;38650 B10176.66;38711 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08582 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1317835) 67108864, degreeTerms% "08582 1;0\
    8585 -1;21652 -1;22692 -1;24718 -1;26739 -1;24748 -1;26742 -1;28115 -1;30758 -1;25068 -1;3\
    0433 -1;34722 -1;36791 -1;34736 -1;36794 -1;37859 -1;37895 -1;23529 -1;38142 -1;32215 -1;3\
    8169 -1;32224 -1;38179 -1;37024 -1;38222 -1;32336 -1;38483 -1;38499 -1;38591 -1;38514 -1;3\
    8593 -1;38650 -1;38711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08585 B10176.17;21652 B10176.67;22692 B10176.22;24718 B10176.53;26739 B10176.23;24748 B10176.6\
    8;26742 B10176.24;28115 B10176.54;30758 B10176.25;25068 B10176.69;30433 B10176.30;34722 B10176\
    .57;36791 B10176.31;34736 B10176.70;36794 B10176.32;37859 B10176.58;37895 B10176.33;23529 B101\
    76.71;38142 B10176.97;32215 B10176.61;38169 B10176.98;32224 B10176.72;38179 B10176.99;37024 B1\
    0176.62;38222 B10176.41;32336 B10176.73;38483 B10176.46;38499 B10176.65;38591 B10176.47;38514 \
    B10176.74;38593 B10176.48;38650 B10176.66;38711 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08582 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (665907) 33554432, degreeTerms% "08582 1;08584 -\
    1;21921 -1;22902 -1;26509 -1;26995 -1;26513 -1;26997 -1;30874 -1;30994 -1;25068 -1;30433 -1;34\
    722 -1;36791 -1;34736 -1;36794 -1;37859 -1;37895 -1;31296 -1;38249 -1;38260 -1;38334 -1;38269 \
    -1;38336 -1;38384 -1;38435 -1;32336 -1;38483 -1;38499 -1;38591 -1;38514 -1;38593 -1;38650 -1;3\
    8711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08584 B10176.17;21921 B10176.75;22902 B10176.26;26509 B10176.55;26995 B10176.27;26513 B10176.7\
    6;26997 B10176.109;30874 B10176.56;30994 B10176.29;25068 B10176.69;30433 B10176.30;34722 B1017\
    6.57;36791 B10176.31;34736 B10176.70;36794 B10176.32;37859 B10176.58;37895 B10176.33;31296 B10\
    176.81;38249 B10176.42;38260 B10176.63;38334 B10176.43;38269 B10176.78;38336 B10176.44;38384 B\
    10176.64;38435 B10176.45;32336 B10176.73;38483 B10176.46;38499 B10176.65;38591 B10176.47;3851\
    4 B10176.74;38593 B10176.48;38650 B10176.66;38711 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08582 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (930499) 67108864, degreeTerms% "08582 1;08583 -\
    1;22656 -1;32042 -1;27522 -1;32179 -1;27542 -1;32192 -1;29688 -1;33142 -1;23529 -1;38142 -1;32\
    215 -1;38169 -1;32224 -1;38179 -1;37024 -1;38222 -1;31296 -1;38249 -1;38260 -1;38334 -1;38269 \
    -1;38336 -1;38384 -1;38435 -1;32336 -1;38483 -1;38499 -1;38591 -1;38514 -1;38593 -1;38650 -1;3\
    8711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08583 B10176.17;22656 B10176.79;32042 B10176.34;27522 B10176.59;32179 B10176.35;27542 B10176.8\
    0;32192 B10176.36;29688 B10176.104;33142 B10176.37;23529 B10176.71;38142 B10176.97;32215 B1017\
    6.61;38169 B10176.98;32224 B10176.72;38179 B10176.99;37024 B10176.62;38222 B10176.41;31296 B10\
    176.81;38249 B10176.42;38260 B10176.63;38334 B10176.43;38269 B10176.78;38336 B10176.44;38384 B\
    10176.64;38435 B10176.45;32336 B10176.73;38483 B10176.46;38499 B10176.65;38591 B10176.47;3851\
    4 B10176.74;38593 B10176.48;38650 B10176.66;38711 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10224
end
end
